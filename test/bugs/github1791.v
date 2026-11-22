From HoTT Require Import WildCat Join.

(** PR #1791 reduced the number of universe variables for several definitions.  These tests ensure that they remain reduced. *)

(** WildCat/Square.v: *)

Check is0functor_idmap@{u1 u2}.
Check vinverse@{u1 u2 u3 u4 u5}.
Check transpose@{u1 u2 u3}.

(** WildCat/Yoneda.v: *)

(** Without [Universe Minimization Compat], the Hom universes of the 0-groupoids of [opyon1_0gpd], only bounded from below by those of [A], stay independent: identifying them would reject the equivalences between 0-groupoids at larger Hom universes. *)
Check opyon_equiv_0gpd@{u1 u2 u3 u4 u5 u6 u7}.

(** Join/Core.v: *)

Check equiv_join_sym@{u1 u2}.

(** Join/JoinAssoc.v: *)

Check join_assoc@{u1 u2 u3}.
