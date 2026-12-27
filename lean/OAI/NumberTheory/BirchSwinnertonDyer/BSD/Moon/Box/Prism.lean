module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange

/-!
# Exactness and cartesian squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {p : Y ⟶ X} {i j k l : ℤ}
variable {A B C T : Box X} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}
  {A' B' C' : Box Y} {f' : A' ⟶ B'} {g' : B' ⟶ C'} {h' : C' ⟶ A'}

/-! ## Cartesian prisms

Two sequences, one in `Box X`, one in `Box Y`. Commutativity
says the vertical arrows compare the latter with the pullback
of the former. If they're cartesian, exactness transfers down.
If both sequences periodic exact and two verticals cartesian,
then also the third one.
-/

section

variable {u : pull p A ⟶ A'} {v : pull p B ⟶ B'} {w : pull p C ⟶ C'}

theorem Cart.deg_square (cu : Cart p u i) (cv : Cart p v j) (df : Deg l f')
    (ef : pb p f ≫ v = u ≫ f') : Deg (i+l-j) f :=
  cv.deg_of_fac (ef.symm ▸ cu.deg.comp df)

theorem Cart.deg_same (cu : Cart p u i) (cv : Cart p v i) (df : Deg l f')
    (ef : pb p f ≫ v = u ≫ f') : Deg l f :=
  (cu.deg_square cv df ef).cast (by omega)

private theorem cartSq (ef : pb p f ≫ v = u ≫ f') (t : T ⟶ A) :
    cartMap p v (post f t) = post f' (cartMap p u t) := by
  simp [ef]

theorem Exact.cart (s : Exact f' g') (dg : Deg l g')
    (cu : Cart p u i) (cv : Cart p v j) (cw : Cart p w k)
    (ef : pb p f ≫ v = u ≫ f') (eg : pb p g ≫ w = v ≫ g') :
    Exact f g :=
  .of_post (cv.deg_square cw dg eg) fun T =>
    (add_exact_equiv _ _ _ (cartSq ef) (cartSq eg)
      (cu.bij_map T) (cv.bij_map T) (cw.bij_map T)).mpr (s.post _)

theorem Triangle.cart (s : Triangle f' g' h')
    (cu : Cart p u i) (cv : Cart p v i) (cw : Cart p w i)
    (ef : pb p f ≫ v = u ≫ f') (eg : pb p g ≫ w = v ≫ g')
    (eh : pb p h ≫ u = w ≫ h') : Triangle f g h where
  left := s.left.cart s.df cw cu cv eh ef
  middle := s.middle.cart s.dg cu cv cw ef eg
  right := s.right.cart s.dh cv cw cu eg eh
  df := cu.deg_same cv s.df ef
  dg := cv.deg_same cw s.dg eg
  dh := cw.deg_same cu s.dh eh

theorem Triangle.lift (s : Triangle f' g' h')
    (cu : Cart p u i) (cv : Cart p v i) (cw : Cart p w i) :
    Triangle (cv.lift (u ≫ f')) (cw.lift (v ≫ g')) (cu.lift (w ≫ h')) :=
  s.cart cu cv cw (cv.lift_fac _) (cw.lift_fac _) (cu.lift_fac _)

variable (s : LES f g h) (s' : LES f' g' h')
include s s'

theorem LES.cart_middle (cu : Cart p u i) (dv : Deg j v) (cw : Cart p w k)
    (ef : pb p f ≫ v = u ≫ f') (eg : pb p g ≫ w = v ≫ g')
    (eh : pb p h ≫ u = w ≫ h') : Cart p v j where
  deg := dv
  bij T := (s.add_post T).five (s'.add_post _) _ _ _
    (cartSq ef) (cartSq eg) (cartSq eh) (cu.bij_map T) (cw.bij_map T)

theorem LES.cart_left (du : Deg i u) (cv : Cart p v j) (cw : Cart p w k)
    (ef : pb p f ≫ v = u ≫ f') (eg : pb p g ≫ w = v ≫ g')
    (eh : pb p h ≫ u = w ≫ h') : Cart p u i :=
  s.rotate.rotate.cart_middle s'.rotate.rotate cw du cv eh ef eg

theorem LES.cart_right (cu : Cart p u i) (cv : Cart p v j) (dw : Deg k w)
    (ef : pb p f ≫ v = u ≫ f') (eg : pb p g ≫ w = v ≫ g')
    (eh : pb p h ≫ u = w ≫ h') : Cart p w k :=
  s.rotate.cart_middle s'.rotate cv dw cu eg eh ef

end

/-! ## Cocartesian prisms -/

section

variable {u : A' ⟶ pull p A} {v : B' ⟶ pull p B} {w : C' ⟶ pull p C}

theorem Cocart.deg_square (cu : Cocart p u i) (cv : Cocart p v j) (df : Deg l f')
    (ef : f' ≫ v = u ≫ pb p f) : Deg (l+j-i) f :=
  cu.deg_of_fac (ef ▸ df.comp cv.deg)

theorem Cocart.deg_same (cu : Cocart p u i) (cv : Cocart p v i) (df : Deg l f')
    (ef : f' ≫ v = u ≫ pb p f) : Deg l f :=
  (cu.deg_square cv df ef).cast (by omega)

private theorem cocartSq (ef : f' ≫ v = u ≫ pb p f) (t : B ⟶ T) :
    cocartMap p u (pre f t) = pre f' (cocartMap p v t) := by
  simp only [pre_apply, cocartMap_apply, pb_comp, ← Category.assoc, ef]

theorem Exact.cocart (s : Exact f' g') (df : Deg l f')
    (cu : Cocart p u i) (cv : Cocart p v j) (cw : Cocart p w k)
    (ef : f' ≫ v = u ≫ pb p f) (eg : g' ≫ w = v ≫ pb p g) :
    Exact f g :=
  .of_pre (cu.deg_square cv df ef) fun T =>
    (add_exact_equiv _ _ _ (cocartSq eg) (cocartSq ef)
      (cw.bij_map T) (cv.bij_map T) (cu.bij_map T)).mpr (s.pre _)

theorem Triangle.cocart (s : Triangle f' g' h')
    (cu : Cocart p u i) (cv : Cocart p v i) (cw : Cocart p w i)
    (ef : f' ≫ v = u ≫ pb p f) (eg : g' ≫ w = v ≫ pb p g)
    (eh : h' ≫ u = w ≫ pb p h) : Triangle f g h where
  left := s.left.cocart s.dh cw cu cv eh ef
  middle := s.middle.cocart s.df cu cv cw ef eg
  right := s.right.cocart s.dg cv cw cu eg eh
  df := cu.deg_same cv s.df ef
  dg := cv.deg_same cw s.dg eg
  dh := cw.deg_same cu s.dh eh

theorem Triangle.desc (s : Triangle f' g' h')
    (cu : Cocart p u i) (cv : Cocart p v i) (cw : Cocart p w i) :
    Triangle (cu.desc (f' ≫ v)) (cv.desc (g' ≫ w)) (cw.desc (h' ≫ u)) :=
  s.cocart cu cv cw (cu.desc_fac _).symm (cv.desc_fac _).symm (cw.desc_fac _).symm

variable (s : LES f g h) (s' : LES f' g' h')
include s s'

theorem LES.cocart_middle (cu : Cocart p u i) (dv : Deg j v) (cw : Cocart p w k)
    (ef : f' ≫ v = u ≫ pb p f) (eg : g' ≫ w = v ≫ pb p g)
    (eh : h' ≫ u = w ≫ pb p h) : Cocart p v j where
  deg := dv
  bij T := (s.add_pre T).five (s'.add_pre _) _ _ _
    (cocartSq eg) (cocartSq ef) (cocartSq eh) (cw.bij_map T) (cu.bij_map T)

theorem LES.cocart_left (du : Deg i u) (cv : Cocart p v j) (cw : Cocart p w k)
    (ef : f' ≫ v = u ≫ pb p f) (eg : g' ≫ w = v ≫ pb p g)
    (eh : h' ≫ u = w ≫ pb p h) : Cocart p u i :=
  s.rotate.rotate.cocart_middle s'.rotate.rotate cw du cv eh ef eg

theorem LES.cocart_right (cu : Cocart p u i) (cv : Cocart p v j) (dw : Deg k w)
    (ef : f' ≫ v = u ≫ pb p f) (eg : g' ≫ w = v ≫ pb p g)
    (eh : h' ≫ u = w ≫ pb p h) : Cocart p w k :=
  s.rotate.cocart_middle s'.rotate cv dw cu eg eh ef

end

/-! ## Pullback and derived pushforward -/

theorem Exact.rm (s : Exact f' g') (dg : Deg j g') (p : Y ⟶ X) :
    Exact (rm p f') (rm p g') :=
  s.cart dg (cartR ..) (cartR ..) (cartR ..) (rev_nat ..) (rev_nat ..)

theorem LES.rm (s : LES f' g' h') (df : Deg i f') (dg : Deg j g') (dh : Deg k h') (p : Y ⟶ X) :
    LES (rm p f') (rm p g') (rm p h') :=
  ⟨s.left.rm df p, s.middle.rm dg p, s.right.rm dh p⟩

theorem Triangle.rm (s : Triangle f' g' h') (p : Y ⟶ X) :
    Triangle (rm p f') (rm p g') (rm p h') :=
  ⟨s.les.rm s.df s.dg s.dh p, s.df.rm p, s.dg.rm p, s.dh.rm p⟩

theorem Exact.pb (s : Exact f g) (df : Deg i f) (p : Y ⟶ X) :
    Exact (pb p f) (pb p g) := by
  refine .of_pre (df.pb _) (fun S => ?_)
  let c := cartR p S
  exact (add_exact_equiv _ _ _ (by simp) (by simp)
    (c.bij_map C) (c.bij_map B) (c.bij_map A)).mp (s.pre _)

theorem LES.pb (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (p : Y ⟶ X) :
    LES (pb p f) (pb p g) (pb p h) :=
  ⟨s.left.pb dh p, s.middle.pb df p, s.right.pb dg p⟩

theorem Triangle.pb (s : Triangle f g h) (p : Y ⟶ X) :
    Triangle (pb p f) (pb p g) (pb p h) :=
  ⟨s.les.pb s.df s.dg s.dh p, s.df.pb p, s.dg.pb p, s.dh.pb p⟩

theorem isZero_pull (z : IsZero A) (p : Y ⟶ X) : IsZero (pull p A) := by
  rw [IsZero.iff_id_eq_zero] at *
  rw [← pb_id, z, map_zero]

theorem isZero_R (z : IsZero A') (p : Y ⟶ X) : IsZero (R p A') := by
  rw [IsZero.iff_id_eq_zero] at *
  rw [← rm_id, z, map_zero]

theorem Cart.isZero {u : pull p A ⟶ A'} (c : Cart p u i) (z : IsZero A') : IsZero A :=
  (IsZero.iff_id_eq_zero _).mpr (c.ext (z.eq_of_tgt ..))

theorem Cocart.isZero {u : A' ⟶ pull p A} (c : Cocart p u i) (z : IsZero A') : IsZero A :=
  (IsZero.iff_id_eq_zero _).mpr (c.ext (z.eq_of_src ..))

theorem cart_zero (p : Y ⟶ X) (z : IsZero A) (z' : IsZero A') (i) :
    Cart p (0 : pull p A ⟶ A') i where
  deg := deg_zero
  bij _ := ⟨fun _ _ _ => z.eq_of_tgt .., fun _ => ⟨0,z'.eq_of_tgt ..⟩⟩

theorem cocart_zero (p : Y ⟶ X) (z : IsZero A) (z' : IsZero A') (i) :
    Cocart p (0 : A' ⟶ pull p A) i where
  deg := deg_zero
  bij _ := ⟨fun _ _ _ => z.eq_of_src .., fun _ => ⟨0,z'.eq_of_src ..⟩⟩

/-! ## Base change predicate -/

variable {X' Y' : Land} {p' : Y' ⟶ X'} {a : Y' ⟶ Y} {b : X' ⟶ X}
  {q : a ≫ p = p' ≫ b}

theorem bc_of_isZero (z : IsZero A') : BC q A' := by
  have u := isZero_pull (isZero_R z p) b
  have v := isZero_R (isZero_pull z a) p'
  exact ⟨0,u.eq_of_src ..,v.eq_of_src ..⟩

namespace LES

variable (s : LES f' g' h') (df : Deg i f') (dg : Deg j g') (dh : Deg k h')
include s df dg dh

theorem bc_middle (u : BC q A') (w : BC q C') : BC q B' := by
  have l := (s.rm df dg dh p).pb (df.rm _) (dg.rm _) (dh.rm _) b
  have r := (s.pb df dg dh a).rm (df.pb _) (dg.pb _) (dh.pb _) p'
  have := u.isIso
  have := w.isIso
  exact l.iso_middle r _ _ _ (bcMap_nat q _) (bcMap_nat q _) (bcMap_nat q _)

theorem bc_left (v : BC q B') (w : BC q C') : BC q A' :=
  s.rotate.rotate.bc_middle dh df dg w v

theorem bc_right (u : BC q A') (v : BC q B') : BC q C' :=
  s.rotate.bc_middle dg dh df v u

end LES

namespace Triangle

variable (s : Triangle f' g' h')
include s

theorem bc_middle (u : BC q A') (w : BC q C') : BC q B' :=
  s.les.bc_middle s.df s.dg s.dh u w

theorem bc_left (v : BC q B') (w : BC q C') : BC q A' :=
  s.les.bc_left s.df s.dg s.dh v w

theorem bc_right (u : BC q A') (v : BC q B') : BC q C' :=
  s.les.bc_right s.df s.dg s.dh u v

end Triangle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
