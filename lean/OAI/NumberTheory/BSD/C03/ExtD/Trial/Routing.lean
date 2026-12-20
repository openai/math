module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Laws
public import OAI.NumberTheory.BSD.Cat.SeedDist
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Band
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Routing to a slice

Lattice-theoretic part of conditioning. We change the auxiliary object,
moving to a normalized subquotient of one trial column.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
## Right cylinders along old morphisms and products
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

open Obj

section
variable {C : Stage} {X Y : C.Obj} (e : X ≅ₒ Y)

theorem im_cm (V) : e.hom.map (e.hom.comap V) = V :=
  Hom.map_comap_of_surjective e.bijective.2 _

theorem cm_im (U) : e.hom.comap (e.hom.map U) = U :=
  Hom.comap_map_of_injective e.bijective.1 _

theorem len_im (U) : len (e.hom.map U) = len U :=
  Hom.len_map_of_injective e.bijective.1 _

theorem im_eq {U V} : e.hom.map U = V ↔ U = e.hom.comap V :=
  ⟨by rintro rfl; rw [cm_im], by rintro rfl; rw [im_cm]⟩

theorem im_inf (U V) : e.hom.map (U ⊓ V) = e.hom.map U ⊓ e.hom.map V := by
  rw [im_eq, Hom.comap_inf, cm_im, cm_im]

theorem gap_im (U V) : gap (e.hom.map U) (e.hom.map V) = gap U V := by
  rw [gap, gap, ← im_inf, len_im, len_im]

end

open Laws

variable {I : Input} (A : Cat.Ambient I.m) {x y z : I.S.Obj}

abbrev distr (x y z : I.S.Obj) := A.model.mapIso (I.S.distL x y z)

theorem distr_cm (U : (A.model.obj (x ⊗ₚ y)).Cut)
    (V : (A.model.obj (x ⊗ₚ z)).Cut) :
    (distr A x y z).hom.comap (A.model.prodCut U V) =
      (along A x (I.m.map (I.S.fst y z))).comap U ⊓
        (along A x (I.m.map (I.S.snd y z))).comap V := by
  rw [distr, A.model.mapIso_hom, I.S.distL_hom, A.model.prodCut_eq_inf, Hom.comap_inf,
    ← Hom.comp_comap, ← Hom.comp_comap, ← A.model.map_comp, ← A.model.map_comp,
    I.S.fst_pair, I.S.snd_pair, along_map, along_map]

variable [Laws]

theorem along_right (U : (A.model.obj x).Cut) (e : I.m.obj y ≅ₒ I.m.obj z) :
    (alongIso A x e).hom.map (A.right y U) = A.right z U := by
  apply eq_of_len_eq
  · rw [Hom.gc, ← along_hom]
    exact right_le A U e.hom
  · rw [len_im, len_right, len_right, e.vol_eq]

theorem distr_right (y z : I.S.Obj) (U : (A.model.obj x).Cut) :
    (distr A x y z).hom.map (A.right (I.S.prod y z) U) =
      A.model.prodCut (A.right y U) (A.right z U) := by
  apply eq_of_len_eq
  · rw [Hom.gc, distr_cm]
    exact le_inf (right_le ..) (right_le ..)
  · rw [len_im, len_right, A.model.len_prodCut, len_right, len_right,
      (I.m.prodIso y z).vol_eq, vol_prod, mul_add]

end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Moving to a slice

Suppose we can change ambient along a slope bin by "zooming in":
all new cut lattices identify with intervals between two cylinders, and the
identification respects further cylinders and preimages. Here we specify the
properties and derive some compatibilities.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input}

/-- Change auxiliary object to a normalized slice of the trial column for
`x`, compatible with all columns on its right. -/
structure Bridge (T : Trial I) {x : I.S.Obj} (P Q : T.Cut x) (m : ℝ) where
  le : P ≤ Q
  mass : len Q - len P = m
  A : Cat.Ambient I.m
  vol_b : A.b.vol = 1
  lift {y} : (A.model.obj y).Cut → T.Cut (x ⊗ₚ y)
  zoom y : Zoom m (lift (y := y))
  lift_bot y : lift (y := y) ⊥ = T.A.right y P
  lift_top y : lift (y := y) ⊤ = T.A.right y Q
  lift_right {y} (z) (U : (A.model.obj y).Cut) :
    lift (A.right z U) = (reassoc T.A x y z).hom.map (T.A.right z (lift U))
  lift_comap {y z} (f : I.m.obj y ⟶ₒ I.m.obj z) (U : (A.model.obj z).Cut) :
    lift ((A.act.map f).comap U) = T.A.right y Q ⊓ (along T.A x f).comap (lift U)
  old_le {y} (U : (I.m.obj y).Cut) :
    T.A.right y Q ⊓ T.A.left x (T.A.old U) ≤ lift (A.old U)

namespace Bridge

variable {T : Trial I} {x y z : I.S.Obj} {P Q : T.Cut x} {m : ℝ}
variable (B : Bridge T P Q m)

open Obj

theorem pos (B : Bridge T P Q m) : 0 < m := (B.zoom x).pos

theorem bottom (U : (B.A.model.obj y).Cut) : T.A.right y P ≤ B.lift U :=
  (B.lift_bot y).ge.trans ((B.zoom y).mono bot_le)

theorem below_top (U : (B.A.model.obj y).Cut) : B.lift U ≤ T.A.right y Q :=
  ((B.zoom y).mono le_top).trans (B.lift_top y).le

theorem lift_comap_map (f : y ⟶ₚ z) (U : (B.A.model.obj z).Cut) :
    B.lift ((B.A.model.map f).comap U) =
      T.A.right y Q ⊓ (along T.A x (I.m.map f)).comap (B.lift U) :=
  B.lift_comap _ _

variable [Laws]
open Laws

theorem len_lift (U : (B.A.model.obj y).Cut) :
    len (B.lift U) = len P * (I.m.obj y).vol + m * len U := by
  rw [(B.zoom y).len_apply, B.lift_bot, len_right]

theorem lift_iso (e : I.m.obj y ≅ₒ I.m.obj z) (U : (B.A.model.obj y).Cut) :
    B.lift ((B.A.act.mapIso e).hom.map U) = (alongIso T.A x e).hom.map (B.lift U) := by
  symm
  apply eq_of_len_eq
  · rw [Hom.gc, ← along_hom]
    have h := (B.lift_comap e.hom ((B.A.act.mapIso e).hom.map U)).le.trans inf_le_right
    rwa [← B.A.act.mapIso_hom, cm_im] at h
  · rw [len_im, len_lift, len_lift, len_im, e.vol_eq]

theorem lift_prodCut (U : (B.A.model.obj y).Cut) (V : (B.A.model.obj z).Cut) :
    (distr T.A x y z).hom.map (B.lift (B.A.model.prodCut U V)) =
      T.A.model.prodCut (B.lift U) (B.lift V) := by
  apply eq_of_len_eq
  · rw [Hom.gc, distr_cm, B.A.model.prodCut_eq_inf,
      (B.zoom _).map_inf, B.lift_comap_map, B.lift_comap_map]
    exact inf_le_inf inf_le_right inf_le_right
  · rw [len_im, len_lift, T.A.model.len_prodCut, len_lift, len_lift,
      B.A.model.len_prodCut, (I.m.prodIso y z).vol_eq, vol_prod]
    cash

theorem lift_old (U : (I.m.obj y).Cut) :
    B.lift (B.A.old U) = T.A.weave P Q U := by
  symm
  apply eq_of_len_eq
  · exact sup_le (B.bottom _) (B.old_le U)
  rw [len_weave _ B.le, len_lift, len_old _ B.vol_b, B.mass]

omit [Laws] in
private theorem push_clip {L : Type*} [RankLat L] {a b s t u : L}
    (ha : s ≤ a) (hb : s ≤ b) (ht : b ≤ t) :
    a ⊔ b ⊓ (s ⊔ t ⊓ u) = a ⊔ b ⊓ u := by
  rw [inf_comm b, sup_inf_assoc_of_le _ hb, ← sup_assoc, sup_eq_left.mpr ha,
    inf_comm (t ⊓ u), ← inf_assoc, inf_eq_left.mpr ht]

theorem lift_weave (U V : (B.A.model.obj y).Cut) (W : (I.m.obj z).Cut) :
    B.lift (B.A.weave U V W) =
      (reassoc T.A x y z).hom.map (T.A.weave (B.lift U) (B.lift V) W) := by
  rw [Cat.Ambient.weave, Cat.Ambient.weave, Hom.map_sup, im_inf, left_left,
    ← B.lift_right, ← B.lift_right, (B.zoom _).map_sup, (B.zoom _).map_inf,
    left_old B.A, B.lift_old, Cat.Ambient.weave, ← left_old T.A]
  exact push_clip (B.bottom _) (B.bottom _) (B.below_top _)

end Bridge

namespace Bridge

variable {T : Trial I} {x y z : I.S.Obj} {P Q : T.Cut x} {m : ℝ}
variable (B : Bridge T P Q m)

open Obj

def grade (U : T.Cut (x ⊗ₚ y)) : (B.A.model.obj y).Cut := (B.zoom y).down U

def dot (U : T.Cut y) : (B.A.model.obj y).Cut := B.grade (T.A.left x U)

theorem lift_grade (U : T.Cut (x ⊗ₚ y)) :
    B.lift (B.grade U) = T.A.right y P ⊔ T.A.right y Q ⊓ U := by
  rw [grade, (B.zoom y).apply_down, B.lift_bot, B.lift_top]

theorem len_grade (U : T.Cut (x ⊗ₚ y)) :
    m * len (B.grade U) = len (T.A.right y Q ⊓ U) - len (T.A.right y P ⊓ U) := by
  rw [grade, (B.zoom y).len_down, B.lift_top, B.lift_bot]

theorem lift_dot (U : T.Cut y) :
    B.lift (B.dot U) = T.A.right y P ⊔ T.A.right y Q ⊓ T.A.left x U :=
  B.lift_grade _

variable [Laws]
open Laws

theorem dot_old (U : (I.m.obj y).Cut) : B.dot (T.A.old U) = B.A.old U := by
  apply (B.zoom y).injective
  rw [B.lift_old, B.lift_dot]
  rfl

theorem dot_right (z : I.S.Obj) (U : T.Cut y) :
    B.dot (T.A.right z U) = B.A.right z (B.dot U) := by
  apply (B.zoom _).injective
  rw [B.lift_dot, B.lift_right, B.lift_dot, right_sup, right_inf,
    Hom.map_sup, im_inf, right_right, right_right, right_left]

theorem dot_comap (f : y ⟶ₚ z) (U : T.Cut z) :
    B.dot ((T.A.model.map f).comap U) ≤ (B.A.model.map f).comap (B.dot U) := by
  rw [← (B.zoom y).le_iff, B.lift_dot]
  refine sup_le (B.bottom _) ?_
  rw [B.lift_comap_map, left_comap, ← along_map, B.lift_dot]
  refine le_inf inf_le_left (le_trans ?_ (Hom.comap_mono _ le_sup_right))
  rw [Hom.comap_inf]
  exact inf_le_inf (right_le ..) le_rfl

variable (D : Bridge T (⊥ : T.Cut x) ⊤ m)

theorem lift_grade_full (U : T.Cut (x ⊗ₚ y)) : D.lift (D.grade U) = U := by
  rw [D.lift_grade, right_bot, right_top, bot_sup_eq, top_inf_eq]

theorem lift_dot_full (U : T.Cut y) : D.lift (D.dot U) = T.A.left x U :=
  D.lift_grade_full _

theorem dot_comap_full (f : y ⟶ₚ z) (U : T.Cut z) :
    D.dot ((T.A.model.map f).comap U) = (D.A.model.map f).comap (D.dot U) := by
  apply (D.zoom y).injective
  rw [D.lift_dot_full, left_comap, D.lift_comap_map, D.lift_dot_full,
    along_map, right_top, top_inf_eq]

end Bridge
end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Construction of bands

Injections, surjections and an invertible rescaling factor. We construct
a volume-one slice on any nonzero interval if the required invertible
rank exists.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial.Band

open ShaFiniteness Stage Obj Function HeckeWeil.AR

variable {C : Stage} [C.Full] [C.Tensor]
variable {A B X Y L R : C.Obj}

omit [C.Tensor] [C.Full] in
private theorem comap_cancel (e : A ≅ₒ B) {U V}
    (h : e.hom.comap U = e.hom.comap V) : U = V := by
  simpa only [Hom.map_comap_of_surjective e.bijective.2] using congrArg e.hom.map h

omit [C.Tensor] [C.Full] in
private theorem map_cancel (e : A ≅ₒ B) {U V}
    (h : e.hom.map U = e.hom.map V) : U = V := by
  simpa only [Hom.comap_map_of_injective e.bijective.1] using congrArg e.hom.comap h

variable [C.TensorFlat]

theorem injection {j : A ⟶ₒ B} (hj : Injective j) :
    Band 1 (fun X => (j ⊗ₕ X.id).map) where
  slice X := Zoom.map (Hom.tens_id_injective hj X.flat)
  right {X} Y U := by
    unfold rc
    rw [Y.tensRight.cut_map, ← Hom.comp_map, ← Hom.comp_map, tensRight_map, assoc_nat, id_tens_id]
  comap {X Y} f U := by
    have h : B.id ⊗ₕ f ∘ₒ j ⊗ₕ X.id = j ⊗ₕ Y.id ∘ₒ A.id ⊗ₕ f := by simp
    rw [Hom.map_top, ← Hom.map_comap, ← Hom.comp_comap, h, Hom.comp_comap,
      Hom.comap_map_of_injective (Hom.tens_id_injective hj Y.flat)]

theorem surjection {j : B ⟶ₒ A} (hj : Surjective j) :
    Band 1 (fun X => (j ⊗ₕ X.id).comap) where
  slice X := Zoom.comap (Hom.tens_id_surjective hj X)
  right {X} Y U := by
    have h := assoc_nat j X.id Y.id
    rw [id_tens_id] at h
    apply comap_cancel (assoc B X Y)
    unfold rc
    rw [Hom.comap_map_of_injective (assoc B X Y).bijective.1,
      ← Hom.comp_comap, ← h, Hom.comp_comap,
      Hom.comap_map_of_injective (assoc A X Y).bijective.1,
      Y.tensRight.cut_comap, tensRight_map]
  comap f U := by
    rw [Hom.comap_top, top_inf_eq, ← Hom.comp_comap, ← Hom.comp_comap]
    simp

/-! Invertible factors induce isomorphisms on cuts. -/

omit [C.Tensor] [C.TensorFlat] [C.Full] in
private theorem range_map {e : A ≅ₒ X} {f : B ≅ₒ Y} {s : A ⟶ₒ B} {t : X ⟶ₒ Y}
    (h : f.hom ∘ₒ s = t ∘ₒ e.hom) : f.hom.map s.range = t.range := by
  rw [← Hom.range_comp, h, Hom.range_comp, Iso.range_hom]
  rfl

section

omit [C.Full] [C.TensorFlat]

private theorem assoc_mixed (L Y : C.Obj) (U : X.Cut) :
    (assoc L X Y).hom.map (Y.tensRight.cut (L.tensLeft.cut U)) =
      L.tensLeft.cut (Y.tensRight.cut U) := by
  rw [← U.range_incl, L.tensLeft.cut_range, Y.tensRight.cut_range,
      Y.tensRight.cut_range, L.tensLeft.cut_range]
  exact range_map (assoc_nat L.id U.incl Y.id)

private theorem assoc_left (L R : C.Obj) (U : X.Cut) :
    (assoc L R X).hom.map ((L ⊗ₒ R).tensLeft.cut U) =
      L.tensLeft.cut (R.tensLeft.cut U) := by
  rw [← U.range_incl, (L ⊗ₒ R).tensLeft.cut_range, R.tensLeft.cut_range, L.tensLeft.cut_range]
  have h := assoc_nat L.id R.id U.incl
  rw [id_tens_id] at h
  exact range_map h

private theorem iso_left (e : A ≅ₒ B) (U : X.Cut) :
    (e.tens (.refl X)).hom.map (A.tensLeft.cut U) = B.tensLeft.cut U := by
  rw [← U.range_incl, A.tensLeft.cut_range, B.tensLeft.cut_range]
  apply range_map (e := e.tens (.refl U.sub))
  rw [tensLeft_map, tensLeft_map]
  simp

private theorem unit_left (U : X.Cut) :
    (unitLeft X).hom.map (C.unit.tensLeft.cut U) = U := by
  rw [← U.range_incl, C.unit.tensLeft.cut_range]
  exact range_map (unitLeft_nat U.incl)

private noncomputable def cancelIso (e : L ⊗ₒ R ≅ₒ C.unit) (X : C.Obj) :
    L ⊗ₒ R ⊗ₒ X ≅ₒ X :=
  ((assoc L R X).symm.trans (e.tens (.refl X))).trans (unitLeft X)

private theorem cancel_left (e : L ⊗ₒ R ≅ₒ C.unit) (U : X.Cut) :
    (cancelIso e X).hom.map (L.tensLeft.cut (R.tensLeft.cut U)) = U := by
  rw [cancelIso, Iso.trans_hom, Hom.comp_map, Iso.trans_hom, Hom.comp_map, ← assoc_left,
      Iso.symm_hom_map, iso_left, unit_left]

private theorem second_inj (e : L ⊗ₒ R ≅ₒ C.unit) (X : C.Obj) :
    Injective (R.tensLeft.cut (X := X)) := by
  intro U V h
  rw [← cancel_left e U, h, cancel_left]

theorem invertible_bijective (e : L ⊗ₒ R ≅ₒ C.unit) (X : C.Obj) :
    Bijective (L.tensLeft.cut (X := X)) := by
  let e' := (braid R L).trans e
  refine ⟨second_inj e' X, fun U => ⟨(cancelIso e' X).hom.map (R.tensLeft.cut U), ?_⟩⟩
  apply second_inj e
  apply map_cancel (cancelIso e' X)
  rw [cancel_left]

end

variable [C.TensorVol]

theorem invertible_slice (e : L ⊗ₒ R ≅ₒ C.unit) (hL : 0 < L.vol) (X : C.Obj) :
    Zoom L.vol (L.tensLeft.cut (X := X)) where
  pos := hL
  len_diff a b := by
    have h (U : X.Cut) : len (L.tensLeft.cut U) = L.vol * len U := by
      have h₁ : L.tensLeft.cut U = (L.id ⊗ₕ U.incl).map ⊤ := rfl
      rw [h₁, Hom.len_map_of_injective (Hom.id_tens_injective U.incl_injective L.flat),
        Obj.len_top, TensorVol.vol_tens, Obj.Cut.vol_sub]
    rw [h, h, mul_sub]
  le_iff := by
    intro a b
    rw [← inf_eq_left, ← L.tensLeft.cut_inf, (invertible_bijective e X).1.eq_iff, inf_eq_left]
  full _ _ := (invertible_bijective e X).2 _

/-- An invertible factor gives the rescaling band. -/
theorem invertible (e : L ⊗ₒ R ≅ₒ C.unit) (hL : 0 < L.vol) (A : C.Obj) :
    Band L.vol (fun X U => (assoc L A X).hom.comap (L.tensLeft.cut U)) where
  slice X := (invertible_slice e hL _).then_one (.comap (assoc L A X).bijective.2)
  right {X} Y U := by
    have a := (assoc L A X).bijective.2
    apply map_cancel (assoc L A (X ⊗ₒ Y))
    unfold rc
    rw [Hom.map_comap_of_surjective (assoc _ _ _).bijective.2,
      L.tensLeft.cut_map, tensLeft_map,
      ← Hom.comp_map (assoc L A _).hom, ← pentagon,
      Hom.comp_map, Hom.comp_map, ← tensRight_map, ← Y.tensRight.cut_map,
      Hom.map_comap_of_surjective a, assoc_mixed]
  comap {X Y} f U := by
    have h := assoc_nat L.id A.id f
    rw [id_tens_id] at h
    rw [L.tensLeft.cut_comap, L.tensLeft.cut_top, Hom.comap_top, top_inf_eq,
      ← Hom.comp_comap, ← Hom.comp_comap, tensLeft_map, ← h]

private theorem whole {B : C.Obj} (e : L ⊗ₒ R ≅ₒ C.unit)
    (hL : 0 < L.vol) (hB : B.vol = L.vol) :
    ∃ (A : C.Obj) (_ : A.vol = 1)
      (u : ∀ X : C.Obj, (A ⊗ₒ X).Cut → (B ⊗ₒ X).Cut),
      Band L.vol u ∧ (∀ X, u X ⊥ = ⊥) ∧ (∀ X, u X ⊤ = ⊤) := by
  refine ⟨R ⊗ₒ B, ?_, _, (invertible e hL _).then_one
    (injection (cancelIso e B).bijective.1), ?_, ?_⟩
  · rw [TensorVol.vol_tens, hB, mul_comm, ← TensorVol.vol_tens,
      e.vol_eq, TensorVol.vol_unit]
  · intro X
    rw [L.tensLeft.cut_bot, Hom.comap_bot, Iso.ker_hom, Hom.map_bot]
  · intro X
    rw [L.tensLeft.cut_top, Hom.comap_top, Hom.map_top]
    exact Hom.range_eq_top.mpr (Hom.tens_id_surjective (cancelIso e B).bijective.2 X)

/-- Realize a positive-width interval by a volume-one object, with
the same identification available after taking right cylinders. -/
theorem between {P Q : B.Cut} (h : P ≤ Q) {m : ℝ} (hm : len Q - len P = m)
    (hp : 0 < m) (e : L ⊗ₒ R ≅ₒ C.unit) (hL : L.vol = m) :
    ∃ (A : C.Obj) (_ : A.vol = 1)
      (u : ∀ X : C.Obj, (A ⊗ₒ X).Cut → (B ⊗ₒ X).Cut),
      Band m u ∧ (∀ X, u X ⊥ = X.tensRight.cut P) ∧ (∀ X, u X ⊤ = X.tensRight.cut Q) := by
  rw [← hL] at hp hm ⊢
  let U := Q.incl.comap P
  have hP : Q.incl.map U = P := by
    unfold U
    rw [Q.incl.map_comap, Q.range_incl, inf_eq_right.mpr h]
  have hv : U.quot.vol = L.vol := by
    rw [U.vol_quot, Q.vol_sub, ← Q.len_incl_map U, hP, hm]
  obtain ⟨A,hA,u,b,bot,top⟩ := whole e hp hv
  refine ⟨A,hA,_,(b.then_one (surjection U.proj_surjective)).then_one
    (injection Q.incl_injective), ?_, ?_⟩
  · intro X
    rw [bot, Hom.comap_bot, ← tensRight_map, ← tensRight_map, ← X.tensRight.cut_ker,
      U.ker_proj, ← X.tensRight.cut_map, hP]
  · intro X
    rw [top, Hom.comap_top, Hom.map_top, ← tensRight_map, ← X.tensRight.cut_range, Q.range_incl]

variable {m : ℝ}
variable {u : ∀ X : C.Obj, (A ⊗ₒ X).Cut → (B ⊗ₒ X).Cut}

omit [C.TensorVol]

theorem old_le (b : Band m u) (U : X.Cut) :
    u X ⊤ ⊓ B.tensLeft.cut U ≤ u X (A.tensLeft.cut U) := by
  rw [← U.ker_proj, B.tensLeft.cut_ker, A.tensLeft.cut_ker,
    ← Hom.comap_bot, ← Hom.comap_bot, tensLeft_map, tensLeft_map, b.comap]
  exact inf_le_inf le_rfl ((B.id ⊗ₕ U.proj).comap_mono bot_le)

omit [C.TensorFlat] in
theorem comap_iso (b : Band m u) (e : X ≅ₒ Y) (U : (A ⊗ₒ Y).Cut) :
    u X ((A.id ⊗ₕ e.hom).comap U) = (B.id ⊗ₕ e.hom).comap (u Y U) := by
  apply le_antisymm
  · rw [b.comap]; exact inf_le_right
  · let V := (A.id ⊗ₕ e.hom).comap U
    have h : u Y U ≤ (B.id ⊗ₕ e.symm.hom).comap (u X V) := by
      have k := (b.comap e.symm.hom V).le.trans inf_le_right
      simpa [V, ← Hom.comp_comap] using k
    have k := (B.id ⊗ₕ e.hom).comap_mono h
    simpa [← Hom.comp_comap] using k

end OAI.NumberTheory.BSD.C03.ExtD.Trial.Band

/-! ## Constructing bridges from bands -/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input} {x y z : I.S.Obj} (A : Cat.Ambient I.m)

private theorem right_eq (U : (A.model.obj x).Cut) (y : I.S.Obj) :
    A.right y U =
      (A.rightIso x y).hom.comap ((A.plain.obj y).tensRight.cut U) := by
  rw [← im_eq]
  exact Iso.hom_symm_map ..

private theorem right_rc (U : (A.model.obj y).Cut) (z : I.S.Obj) :
    A.right z U =
      (A.b.id ⊗ₕ (A.plainIso y z).hom).comap (rc (A.plain.obj z) U) := by
  rw [right_eq, rc, Cat.Ambient.rightIso, Iso.trans_hom, Hom.comp_comap,
    Iso.tens_hom, Iso.refl_hom]
  symm
  apply congrArg
  rw [← im_eq, Iso.symm_hom_map]

private theorem old_eq (U : (I.m.obj y).Cut) :
    A.old U = A.b.tensLeft.cut (A.F.cut U) := by
  rw [Cat.Ambient.old, ← U.range_incl, A.F.cut_range, A.b.tensLeft.cut_range]
  change (A.b.tensLeft.comp A.F).cut _ = _
  rw [AddFun.cut_range]; rfl

variable [Laws]

private theorem move_right (U : (A.model.obj x ⊗ₒ A.plain.obj y).Cut) (z : I.S.Obj) :
    (A.rightIso x (y ⊗ₚ z)).hom.comap (
      ((A.model.obj x).id ⊗ₕ (A.plainIso y z).hom).comap (rc (A.plain.obj z) U)) =
    (reassoc A x y z).hom.map (A.right z ((A.rightIso x y).hom.comap U)) := by
  symm
  rw [im_eq, ← Hom.comp_comap, ← Hom.comp_comap, Laws.rii_assoc,
    Hom.comp_comap, Hom.comp_comap, rc]
  erw [cm_im,
    right_eq, AddFun.cut_comap, tensRight_map]

/-- For any genuine interval we have a bridge of scale its width. -/
theorem bridge (T : Trial I) {P Q : T.Cut x} (h : P ≤ Q)
    {m : ℝ} (mass : len Q - len P = m) (pos : 0 < m) :
    Nonempty (Bridge T P Q m) := by
  obtain ⟨L,R,hL,⟨e⟩⟩ := I.inv m pos
  let e' : T.A.F.obj L ⊗ₒ T.A.F.obj R ≅ₒ T.A.H.unit :=
    ((T.A.F.tensIso _ _).symm.trans (T.A.F.mapIso e)).trans T.A.F.unitIso
  obtain ⟨a,ha,u,b,bot,top⟩ := Band.between h mass pos e' ((T.A.volF L).trans hL)
  let C : Cat.Ambient I.m := { T.A with b := a }
  exact ⟨{
    le := h
    mass := mass
    A := C
    vol_b := ha
    lift := fun {y} U => (T.A.rightIso x y).hom.comap (u (T.A.plain.obj y) U)
    zoom y := (b.slice _).then_one (.comap (T.A.rightIso x y).bijective.2)
    lift_bot y := by rw [bot, right_eq]
    lift_top y := by rw [top, right_eq]
    lift_right {y} z U := by
      rw [right_rc C]
      change (T.A.rightIso x _).hom.comap (
        u _ ((a.id ⊗ₕ (T.A.plainIso y z).hom).comap _)) = _
      erw [b.comap_iso, b.right]
      exact move_right ..
    lift_comap {y z} f U := by
      change (T.A.rightIso x y).hom.comap (
        u _ ((a.id ⊗ₕ T.A.F.map f).comap U)) = _
      rw [b.comap, Hom.comap_inf, top, right_eq,
        ← Hom.comp_comap, ← Hom.comp_comap, Laws.rii_nat]
      rfl
    old_le {y} U := by
      rw [old_eq C, ← Hom.gc, im_inf, right_eq, im_cm, Laws.rii_old, ← top]
      exact b.old_le _
  }⟩

end OAI.NumberTheory.BSD.C03.ExtD.Trial
