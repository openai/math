module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

/-- A depth is an invertible lattice inside the unit, equal on generic fibers. -/
@[ext]
structure Depth (A : Arith.{u}) where
  sub : Subobject (𝟙_ A.C)
  isEquivalence : (tensorRight (sub : A.C)).IsEquivalence
  full : IsIso (A.η.map sub.arrow)

namespace Depth

variable (d e : Depth A)

abbrev obj : A.C := d.sub
abbrev ι : d.obj ⟶ 𝟙_ A.C := d.sub.arrow

-- Depth fields not made instances: `d` need not be inferable without unfolding.
instance : (tensorRight d.obj).IsEquivalence := d.isEquivalence
instance : IsIso (A.η.map d.ι) := d.full

instance : Zero (Depth A) where
  zero := {
    sub := ⊤
    isEquivalence := Functor.isEquivalence_of_iso
      ((tensoringRight A.C).mapIso (asIso (⊤ : Subobject (𝟙_ A.C)).arrow)
        ≪≫ rightUnitorNatIso A.C).symm
    full := by infer_instance
  }

/-- The tensor product arrow for `d+e`. -/
def prod : d.obj ⊗ e.obj ⟶ 𝟙_ A.C :=
  (d.ι ⊗ₘ e.ι) ≫ (ρ_ _).hom

instance : Mono (prod d e) := by
  unfold prod
  rw [tensorHom_def]
  have : Mono (d.ι ▷ e.obj) := (tensorRight e.obj).map_mono d.ι
  infer_instance

instance : IsIso (A.η.map (prod d e)) := by
  unfold prod
  rw [Functor.map_comp, Functor.Monoidal.map_tensor]
  infer_instance

instance : Add (Depth A) where
  add d e := {
    sub := Subobject.mk (prod d e)
    isEquivalence := Functor.isEquivalence_of_iso
      ((tensoringRight A.C).mapIso (Subobject.underlyingIso (prod d e))
        ≪≫ tensorRightTensor _ _).symm
    full := by rw [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp]; infer_instance
  }

@[simp] theorem zero_sub : (0 : Depth A).sub = ⊤ := rfl

instance : IsIso (ι (0 : Depth A)) := inferInstanceAs (IsIso (⊤ : Subobject (𝟙_ A.C)).arrow)

def addIso : (d+e).obj ≅ d.obj ⊗ e.obj := Subobject.underlyingIso (prod d e)

@[reassoc (attr := simp)]
lemma addIso_inv_ι :
    (addIso d e).inv ≫ (d+e).ι = (d.ι ⊗ₘ e.ι) ≫ (ρ_ _).hom := by
  rw [Iso.inv_comp_eq]
  exact (Subobject.underlyingIso_hom_comp_eq_mk (prod d e)).symm

lemma eq_of_iso (i : d.obj ≅ e.obj) (h : i.hom ≫ e.ι = d.ι) : d = e :=
  Depth.ext (Subobject.eq_of_comm i h)

theorem comm : d + e = e + d := by
  apply Depth.ext
  apply Subobject.mk_eq_mk_of_comm _ _ (β_ _ _)
  unfold prod
  rw [← BraidedCategory.braiding_naturality_assoc]
  simp
  monoidal

theorem plus_zero : d + 0 = d := by
  symm
  apply eq_of_iso _ _ ((ρ_ _).symm ≪≫
    (whiskerLeftIso _ (asIso (ι (0 : Depth A)))).symm ≪≫ (addIso d 0).symm)
  simp [whiskerLeft_comp_tensorHom_assoc]

theorem assoc (x : Depth A) : (d + e) + x = d + (e + x) := by
  apply Depth.ext
  apply Subobject.mk_eq_mk_of_comm _ _
    (whiskerRightIso (addIso d e) _ ≪≫ α_ _ _ _ ≪≫ (whiskerLeftIso _ (addIso e x)).symm)
  unfold prod
  simp
  rw [← cancel_epi ((addIso d e).inv ▷ x.obj), ← comp_whiskerRight_assoc]
  rw [whiskerLeft_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, addIso_inv_ι, addIso_inv_ι]
  simp
  monoidal

instance : AddCommMonoid (Depth A) where
  add_zero := plus_zero
  zero_add d := (comm 0 d).trans (plus_zero d)
  add_comm := comm
  add_assoc := assoc
  nsmul := nsmulRec

/-- Larger depths give smaller lattices. -/
instance : PartialOrder (Depth A) :=
  PartialOrder.lift (fun d => OrderDual.toDual d.sub) (fun _ _ => Depth.ext)

lemma le_def : d ≤ e ↔ e.sub ≤ d.sub := Iff.rfl

/-- Degree lost on the unit. -/
def cost : ℝ := -deg d.obj

/-- Downshift autoequivalence, tensoring with the shifted unit on the right. -/
abbrev functor : A.C ⥤ A.C := tensorRight d.obj

/-- Transition transformation. -/
def transition : d.functor ⟶ 𝟭 A.C :=
  (tensoringRight A.C).map d.ι ≫ (rightUnitorNatIso A.C).hom

/-- Transition arrow. -/
def tr (X : A.C) : X ⊗ d.obj ⟶ X :=
  (X ◁ d.ι) ≫ (ρ_ X).hom

/-- The shifted lattice. -/
def down (X : A.C) : Subobject X :=
  imageSubobject (d.tr X)

/-- The shifted sublattice. -/
def onSub {X : A.C} (S : Subobject X) : Subobject X :=
  (d.down S).push S.arrow

/-- The condition that a depth annihilates X. -/
def Kills (X : A.C) : Prop := d.tr X = 0

/-- Reduction at the given depth. -/
abbrev red (X : A.C) : A.C := (d.down X).quot

abbrev π (X : A.C) : X ⟶ d.red X := (d.down X).proj

def Coprm : Prop := d.sub ⊔ e.sub = ⊤

end Depth

structure Shift (A : Arith.{u}) where
  weight : ℝ
  weight_pos : 0 < weight
  toFun : ℝ → Depth A
  map_add' (s t : ℝ) : 0 ≤ s → 0 ≤ t → toFun (s+t) = toFun s + toFun t
  of_nonpos' (s : ℝ) : s ≤ 0 → toFun s = 0
  cost_apply' (s : ℝ) : (toFun s).cost = weight * max s 0

instance : CoeFun (Shift A) (fun _ => ℝ → Depth A) := ⟨Shift.toFun⟩

namespace Shift

variable (v w : Shift A) {s t : ℝ}

lemma map_add (hs : 0 ≤ s) (ht : 0 ≤ t) : v (s+t) = v s + v t := v.map_add' s t hs ht

lemma of_nonpos (hs : s ≤ 0) : v s = 0 := v.of_nonpos' s hs

@[simp] lemma map_zero : v 0 = 0 := v.of_nonpos le_rfl

lemma cost_apply (hs : 0 ≤ s) : (v s).cost = v.weight * s :=
  (v.cost_apply' s).trans (by rw [max_eq_left hs])

def Coprm : Prop := ∀ s t, (v s).Coprm (w t)

end Shift

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
