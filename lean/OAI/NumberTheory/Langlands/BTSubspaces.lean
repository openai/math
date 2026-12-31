module

public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# BT subspaces, scalar bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BT

/-- A shift-stable sublattice. -/
@[ext] structure Subspace (X : Type*) [Lattice X] [Ranked X] [BT X] where
  has : X → Prop
  sup {x y} : has x → has y → has (x ⊔ y)
  inf {x y} : has x → has y → has (x ⊓ y)
  shifted {x} : has x → ∀ t, has (shift x t)

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

abbrev Subspace.Pt (S : Subspace X) := Subtype S.has

namespace Subspace
variable (S : Subspace X)

instance : Lattice S.Pt := Subtype.lattice (fun _ _ => S.sup) (fun _ _ => S.inf)

instance : Ranked S.Pt where
  rk x := rk x.val
  rk_strictMono x y h := rk_strictMono (a := x.val) (b := y.val) h
  rk_sup_add_rk_inf x y := rk_sup_add_rk_inf x.val y.val

instance : BT S.Pt where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg
  shift x t := ⟨_, S.shifted x.property t⟩
  shift_zero x := Subtype.ext (shift_zero x.val)
  shift_shift x s t := Subtype.ext (shift_shift x.val s t)
  shift_mono {x y} _ _ := shift_mono (x := x.val) (y := y.val)
  rk_shift x t := rk_shift x.val t
  integrable_gap x y := BT.integrable_gap x.val y.val

instance [MetricSpace X] [BTMetric X] : BTMetric S.Pt where
  dist_eq_d₂ x y := dist_eq_d₂ x.val y.val

@[simp] theorem mass_pt : BT.mass S.Pt = BT.mass X := rfl

variable {S}

@[simp] theorem val_sup (x y : S.Pt) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : S.Pt) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_shift (x : S.Pt) (t : ℝ) : (shift x t).val = shift x.val t := rfl
@[simp] theorem rk_def (x : S.Pt) : rk x = rk x.val := rfl

end Subspace

def bounds (o : X) : Subspace X where
  has := IsScalarBound o
  sup := IsScalarBound.sup
  inf := IsScalarBound.inf
  shifted := IsScalarBound.shift

end OAI.NumberTheory.Langlands.BT

namespace OAI.NumberTheory.Langlands.ScalarBound

variable {X : Type*} [Lattice X] [Ranked X] [BT X] (o : X)

instance : Lattice (ScalarBound o) := inferInstanceAs (Lattice (BT.bounds o).Pt)
instance : Ranked (ScalarBound o) := inferInstanceAs (Ranked (BT.bounds o).Pt)
instance : BT (ScalarBound o) := inferInstanceAs (BT (BT.bounds o).Pt)
instance [MetricSpace X] [BTMetric X] : BTMetric (ScalarBound o) where
  dist_eq_d₂ x y := dist_eq_d₂ x.val y.val

@[simp] theorem mass : BT.mass (ScalarBound o) = BT.mass X := rfl

instance : Nonempty (ScalarBound o) := ⟨o, .refl o⟩

variable {o}

@[simp] theorem val_sup (x y : ScalarBound o) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : ScalarBound o) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_shift (x : ScalarBound o) (t : ℝ) : (shift x t).val = shift x.val t := rfl
@[simp] theorem rk_def (x : ScalarBound o) : rk x = rk x.val := rfl

theorem isScalarBound (x y : ScalarBound o) : IsScalarBound x y :=
  x.property.symm.trans y.property

instance [RankCC X] : RankCC (ScalarBound o) := by
  let := BT.metricSpace X
  apply BTMetric.rankCC_of_isComplete_Icc
  intro a b
  have h : Isometry (Subtype.val : ScalarBound o → X) :=
    Isometry.of_dist_eq fun _ _ => rfl
  rw [← h.isUniformInducing.isComplete_iff]
  have him : Subtype.val '' Set.Icc a b = Set.Icc a.val b.val := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hx
      exact ⟨⟨x, .of_mem a.property b.property hx.1 hx.2⟩, hx, rfl⟩
  rw [him]
  exact BTMetric.isComplete_Icc _ _

theorem denseRange_val [MetricSpace X] [BTMetric X] :
    DenseRange (Subtype.val : ScalarBound o → X) := by
  simpa [DenseRange] using dense_isScalarBound o

end OAI.NumberTheory.Langlands.ScalarBound
