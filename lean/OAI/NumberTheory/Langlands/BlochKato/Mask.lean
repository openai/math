module

public import OAI.NumberTheory.Langlands.BlochKato.LHom
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mask: real simple function for a specified sigma algebra

Just a wrapper around `SimpleFunc` with the sigma algebra an explicit argument.
Used for prime axis patches. Pointwise, not modulo a.e.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open MeasureTheory

variable {α : Type*}

/-- Real simple function. -/
def Mask (m : MeasurableSpace α) := @SimpleFunc α m ℝ
  deriving AddCommGroup, Module ℝ, Lattice, IsOrderedAddMonoid

namespace Mask

variable {m : MeasurableSpace α}

instance : FunLike (Mask m) α ℝ := inferInstanceAs (FunLike (@SimpleFunc α m ℝ) α ℝ)

@[ext] theorem ext {f g : Mask m} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem le_def {f g : Mask m} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

section
variable (f g : Mask m) (x : α)
@[simp] theorem zero_apply : (0 : Mask m) x = 0 := rfl
@[simp] theorem add_apply : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply : (-f) x = -f x := rfl
@[simp] theorem sub_apply : (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply (r : ℝ) : (r • f) x = r * f x := rfl
@[simp] theorem inf_apply : (f ⊓ g) x = min (f x) (g x) := rfl
@[simp] theorem sup_apply : (f ⊔ g) x = max (f x) (g x) := rfl
@[simp] theorem abs_apply : |f| x = |f x| := rfl
theorem measurable : Measurable[m] f := SimpleFunc.measurable f
theorem finite : (Set.range f).Finite := SimpleFunc.finite_range f

theorem bounded : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |f x| ≤ c := by
  obtain ⟨c, hc⟩ := (f.finite.image abs).bddAbove
  exact ⟨_, le_max_left .., fun x => le_max_of_le_right (hc ⟨_, ⟨x, rfl⟩, rfl⟩)⟩

end

theorem nonneg_iff {f : Mask m} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := Iff.rfl

instance : PosSMulMono ℝ (Mask m) where
  smul_le_smul_of_nonneg_left _ h _ _ hfg x :=
    mul_le_mul_of_nonneg_left (le_def.mp hfg x) h

def mk (f : α → ℝ) (hm : Measurable[m] f) (hf : (Set.range f).Finite) : Mask m :=
  ⟨f, fun _ => hm (measurableSet_singleton _), hf⟩

@[simp] theorem coe_mk (f : α → ℝ) (hm : Measurable[m] f) (hf : (Set.range f).Finite) :
    ⇑(mk f hm hf) = f := rfl

/-- Constant mask. -/
def const : LHom ℝ (Mask m) where
  toFun := SimpleFunc.const α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] theorem const_apply (c : ℝ) (x : α) : (const c : Mask m) x = c := rfl

def piece {s : Set α} (hs : MeasurableSet[m] s) (c : ℝ) : Mask m :=
  SimpleFunc.piecewise s hs (SimpleFunc.const α c) 0

@[simp] theorem coe_piece {s : Set α} (hs : MeasurableSet[m] s) (c : ℝ) :
    ⇑(piece hs c) = s.indicator (fun _ => c) := rfl

/-- Indicator times constant. -/
def patch {s : Set α} (hs : MeasurableSet[m] s) : LHom ℝ (Mask m) where
  toFun := piece hs
  map_add' _ _ := by
    ext x; by_cases h : x ∈ s <;> simp [h]
  map_smul' _ _ := by
    ext x; by_cases h : x ∈ s <;> simp [h]
  map_sup' _ _ := by
    ext x; by_cases h : x ∈ s <;> simp [h]
  map_inf' _ _ := by
    ext x; by_cases h : x ∈ s <;> simp [h]

@[simp] theorem coe_patch {s : Set α} (hs : MeasurableSet[m] s) (c : ℝ) :
    ⇑(patch hs c) = s.indicator (fun _ => c) := rfl

/-- Promote to larger sigma algebra. -/
def push {n : MeasurableSpace α} (h : m ≤ n) : LHom (Mask m) (Mask n) where
  toFun f := mk f (f.measurable.mono h le_rfl) f.finite
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] theorem coe_push {n : MeasurableSpace α} (h : m ≤ n) (f : Mask m) :
    ⇑(push h f) = f := rfl

variable [n : MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem integrable (f : Mask m) (h : m ≤ n) : Integrable f μ := by
  obtain ⟨c, -, hc⟩ := f.bounded
  refine (integrable_const c).mono' (f.measurable.mono h le_rfl).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hc x)

variable (μ) in
/-- Integral as a linear map. -/
def int (h : m ≤ n) : Mask m →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.integrable h) (g.integrable h)
  map_smul' c f := integral_const_mul c f

theorem int_def (h : m ≤ n) (f : Mask m) : int μ h f = ∫ x, f x ∂μ := rfl

theorem int_mono (h : m ≤ n) : Monotone (int μ h) :=
  fun f g le => integral_mono (f.integrable h) (g.integrable h) (le_def.mp le)

end Mask

end OAI.NumberTheory.Langlands.BlochKato
