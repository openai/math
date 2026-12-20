module
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Slope laws: definitions

Finite measures on the line with finite first absolute moment.
We use *total* units throughout, not averages. E.g. `moment` is the integral
of the coordinate, not that integral divided by mass. Multiplication is
convolution. The topology controls first moments as well as weak convergence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Set
open scoped ENNReal NNReal

structure SLaw where
  μ : Measure ℝ
  [finite : IsFiniteMeasure μ]
  integrable : Integrable (fun x ↦ x) μ

attribute [instance] SLaw.finite

namespace SLaw

lemma ext {a b : SLaw} (h : a.μ = b.μ) : a = b := by
  cases a; cases b; cases h; rfl

instance : Zero SLaw := ⟨⟨0, by simp⟩⟩
instance : Add SLaw :=
  ⟨fun a b ↦ ⟨a.μ + b.μ, a.integrable.add_measure b.integrable⟩⟩

def dirac (t : ℝ) : SLaw := ⟨Measure.dirac t, integrable_dirac (by simp)⟩

instance : One SLaw := ⟨dirac 0⟩
instance : Mul SLaw :=
  ⟨fun a b ↦ ⟨a.μ.conv b.μ, by
    unfold Measure.conv
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (a.integrable.comp_fst _).add (b.integrable.comp_snd _)⟩⟩

instance : SMul ℝ≥0 SLaw :=
  ⟨fun c a ↦ ⟨c • a.μ, a.integrable.smul_measure ENNReal.coe_ne_top⟩⟩

@[simp] lemma μ_zero : (0 : SLaw).μ = 0 := rfl
@[simp] lemma μ_add (a b : SLaw) : (a + b).μ = a.μ + b.μ := rfl
@[simp] lemma μ_dirac (t) : (dirac t).μ = Measure.dirac t := rfl
@[simp] lemma μ_one : (1 : SLaw).μ = Measure.dirac 0 := rfl
@[simp] lemma μ_mul (a b : SLaw) : (a * b).μ = a.μ.conv b.μ := rfl
@[simp] lemma μ_smul (c : ℝ≥0) (a : SLaw) : (c • a).μ = c • a.μ := rfl

instance : CommSemiring SLaw where
  nsmul := nsmulRec
  zero_add a := ext (zero_add a.μ)
  add_zero a := ext (add_zero a.μ)
  add_comm a b := ext (add_comm a.μ b.μ)
  add_assoc a b c := ext (add_assoc a.μ b.μ c.μ)
  one_mul a := ext (Measure.dirac_zero_conv a.μ)
  mul_one a := ext (Measure.conv_dirac_zero a.μ)
  mul_comm a b := ext (Measure.conv_comm a.μ b.μ)
  mul_assoc a b c := ext (Measure.conv_assoc a.μ b.μ c.μ)
  zero_mul a := ext (Measure.zero_conv a.μ)
  mul_zero a := ext (Measure.conv_zero a.μ)
  left_distrib a b c := ext (Measure.conv_add a.μ b.μ c.μ)
  right_distrib a b c := ext (Measure.add_conv a.μ b.μ c.μ)

instance : Module ℝ≥0 SLaw :=
  Function.Injective.module ℝ≥0 ⟨⟨μ, μ_zero⟩, μ_add⟩ (fun _ _ h ↦ ext h) μ_smul

instance : IsScalarTower ℝ≥0 SLaw SLaw where
  smul_assoc c a b := ext (Measure.conv_smul_left a.μ b.μ c)

instance : Inhabited SLaw := ⟨0⟩

def mass (a : SLaw) : ℝ := a.μ.real univ
def moment (a : SLaw) : ℝ := ∫ x, x ∂a.μ
def call (a : SLaw) (t : ℝ) : ℝ := ∫ x, max (x - t) 0 ∂a.μ
def put (a : SLaw) (t : ℝ) : ℝ := ∫ x, max (t - x) 0 ∂a.μ
def dev (a : SLaw) (t : ℝ) : ℝ := ∫ x, |x - t| ∂a.μ

/-- Decreasing quantile, defined on the open interval from zero to mass.
At jumps take the left-continuous choice; equivalently
`t ≤ a.quant r` iff `r ≤ a.μ.real (Ici t)`. -/
def quant (a : SLaw) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < a.mass then sSup {t | r ≤ a.μ.real (Ici t)} else 0

instance : TopologicalSpace SLaw :=
  TopologicalSpace.induced (fun a ↦ (a.call, a.put)) inferInstance

/-- Scale mass by a real (negative sends to zero). -/
def scale (a : SLaw) (c : ℝ) : SLaw := c.toNNReal • a
/-- Normalize mass to one unless zero. -/
def normalize (a : SLaw) : SLaw := a.scale a.mass⁻¹
def restrict (a : SLaw) (s : Set ℝ) : SLaw := ⟨a.μ.restrict s, a.integrable.restrict⟩

def map (a : SLaw) (f : ℝ → ℝ) (hf : Integrable f a.μ) : SLaw :=
  ⟨a.μ.map f, (integrable_map_measure (by fun_prop) hf.aemeasurable).2 hf⟩

def shift (a : SLaw) (t : ℝ) : SLaw := a * dirac t
def dilate (a : SLaw) (c : ℝ) : SLaw := a.map (c * ·) (a.integrable.const_mul c)
def reflect (a : SLaw) : SLaw := a.map (- ·) a.integrable.neg

/-- Stochastic comparison. No mass hypothesis. -/
def TailLE (a b : SLaw) : Prop :=
  ∀ t : ℝ, a.μ.real (Ici t) ≤ b.μ.real (Ici t)

def CallLE (a b : SLaw) : Prop := ∀ t, a.call t ≤ b.call t
def PutLE (a b : SLaw) : Prop := ∀ t, a.put t ≤ b.put t

/-- Lower bound on support. -/
def Lower (a : SLaw) (l : ℝ) : Prop := ∀ᵐ x ∂a.μ, l ≤ x
/-- Upper bound on support. -/
def Upper (a : SLaw) (u : ℝ) : Prop := ∀ᵐ x ∂a.μ, x ≤ u

/-- Family has bounded mass and uniformly integrable tails along a filter.
Call bounds at large positive thresholds and put bounds at large negative thresholds. -/
def UI {ι : Type*} (a : ι → SLaw) (l : Filter ι) : Prop :=
  (∃ C, ∀ᶠ i in l, (a i).mass ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (a i).call t ≤ ε ∧ (a i).put (-t) ≤ ε

end SLaw
end OAI.NumberTheory.BSD.RADCOM
