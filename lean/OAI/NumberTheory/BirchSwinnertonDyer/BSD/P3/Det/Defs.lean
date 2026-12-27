module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open CategoryTheory Filter MeasureTheory
open scoped ENNReal Topology
open BSD.P3.Vol BSD.Bound

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
  {X Y : C}

def Nuclear (f : X ⟶ Y) : Prop :=
  ∃ q : Growth, ∀ s : ℝ, 0 ≤ s → ocost f (-s) ≤ ENNReal.ofReal (q s)

/-- A nuclear perturbation of identity. -/
def Pivot (f : X ⟶ X) : Prop :=
  Nuclear (f - 𝟙 X)

/-- A variant of ω(e^t f) with a supremum instead of a sum
and weights exp(−s/4) instead of exp(−s/2). -/
def massCost (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s), ENNReal.ofReal (Real.exp (-s / 4)) * ocost f (-(t + s))

/-- Average of H(v) over v ∈ [R,2R], in coordinates v = Rx. -/
def avg (H : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..2, H (R * x)

/-- Average width of images of the unit ball. -/
def costAvg (f : X ⟶ Y) (R : ℝ) : ℝ :=
  avg (fun v => (ocost f (-Real.log v)).toReal) R

def refAvg (f : X ⟶ X) [IsIso f] (R : ℝ) : ℝ :=
  costAvg (f - 𝟙 X) R - costAvg (inv f - 𝟙 X) R

open Classical in
def D (f : X ⟶ X) : EReal :=
  if _ : IsIso f then ↑(limUnder atTop (refAvg f)) else ⊥

@[simp] theorem D_ne_top (f : X ⟶ X) : D f ≠ ⊤ := by
  unfold D
  split <;> simp

theorem D_ne_bot_iff (f : X ⟶ X) : D f ≠ ⊥ ↔ IsIso f := by
  unfold D
  split <;> simp [*]

@[simp] theorem D_ne_bot (f : X ⟶ X) [IsIso f] : D f ≠ ⊥ :=
  (D_ne_bot_iff _).mpr inferInstance

theorem D_toReal (f : X ⟶ X) [IsIso f] : (D f).toReal = limUnder atTop (refAvg f) := by
  simp [D, show IsIso f from inferInstance]

theorem coe_toReal_D (f : X ⟶ X) [IsIso f] : ↑(D f).toReal = D f :=
  EReal.coe_toReal (D_ne_top _) (D_ne_bot _)

@[simp] theorem costAvg_neg (f : X ⟶ Y) (R : ℝ) : costAvg (-f) R = costAvg f R := by
  simp [costAvg]

/-- If A²=0, the two terms of the canonical defining formula cancel term-by-term. -/
theorem D_id_add_of_sq_zero (a : X ⟶ X) (h : a ≫ a = 0) : D (𝟙 X + a) = 0 := by
  have h₁ : (𝟙 X - a) ≫ (𝟙 X + a) = 𝟙 X := by
    simp [Preadditive.comp_add, Preadditive.sub_comp, h]
  have : IsIso (𝟙 X + a) := ⟨𝟙 X - a, by
    simp [Preadditive.comp_sub, Preadditive.add_comp, h], h₁⟩
  have h' : refAvg (𝟙 X + a) = fun _ => 0 := by
    funext R
    unfold refAvg
    rw [IsIso.inv_eq_of_inv_hom_id h₁, show 𝟙 X - a - 𝟙 X = -a by abel]
    simp
  rw [← coe_toReal_D _, D_toReal, h', tendsto_const_nhds.limUnder_eq, EReal.coe_zero]

theorem D_of_sq_zero (f : X ⟶ X) (h : (f - 𝟙 X) ≫ (f - 𝟙 X) = 0) : D f = 0 := by
  simpa using D_id_add_of_sq_zero _ h

@[simp] theorem D_id (X : C) : D (𝟙 X) = 0 :=
  D_of_sq_zero _ (by simp)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
