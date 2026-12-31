module

public import OAI.NumberTheory.Langlands.Bose.InBand
public import OAI.NumberTheory.Langlands.Bose.LiquidSigma
public import OAI.Analysis.Langlands.Square.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Energy formulas

Apportion half the single-panel surface cost to that panel.
A pair of panels has energy given by a slice correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open Analysis.Langlands.Square _root_.MeasureTheory

/-- The band condition for an *excess* `f`. -/
structure Band (a b : ℝ) (f : ℂ → ℝ) : Prop where
  pos : 0 < a
  pl : IsPL f
  nonneg : ∀ z, 0 ≤ f z
  mem : ∀ z, 0 < f z → a < D z ∧ D z < b

lemma Band.inBand {a b : ℝ} {f : ℂ → ℝ} (h : Band a b f) (B : Body) :
    InBand a b B (fun z => B z + f z) where
  pos := h.pos
  pl := B.isPL.add h.pl
  le z := le_add_of_nonneg_right (h.nonneg z)
  mem z hz := h.mem z (by simpa using hz)

lemma Band.zero {a : ℝ} (ha : 0 < a) (b : ℝ) : Band a b (0 : ℂ → ℝ) :=
  ⟨ha, IsPL.const _, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim⟩

lemma Band.at_zero {a b : ℝ} {f : ℂ → ℝ} (h : Band a b f) : f 0 = 0 := by
  simpa using (h.inBand 0).at_zero

/-- Charge for one excess, before halving it. -/
def amount (f : ℂ → ℝ) : ℝ := ∫ x, f x.snd ∂liquid3

/-- Gaussian anchor cost (= unnormalized square angular cost). -/
def Body.energy (B C : Body) : ℝ :=
  area * ∫ a, (B (dir a) - C (dir a)) ^ 2 ∂ω

/-- Excess contribution to squared energy, for one observation. -/
def excessEnergy (B C : Body) (f g : ℂ → ℝ) : ℝ :=
  ∫ z, ((B z - C z) + (f z - g z)) ^ 2 - (B z - C z) ^ 2 ∂slice

@[simp] lemma amount_zero : amount 0 = 0 := by simp [amount]

@[simp] lemma Body.energy_self (B : Body) : B.energy B = 0 := by simp [energy]

@[simp] lemma excessEnergy_self (B C : Body) (f : ℂ → ℝ) :
    excessEnergy B C f f = 0 := by simp [excessEnergy]

lemma Body.energy_square {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (Body.square r).energy (Body.square s) = area * (r - s) ^ 2 := by
  rw [energy]
  have he : (fun a => (Body.square r (dir a) - Body.square s (dir a)) ^ 2)
      =ᵐ[ω] (fun _ => (r - s)^2) := by
    filter_upwards [ae_arc] with a ha
    simp [Body.square_apply _ hr, Body.square_apply _ hs, D_dir ha]
  rw [integral_congr_ae he]
  simp

end OAI.NumberTheory.Langlands.Bose
