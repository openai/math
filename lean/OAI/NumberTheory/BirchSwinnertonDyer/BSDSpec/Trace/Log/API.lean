module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mild
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Sharp

/-!
# Euler logarithm (sharp)
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open Sums

variable {ι : Type} {q : ι → ℕ} {Λ Λ' : ι → Multiset ℂ} {α Z β : ℝ}

lemma ratio_band (g : GoodQ q) (ha : 0 ≤ α) (h : Valid q Λ α) (h' : Valid q Λ' α)
    (hZ : 0 ≤ Z) (hb : 0 ≤ β) (hb' : β ≤ maxBeta Z) (hd : Band (coeffs q Λ Λ') α 0 0 Z β) :
    ∃ f, SharpLog q (factors q Λ / factors q Λ') α Z β f := by
  let := g.base; exact ⟨_, ratio_sharp g ha h h' hZ hb hb' hd⟩

lemma ratio_rate (g : GoodQ q) (h : Valid q Λ α) (h' : Valid q Λ' α)
    (hd : Rate (coeffs q Λ Λ') α 0 0 Z) :
    ∃ f, SharpLog q (factors q Λ / factors q Λ') α Z (maxBeta Z) f := by
  have hZ := hd.Z_nonneg
  exact ratio_band g hd.r_le h h' hZ (by unfold maxBeta; positivity) le_rfl hd.band

lemma single_rate (g : GoodQ q) (h : Valid q Λ α)
    (hd : Rate (aggregate q fun v ↦ (Λ v).sum) α 0 0 Z) :
    ∃ f, SharpLog q (factors q Λ) α Z (maxBeta Z) f := by
  simpa using ratio_rate (Z := Z) g h Valid.zero (by simpa using hd)

theorem goal : Goal := by
  intro _ _ _ _ _ hg hg' ha h h'
  have g := GoodQ.of_finset hg hg'
  exact ⟨ratio_mild g ha h h', fun _ _ ↦ ratio_band g ha h h'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log
