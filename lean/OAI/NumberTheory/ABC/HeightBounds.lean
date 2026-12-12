module

public import OAI.NumberTheory.Transcendence.Arith.Place.Budget
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-! # Local absolute values and the absolute logarithmic height -/

public section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K ι : Type*} [Field K] [NumberField K]

private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  -- as in Mathlib.NumberTheory.Height.Basic (max_eq_iSup, M. Stoll)
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]

lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]

lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * height x) := by
  have hf := Set.finite_range (fun _ : Unit => x)
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [height, affineHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact Place.abv_le_exp_logHeight v hf ()

end OAI.NumberTheory.ABC
