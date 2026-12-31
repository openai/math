module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.DirectionalJets

/-! # Composition lemmas for evaluation of Col velocity jets -/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

public section

namespace SolidHarmonic
open AsymptoticField VJet Metric
open scoped FastNormed FastCol FastVJet

variable [Scale] {d : ℕ}

section
variable [ColFunctions] {X : Type} {E : ℕ → Type} [Model X E]
  {S : Set X} {j : X → Col (VJet d)} {x : X → AsymptoticVector3}

theorem NearlyInternal.NearlyInternalOn.ceval
    (hj : NearlyInternalOn j S) (hx : NearlyInternalOn x S) :
    NearlyInternalOn (fun z => VJet.ceval (j z) (x z)) S :=
  (regular_ceval _).ni.after (hj.prod hx)

theorem NearlyInternal.NearlyInternalOn.couter (hj : NearlyInternalOn j S)
    (hx : NearlyInternalOn x S) (h : ∀ z ∈ S, x z ≠ 0) :
    NearlyInternalOn (fun z => VJet.couter (j z) (x z)) S :=
  (regularOn_couter _).ni.comp (hj.prod hx) (fun _ hz => h _ hz)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem NearlyInternal.RegOn.couter (hj : RegularOn j S) (hx : RegularOn x S) (h : ∀ z ∈ S, x z ≠ 0) :
    RegularOn (fun z => VJet.couter (j z) (x z)) S :=
  (regularOn_couter _).comp (hj.prod hx) (fun _ hz => h _ hz)

theorem NearlyInternal.RegOn.ceval (hj : RegularOn j S) (hx : RegularOn x S) :
    RegularOn (fun z => VJet.ceval (j z) (x z)) S :=
  (regular_ceval _).after (hj.prod hx)

variable {P : Set X} {z : X} {A R : ℝ}

/-- Evaluate in a radius ≥ 1. -/
theorem NearlyInternal.CJet.ceval_of_le (hj : JetBound P j z A) (hx : JetBound P x z R) (h : 1 ≤ R) :
    JetBound P (fun t => VJet.ceval (j t) (x t)) z (A * R ^ d) :=
  (VJet.cjet_ceval_joint hj.norm (max_le h hx.norm)).comp
    (f := fun t => (j t, x t)) (hj.map.prod hx.map)

/-- Evaluate in radius 1. -/
theorem NearlyInternal.CJet.ceval (hj : JetBound P j z A) (hx : JetBound P x z 1) :
    JetBound P (fun t => VJet.ceval (j t) (x t)) z A := by
  simpa only [one_pow, mul_one] using ceval_of_le hj hx le_rfl

end

namespace VJet

theorem regular_ceval_at_jetNorm [ColFunctions] (j : Col (VJet d)) : Regular (ceval j) :=
  NearlyInternal.RegOn.ceval (RegularOn.const j) .id

theorem cjet_ceval_ball [ColFunctions] {j : Col (VJet d)} {x} {A R}
    (hj : ‖j‖ ≤ A) (hx : ‖x‖ ≤ R) (hr : 1 ≤ R) :
    JetBound (closedBall 0 1) (ceval j) x (A * R ^ d) :=
  NearlyInternal.CJet.ceval_of_le ((JetBound.const j).mono hj)
    (.id hx (fun _ hy => (mem_closedBall_zero_iff.mp hy).trans hr)) hr

/-- Joint jet for outer evaluation, outside radius 1. -/
theorem cjet_couter_far [ColFunctions] {j : Col (VJet d)} {x : AsymptoticVector3} {A}
    (hj : ‖j‖ ≤ A) (hx : 1 ≤ ‖x‖) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ ‖x‖}) (Function.uncurry couter) (j, x) A := by
  have jet := cjet_couter_joint hj (norm_pos_iff.mp (zero_lt_one.trans_le hx))
  have inv := inv_le_one_of_one_le₀ hx
  rw [max_eq_left inv, one_pow, mul_one] at jet
  exact jet.mono (mul_le_of_le_one_right ((norm_nonneg _).trans hj)
    (pow_le_one₀ (by positivity) inv))

end VJet
end SolidHarmonic

end

end OAI.Analysis.Harmonic
