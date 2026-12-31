module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Statement
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
import OAI.NumberTheory.Langlands.BlochKato.Joint.Visibility
import OAI.NumberTheory.Langlands.BlochKato.Joint.Units

/-!
# S6 rescaled quantitative estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic}

/-- sw:S6 remark on starting with a rescaled width; constants in
the corresponding units. Combine with `Supplement.ray`: finiteness
of the sum energy for l yields finite section lengths and residual
limit (on ray); if this limit is finite real, it equals χ and gives
ordinary converse hypotheses too, so axes really have finite energy. -/
theorem Page.rebase [F.Sound] (P : Page x y)
    {l : ℝ≥0} (p : 0 < l) (m : P.square l < ∞)
    (fin : ∀ w, P.hilb w < ∞) {c : ℝ}
    (h : Tendsto (fun t => P.resid (wp false t (l*t))) atTop (𝓝 (↑c))) :
    let rhs := (P.square l).toReal + max (-(l*c)) 0
    (l:ℝ)^2 * (P.energy false).toReal + (P.energy true).toReal ≤ 64 * rhs ∧
    ∀ (K a b : ℝ), 0 ≤ K → 0 ≤ a → 0 ≤ b → l*a ≤ K*b → b ≤ K*(l*a) →
      (l:ℝ) * |(P.resid (wp false a b)).toReal| ≤ (1+32*K)*rhs := by
  obtain ⟨W,e⟩ := P.dispatch.stages
  have r := NNReal.coe_pos.mpr p
  have mild : (W.D l r).call.Finite := by rw [Call.Finite,e.square p]; exact m.ne
  have eq (a b) : P.resid (wp false a b) = ↑(W.R false a b) := e.residue_of _ (fin _)
  have v : Tendsto (fun t => W.R false t (l*t)) atTop (𝓝 c) :=
    EReal.tendsto_coe.mp (h.congr fun _ => eq ..)
  have t : Tendsto (fun t => W.R false (t/l) t) atTop (𝓝 c) :=
    (v.comp (tendsto_id.atTop_div_const r)).congr fun t => by
      simp only [Function.comp_apply,id_eq,mul_div_cancel₀ _ r.ne']
  dsimp only
  rw [← e.energy,← e.energy,← e.square p]
  refine ⟨(W.ray_cost r mild t).2, fun K a b k pa pb r1 r2 => ?_⟩
  rw [eq,EReal.toReal_coe]
  exact W.ray_uniform r mild t k pa pb r1 r2

end OAI.NumberTheory.Langlands.BlochKato.Joint
