module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp
import OAI.NumberTheory.BirchSwinnertonDyer.BV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open P1

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HasDecay.variationBound {J : Type*} {f : J → ℝ → ℝ} {a : ℝ}
    (hf : HasDecay a f) (ha : 0 < a) (j : J) :
    VariationBound (f j) Set.univ ((2 / a) * decayNorm a 1 f) := by
  refine (VariationBound.of_integral_deriv
    (fun x => ((hf.smooth j).differentiable (by simp) x).hasDerivAt)
    (hf.deriv.integrable ha j)).mono ?_
  rw [mul_comm (2 / a)]
  exact (hf.deriv.integral_norm_le ha j).trans
    (mul_le_mul_of_nonneg_right (hf.norm_deriv 0) (by positivity))

namespace Profile

variable {p : Profile} {a : ℝ}

lemma HasDecay.hasVariation (hp : p.HasDecay a) (ha : 0 < a) :
    p.HasVariation ((2 / a) * p.decayNorm a 1) :=
  fun g => hp.decay.variationBound ha g

lemma HasDecay.bv (hp : p.HasDecay a) (ha : 0 < a) : p.BV :=
  (hp.hasVariation ha).bv

lemma Smooth.bv (hp : p.Smooth) : p.BV :=
  (hp.hasDecay le_rfl).bv (by norm_num)

end Profile

lemma Seam.bv (p : Seam) : p.BV := p.smooth.bv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
