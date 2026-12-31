module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid

/-! # Smooth joint evaluation of harmonic jets -/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

namespace SolidHarmonic

open AsymptoticField Function
open scoped ContDiff

/-- Both regular and singular evaluation give smooth representatives,
joint in the coefficients and coordinates (off zero for singular). -/
class HarmEvalTheory : Prop where
  smooth_eval (d : ℕ) : ContDiff ℝ ∞ (uncurry (VJet.eval (d := d)))
  smooth_outer {d : ℕ} {p : VJet d × R3} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry VJet.outer) p
  rep_eval [Scale] (d : ℕ) :
    SMRep (fun _ => uncurry (VJet.eval (d := d)))
      (fun p : Col (VJet d) × CEu 3 => CEu.ofVc (VJet.ceval p.1 p.2.toVc))
  rep_outer [Scale] (d : ℕ) :
    SMRepOn (fun _ => uncurry (VJet.outer (d := d)))
      (fun p : Col (VJet d) × CEu 3 => CEu.ofVc (VJet.couter p.1 p.2.toVc)) {p | p.2 ≠ 0}

end SolidHarmonic

end

end OAI.Analysis.Harmonic
