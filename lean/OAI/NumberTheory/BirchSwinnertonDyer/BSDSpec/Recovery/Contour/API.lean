module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Signal

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

theorem maps : MapFacts := by
  exact maps_impl

theorem facts {B : ℝ} {J : ℝ → ℂ} {H : Fan.FilterOp}
    (hB : 100 ≤ B) (e : Fan.Enhance (B/8) 2 J H) :
    KernelFacts B J H := by
  exact facts_impl e hB

/-- Reports critical data against zeros. See Reveal for instantiation. -/
class Reporter : Prop where
  report {T : Target} {N : ℕ} (hg : T.g = 1) (hN : Sonar.HasLevel T.A N) :
    Report N (fun v => T.m (Complex.I*v)) T.flux

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
