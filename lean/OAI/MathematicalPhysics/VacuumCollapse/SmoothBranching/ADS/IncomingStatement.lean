module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereArea

/-!
# Positive incoming flux and large incoming signal

Companion to `ADS.Results`: ADa2, in particular the incoming-stress
conclusion in the **visible collapse** setting; see also the remarks after
“Bulk and both radiation fields”. This applies to

* every quiet past box of the AF radiation comparison (individually);
* every occurrence of the corresponding tangent experiment (in
  particular those given in the open-set assertions).

Indeed the incoming news has strictly positive (here: unit) energy, so
has nonzero time derivative somewhere, while zero early. At a corresponding
fixed calibrated time and angle, there is then a lower bound of order 1/m
for wall stress, **before T**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ADS.Tangent
open scoped Matrix.Norms.Elementwise

/-- Squared norm of the news (round angular tensor norm via the extrinsic
slots of `Box.news`), with the factor for energy. -/
def incomingDensity (b : Box) (q : ℝ × sph 2) : ℝ :=
  (∑ i, ∑ j, b.news (tx q.1 q.2.1) i j ^ 2) / 8

class IncomingTheory : Prop where
  /-- With the round probability measure, the energy is one (Zc6.4). -/
  flux {b : Box} {d : Data} (hb : b.Past d) :
    Integrable (incomingDensity b) (volume.prod (sph.prob 2)) ∧
    ∫ q, incomingDensity b q ∂(volume.prod (sph.prob 2)) = 1
  /-- At a point q the radiation (hence the news time derivative) is nonzero. -/
  radiates {b : Box} {d : Data} (hb : b.Past d) :
    ∃ q, radiation b.news q ≠ 0
  /-- Stress in cylinder frames at that point's stamps. Stated for sequences,
  matching the limit assertions. c is independent of the chosen sequence. -/
  stress {s : AFSeed} {b : Box} (hb : s.Quiet b)
      (q : cyl) (hq : radiation b.news q ≠ 0) :
    ∃ c > (0 : ℝ), ∀ (R : ℕ → Scale) (k : ℕ → ℕ) (O : ℕ → Offset)
      (X : ℕ → Universe) (o : ℕ → Offset),
      Tendsto k atTop atTop →
      (∀ᶠ n in atTop, (R n).Good (k n)) →
      s.experiment.Occurs R O X o →
      ∀ᶠ n in atTop,
        let y := stamp (R n).m .past (o n .past) q
        y ∈ (X n).dom ∧ y.1 ∈ Ioo 0 (R n).T ∧
          c / (R n).m ≤ ‖(X n).stress y‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
