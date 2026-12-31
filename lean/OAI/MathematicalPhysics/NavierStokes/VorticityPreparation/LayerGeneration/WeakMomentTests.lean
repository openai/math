module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.Analysis.Fourier.RectangularTorus.Integral
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Weak moment tests

Used for the early exterior estimate and for transferring approximation
of impulses into the weak estimates on vorticity.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration

/-- Weak error via the impulse, spending two derivatives on tests. -/
def Quiet (L : ℝ) (m : R3 → R3) (B A : ℝ) : Prop :=
  ∀ J : R3 → R3, IsPer L J → JetBoundOn 2 1 1 J univ B → |samplePair L m J| ≤ A

variable {f g J : R3 → R3} {L A B C : ℝ}

namespace Quiet

lemma mono (h : Quiet L f B A) (ha : A ≤ C) : Quiet L f B C :=
  fun J p j => (h J p j).trans ha

lemma test (h : Quiet L f B A) (hc : C ≤ B) : Quiet L f C A :=
  fun J p j => h J p (j.weaken hc)

lemma small (hL : 0 < L) (hf : ∀ x, ‖f x‖ ≤ A) :
    Quiet L f B (A * B * L^3) :=
  fun _ _ j => samplePair.bound hL (fun x _ => hf x)
    (fun _ _ => (j _ trivial).norm_le)

lemma add (h : Quiet L f B A) (h' : Quiet L g B C)
    (hf : Continuous f) (hg : Continuous g) : Quiet L (f+g) B (A+C) := by
  intro J p j
  rw [samplePair.add L hf hg j.contDiff.continuous]
  exact (abs_add_le ..).trans (add_le_add (h J p j) (h' J p j))

lemma curl_small (hL : 0 < L) (h : Quiet L f B A) (hb : 1000 ≤ B)
    (hf : SpatiallyPeriodic 1 L f) : MomentSmall L (curl f) A := by
  intro J p j
  rw [← integral_perBox_dot_curl hL hf.smooth (j.contDiff.of_le (by norm_num)) hf.per p]
  exact h _ p.curl ((j.curl one_pos).weaken (le_trans (by norm_num [pdCost]) hb))

end Quiet

namespace MomentSmall

lemma mono (h : MomentSmall L f A) (hab : A ≤ B) : MomentSmall L f B :=
  fun φ hp hj => (h φ hp hj).trans hab

lemma of_curl (hL : 0 < L) (hf : SpatiallyPeriodic 1 L f) (h : ∀ x, ‖f x‖ ≤ A) :
    MomentSmall L (curl f) (1000 * L^3 * A) := by
  rw [show 1000 * L^3 * A = A * 1000 * L^3 by ring]
  exact (Quiet.small hL h).curl_small hL le_rfl hf

lemma add (h : MomentSmall L f A) (h' : MomentSmall L g B)
    (hf : Continuous f) (hg : Continuous g) :
    MomentSmall L (f+g) (A+B) := by
  intro φ p j
  change |samplePair ..| ≤ _
  rw [samplePair.add L hf hg j.contDiff.continuous]
  exact (abs_add_le ..).trans (add_le_add (h φ p j) (h' φ p j))

end MomentSmall
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
