module

public import OAI.Analysis.Harmonic.SolidHarmonic.Gauge
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.BeaconRegistration

open Analysis.AsymptoticField FrameRegistration VJet Set
open scoped FastNormed FastCol FastVJet

section

variable [Scale] [params : Params]

/-- A very small static error. -/
abbrev fleck := (stepFee 1005)⁻¹

/-- Rescale the ideal low-degree pulse to Narrow units. -/
def nick (j : Col (VJet 2)) : FieldsAt :=
  ccut (params.K 1070) (cscale rm j)

/-- Ambiguity at the Main radius.
The arguments include the parameters and translation (and its derivative) of
a putative infinitesimal similarity; cf. (GJ1), (GJ2) and
`FrameRegistration.Registry.Law.y_spec`. -/
def image (θ : Θ) (T T' : AsymptoticVector3) (t : 𝓡) (p p' : FieldsAt) : FieldsAt :=
  cgen (θ.ell, θ.spin, FrameRegistration.rm⁻¹ • T) p + cconstant _ T' -
    θ.q t • p' - (2 * θ.lam) • p

variable [NominalLaunch.Insignia]

/-- The beacon pulse, on the narrow spatial normalization. -/
def song (t) := nick (NominalLaunch.Insignia.pulse t)

def song' := dirDerivWithin univ (1 : 𝓡) song

/-- Small in the sense of integrals against cheap bumps on the beacon. -/
def mismatch (k : Fields) (θ : Θ) (T T' : 𝓡 → AsymptoticVector3) (C : ℝ) : Prop :=
  ∀ (φ : 𝓡 → 𝓡), Regular φ →
    (∀ t, JetBound {v | ‖v‖ ≤ 1} φ t 1) →
    EqOn φ 0 (Ioo 0.11 0.12)ᶜ →
    ∀ (f : Fields), (∀ t ∈ Hyper.colRange (Icc 0.11 0.12), f t =
      φ t.col • (resize (k t) -
        image θ (T t.col) (T' t.col) t.col (song t.col) (song' t.col))) →
    ‖MCad.ii 0.11 0.12 f‖ ≤ C

variable [Beacon]

/-- Fill in the ambiguity's translation datum by marking `T` on the beacon. -/
def marked (θ : Θ) (T : 𝓡 → AsymptoticVector3) : Θ :=
  (θ.1, θ.2.1, intervalIntegral 0.11 0.12 fun t => Beacon.lobe t • T t)

/-- Rank condition on the beacon pulse and registration. -/
class Trill : Prop where
  loud {t} : t ∈ Icc 0.112 0.113 →
    Real.exp (-2) ≤
      ‖ceval (NominalLaunch.Insignia.pulse t)
        (asymptoticUnitVec 0 + asymptoticUnitVec 1) - ceval (NominalLaunch.Insignia.pulse t) 0‖
  dark (t) : jacobianWithin univ (ceval (NominalLaunch.Insignia.pulse t)) 0 = 0
  stable (k : Fields) (θ : Θ) {T T' : 𝓡 → AsymptoticVector3} {C : ℝ} :
    Regular T → Regular T' → mismatch k θ T T' C →
    ‖Beacon.beat k - marked θ T‖ ≤ stepFee 545 * C

end

/-! ## Score accuracy -/

open StableCascade NominalLaunch

/-- From seal time, compare final scored regular with our programmed
tones, at the Main radius. -/
class Tone [Scale] [Params] [Score] [Main] [BufferedCylinder.Signal] : Prop where
  tone : ∀ t ∈ Hyper.colRange (Icc 0.102 0.30),
    ‖resize (Score.H t) - nick (ideal t.col)‖ ≤ fleck

/-- The final nominal regular field registers a nonconstant signal
on this fixed part of the beacon. -/
class Flare [Scale] [Params] [Score] : Prop where
  loud (t : Hyper ℝ) : t.Moderate → t.col ∈ Set.Icc 0.112 0.113 →
    Real.exp (-2) ≤ ‖evalWide (Score.H t)
      (asymptoticUnitVec 0 + asymptoticUnitVec 1) - evalWide (Score.H t) 0‖

open scoped Matrix Matrix.Norms.Elementwise
variable [Scale] [p : Params] [FarApart] [HarmColShift]

lemma eval_nick (q) (x : AsymptoticVector3) :
    ceval (nick q) (rm⁻¹ • x) = ceval q x := by
  have m : 2 ≤ p.K 1070 := (Nat.cast_le (α := ℝ)).mp (by push_cast; tfast)
  rw [nick, ceval_ccut _ m, ceval_cscale, smul_inv_smul₀ (by tfast)]

/-- Narrow score error controls velocity gradients. -/
lemma narrow_error [HarmCol] (j : FieldsAt) (v : Col (VJet 2))
    {x} (hx : ‖x‖ ≤ ‖rm‖) :
    ‖jacobianWithin univ (evalWide j) x - jacobianWithin univ (ceval v) x‖ ≤
      ‖resize j - nick v‖ := by
  let k := resize j - nick v
  have h : evalWide j - ceval v = fun y => ceval k (rm⁻¹ • y) := by
    funext y
    dsimp only [Pi.sub_apply]
    rw [← eval_resize, ← eval_nick, ← ceval_sub]
  rw [← jacobianWithin_sub (View.eval_diff j x)
    (cjet_ceval v x).reg.diff, h, jacobianWithin_comp_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by tfast)).trans
    (norm_jacobianWithin_ceval_unit _ (by trop [hx]))

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
