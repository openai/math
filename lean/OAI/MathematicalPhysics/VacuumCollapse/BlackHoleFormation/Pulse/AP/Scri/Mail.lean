module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.Notice

/-!
# Sending a pulse family through a bridge

Uniform compact support and joint smoothness, while preserving the
affine dependence on the first parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

def Bridge.mail (B : Bridge) (T : Tilt) (S : Beam) : Notice :=
  (B.dispatch T S, B.ship T S)

class MailAPI : Prop where
  good_late {B : Bridge} {T L : Tilt} {S : Beam} {a : ℝ} :
    B.Good → Sweep T L → T a = straight a → Live L S univ →
    (∀ p : Sky, p.2 ≠ 0 → p.1 ≤ a → S p = 0) →
    (B.mail T S).Good ∧ (B.mail T S).Late B a

  family {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {B : Bridge} {T L : Tilt} {S : X → Beam} {D : Set X} :
    B.Good → Sweep T L →
    (∀ z ∈ D, ∀ p : Sky, p.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry S) (z,p)) →
    (∀ᶠ z in 𝓝ˢ D, Weight 2 (S z)) →
    (∃ M : ℝ, ∀ z ∈ D, ∀ p : Sky, p.2 ≠ 0 → M ≤ |p.1| → S z p = 0) →
    PulseFamily D (fun z => (B.mail T (S z)).f)

  family_shear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {B : Bridge} {T L : Tilt} {S : X → Beam} {D : Set X} :
    B.Good → Sweep T L →
    (∀ z ∈ D, ∀ p : Sky, p.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry S) (z,p)) →
    (∀ᶠ z in 𝓝ˢ D, Weight 2 (S z)) →
    (∃ M : ℝ, ∀ z ∈ D, ∀ p : Sky, p.2 ≠ 0 → M ≤ |p.1| → S z p = 0) →
    PulseFamily D (fun z => (B.mail T (S z)).σ)

  linearity {B : Bridge} {T L : Tilt} :
    B.Good → Sweep T L →
    ∃ F : Beam →ₗ[ℝ] News, ∀ S, Live L S univ → ∀ S' : Beam,
      (∀ p : Sky, p.2 ≠ 0 → S' p = S p) → F S' = (B.mail T S).f

  affine {Y : Type} {B : Bridge} {T L : Tilt} {S : ℝ × Y → Beam} {D : Set (ℝ × Y)} :
    B.Good → Sweep T L → (∀ z ∈ D, Live L (S z) univ) →
    (∀ y, ∀ p : Sky, p.2 ≠ 0 → ∃ c d : ℂ, ∀ b, (b,y) ∈ D → S (b,y) p = c + b • d) →
    StrengthAffine D (fun z => (B.mail T (S z)).f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
