module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondConicBase
public import Mathlib.Analysis.Matrix.Normed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

-- internal

/-!
# Cone amplitude propagator

See `Conic.API` for the properties. Square matrices, with real and
complex versions. Scaled for the focus: they propagate amplitude
times **signed** flight duration.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic

set_option autoImplicit false

open ER Veil

abbrev Square (E : Type) := Matrix IdS IdS E

/-- Regular-through-focus propagator. Use the half-density transport
and divide out the regularized half-density: this should give a homogeneous
amplitude after also dividing out the duration. Only `s.a` figures in the
relevant operator, so we set the other frozen inputs to zero. -/
def R (a : Axis) (s : Frozen) (g : TenF) (x : Pt) (t : ℝ) : Square ℝ := /-impl-/
  Real.sqrt (jacReg a (tensor g) x (x 0) / jacReg a (tensor g) x t) •
    Wave.transport ((⟨s.a, 0, 0⟩ : Frozen).eWave g) true (x 0) t
      (Sky.phase (tensor g) (a.pos (x 0)) (X.tail x))

@[expose] section

variable (a : Axis) (s : Frozen) (g : TenF) (x : Pt) (t : ℝ)

def RC : Square ℂ := (R a s g x t).map Complex.ofReal

/-- Signed metric velocity (negative zeroth component under regularity). -/
def vel : Pt :=
  Raw.mv (invTen (g (a.fire (tensor g) x t))) (a.q (tensor g) x t)

/-- Action weight, through the vertex (the factor duration² has been
accounted for in the amplitude convention). -/
def density (ℓ : ScalF) : ℝ :=
  let p := a.fire (tensor g) x t
  jacReg a (tensor g) x t * Real.exp (2 * ℓ p) *
    Real.sqrt |Mat.det (tensor g p)| * |vel a g x t 0|

/-- Log scale agrees with the setting on the segment. -/
def ScaleOK (ℓ : ScalF) : Prop :=
  ∀ u ∈ Set.uIcc (x 0) t, let p := a.fire (tensor g) x u
    CAt 1 ℓ p ∧ Raw.z (s.a p) = grad4 ℓ p

/-- Regular geometric ray (decoder required off vertex at the point of
interest, not necessarily all the way to the vertex). -/
structure Regular (a : Axis) (G : Pt → Mat 4) (x : Pt) (t : ℝ) : Prop where
  label : Label x
  launch : a.GoodAt G (x 0)
  clear : a.Clear G x t
  decoder : t ≠ x 0 → ∃ dec, a.Decodes G dec x t

structure Good : Prop extends Regular a (tensor g) x t where
  medium : ∀ u ∈ Set.uIcc (x 0) t, CAt ⊤ s.a (a.fire (tensor g) x u)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic
