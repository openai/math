module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation

/-!
# Stroke calculus: definitions

Paper III §RD.l. Fix labels and angles. The parent deformation path
is `F`, its rate (possibly relative) is `ν`. Use endpoint `a` for the
retarded primitive, `e` when either retarded or advanced.

* Stroke with tangent `n` (angle derivative of the elementary
  label-slip rate) inserts an outer product into the deformation.
* The tangent solve is (RD4), returning a rate. Notation indexes
  it by stroke even when it only uses `F` and `k`.
* `instant` is that solve when beta vanishes on tangent pairs.
  `flash` makes an instantaneous-response stroke directly from a
  launch covector. `pass` and `carry` are (RD6)'s stress and tangent
  actions. Use `via` in the general case.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField PlaneKinematics Matrix
open scoped FastCol Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale]

structure Stroke where
  F : 𝓡 → AsymptoticMatrix3
  k : AsymptoticVector3
  n : 𝓡 → AsymptoticVector3

namespace Stroke

open Set
variable (s : Stroke)

structure Good (D : Set 𝓡) : Prop where
  unique : UniqueDiffOn 𝓡 D
  ord : D.OrdConnected
  reg : RegularOn s.F D
  det : ∀ t ∈ D, (s.F t).det = 1
  nreg : RegularOn s.n D
  tan : ∀ t ∈ D, s.k ⬝ᵥ s.n t = 0

def K (t : 𝓡) := (s.F t)⁻¹ᵀ *ᵥ s.k

def G (t : 𝓡) := (s.F t)ᵀ * s.F t

def B (ν : 𝓡 → AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 := DifferentialLayer.beta (s.F t, ν t)

def projector (u : AsymptoticVector3) : AsymptoticMatrix3 := 1 - (u ⬝ᵥ u)⁻¹ • vecMulVec u u

def L (t : 𝓡) := (s.F t)⁻¹ * projector (s.K t) * (s.F t)⁻¹ᵀ

def l (a t : 𝓡) := intervalIntegral a t s.n

def H (a t : 𝓡) : AsymptoticMatrix3 := 1 + vecMulVec (s.l a t) s.k

def child (a t : 𝓡) := s.F t * s.H a t

def N (t : 𝓡) := s.F t *ᵥ s.n t

def rate (a : 𝓡) (ν : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  ν t * s.H a t + vecMulVec (s.N t) s.k

/-- Tangent equation for a regular rate. -/
structure Tangent (D : Set 𝓡) (a : 𝓡) (ν : 𝓡 → AsymptoticMatrix3)
    (r v : 𝓡 → AsymptoticVector3) : Prop where
  reg : RegularOn v D
  tan : ∀ t ∈ D, s.k ⬝ᵥ v t = 0
  test : ∀ t ∈ D, ∀ u : AsymptoticVector3, s.k ⬝ᵥ u = 0 →
    u ⬝ᵥ (s.G t *ᵥ v t + s.B ν t *ᵥ intervalIntegral a t v) = u ⬝ᵥ r t

abbrev Op := (𝓡 → AsymptoticVector3) → (𝓡 → AsymptoticVector3)

structure Solver (D : Set 𝓡) (a : 𝓡) (ν : 𝓡 → AsymptoticMatrix3) (T : Op) : Prop where
  solves : ∀ {r}, RegularOn r D → s.Tangent D a ν r (T r)
  uniq : ∀ {r v w}, s.Tangent D a ν r v → s.Tangent D a ν r w → EqOn v w D

def instant : Op := fun r t => s.L t *ᵥ r t

/-- Stroke with algebraic rate from the angle-derivative of launch. -/
def flash (F : 𝓡 → AsymptoticMatrix3) (k g : AsymptoticVector3) : Stroke :=
  ⟨F, k, instant ⟨F,k,0⟩ fun _ => g⟩

def Flash (D : Set 𝓡) (g : AsymptoticVector3) : Prop :=
  ∀ t ∈ D, s.n t = s.L t *ᵥ g

def Flat (D : Set 𝓡) (ν : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∀ t ∈ D, ∀ u v : AsymptoticVector3, s.k ⬝ᵥ u = 0 → s.k ⬝ᵥ v = 0 →
    u ⬝ᵥ (s.B ν t *ᵥ v) = 0

def column (S : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  (s.F t)ᵀ *ᵥ (S t *ᵥ s.K t)

def feed (e : 𝓡) (S : 𝓡 → AsymptoticMatrix3) (t : 𝓡) := intervalIntegral e t (s.column S)

def via (T : Op) (e : 𝓡) (S : 𝓡 → AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 :=
  S t + DifferentialLayer.odot (s.N t) (s.F t *ᵥ T (s.feed e S) t)

def pass (e : 𝓡) := s.via s.instant e

def dn (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  -(s.L t *ᵥ ((s.F t)ᵀ *ᵥ ((M t + (M t)ᵀ) *ᵥ s.N t)))

def dl (e : 𝓡) (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) := intervalIntegral e t (s.dn M)

def carry (e : 𝓡) (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  M t + vecMulVec (s.F t *ᵥ s.dl e M t) (s.K t)

/-- Time pairing of relative deformation test and stress. -/
def pair (a b : 𝓡) (M S : 𝓡 → AsymptoticMatrix3) := intervalIntegral a b fun t => ((M t)ᵀ * S t).trace

/-- Adapted frame. -/
structure Axis (R : GramTriple) (k g : AsymptoticVector3) : Prop where
  valid : R.Valid
  nonzero : k ≠ 0
  kx : k ⬝ᵥ R.x = 0
  kd : k ⬝ᵥ R.d = 0
  gd : g ⬝ᵥ R.d = 0

def amp (R : GramTriple) (k g : AsymptoticVector3) := (g ⬝ᵥ R.x) * (k ⬝ᵥ R.y)

end Stroke
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
