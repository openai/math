module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTranslateAPI

/-!
# Requirements for frames on short intervals

For ADS Xflat, Xray and Yearly. This file specifies estimates that
make a moving, tight frame useful. These include profile localization,
translation bounds, and approximate intertwining of half-wave
propagation with the ordinary derivative.

The matrix at each time has columns in its adjoint; these are the
synthesis packets. Their reference frequencies are in the
**right-invariant** frame. This matches the convention of the ray
geometry. There is a label version of the half-wave sign-at-time
multiplier; components are signed both on input and on output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Ultra Action WGeo
open scoped Matrix Real

/-- We ask for nonempty labels even at bad indices and bad scales, to
simplify choosing labels with `∀` or `∃` across indices. -/
class RakePositive [RakeData] : Prop where
  pos [UIdx] (p R tc : ℝ) : 0 < (rake p R tc).n

namespace Rake

variable (r : Rake)

abbrev side (j : r.Label) : Sense := j.2.1

abbrev center (t : ℝ) (j : r.Label) : S3 := r.pos t (r.side j) j.1
abbrev mom (t : ℝ) (j : r.Label) : V 3 := r.freq t (r.side j) j.1
abbrev iSign (j : r.Label) : ℂ := Complex.I * (r.side j).val

/-- Derivative of the matrix entries. -/
def readDeriv (t : ℝ) {I : Type} (sg : I → Sense) : MatOp (S3.Freq × I) (Fin r.n × I) :=
  ⟨fun j k => deriv (fun s => (r.readFiber s sg).get j k) t⟩

theorem readDeriv_get (t : ℝ) {I : Type} (sg : I → Sense) (j k) :
    (r.readDeriv t sg).get j k = deriv (fun s => (r.readFiber s sg).get j k) t := rfl

abbrev matrixDeriv (t : ℝ) : MatOp (S3.Freq × WaveIx) r.Label :=
  r.readDeriv t Prod.fst

theorem matrixDeriv_get (t : ℝ) (j : r.Label) (k) :
    (r.matrixDeriv t).get j k = deriv (fun s => (r.matrix s).get j k) t := rfl

/-- Error in transporting coefficients according to
`is ∂ₜ (M x) = M (is ∂ₜ x - H x) + error x`. -/
def residual [KitPt] (t : ℝ) : MatOp (S3.Freq × WaveIx) r.Label :=
  MatOp.diag r.iSign ⊚ r.matrixDeriv t + r.matrix t ⊚ sliceH t

attribute [irreducible] readDeriv residual

/-- Left-frame reference frequency. -/
def leftFreq (t : ℝ) (s : Sense) (j : Fin r.n) : V 3 :=
  S3.rotate (r.pos t s j)⁻¹ *ᵥ r.freq t s j

end Rake

section

variable {I : Type}

/-- Test derivatives for a packet of width w. Iterate frame
derivatives with their central frequency subtracted. -/
def packetTest (w : ℝ) (ξ : V 3) : List (Fin 3) → SOp I I
  | [] => 1
  | i :: l => (w : ℂ) • ((sframeOp i - (Complex.I * ξ i) • 1) ⊚ packetTest w ξ l)

theorem packetTest_nil (w : ℝ) (ξ : V 3) : packetTest (I := I) w ξ [] = 1 := rfl

theorem packetTest_cons (w : ℝ) (ξ : V 3) (i l) :
    packetTest (I := I) w ξ (i :: l) =
      (w : ℂ) • ((sframeOp i - (Complex.I * ξ i) • 1) ⊚ packetTest w ξ l) := rfl

attribute [irreducible] packetTest

end

variable [Request] [Design] [Scene]

/--
Spatial profile estimates at a single time. These are stated for
arbitrary fixed finite fibers over the sphere, to make it convenient
to apply matrix-valued operators.

* pointwise envelopes of each packet with derivatives,
* a multiplier can be frozen at the moving position of the label;
* a translation acts on synthesis by the phase of the moving label,
  up to cost (size of displacement)/(packet width).

The last two estimates need Bessel bounds not just on the
packets themselves (automatic from tightness) but on the family
of error packets.
-/
structure RakeProfile (r : Hy Rake) (w t : Hy ℝ)
    {I : Type} [Fintype I] (sg : Hy (I → Sense)) : Prop where
  packet (l : List (Fin 3)) (k : ℕ) :
    ∃ C : Hy ℝ, faint.ok C ∧ Ev (0 < C) ∧
      Ev (∀ (j : Fin r.n) (i : I) (x : S3),
        (1 + dist x (r.pos t (sg i) j) / w) ^ k *
          ‖stoFn (packetTest w (r.freq t (sg i) j) l ((r.readFiber t sg)†.col (j, i))) x‖ ≤
            C / √(w ^ 3))
  scalar (f : Hy (S3 → ℂ)) {L : Hy ℝ} (hL : Ev (0 ≤ L))
      (h : Ev (∀ x y, ‖f x - f y‖ ≤ L * dist x y)) :
    OMB faint 1 1 (sscalarOp f ⊚ (r.readFiber t sg)† -
      (r.readFiber t sg)† ⊚ MatOp.diag (fun j => f (r.pos t (sg j.2) j.1))) (L * w)
  left (v : Hy (V 3)) :
    OMB faint 1 1 (leftShift (S3.exp v) ⊚ (r.readFiber t sg)† -
      (r.readFiber t sg)† ⊚ MatOp.diag
        (fun j => Complex.exp (Complex.I * (v ⬝ᵥ r.freq t (sg j.2) j.1)))) (‖v‖ / w)
  right (v : Hy (V 3)) :
    OMB faint 1 1 (rightShift (S3.exp v) ⊚ (r.readFiber t sg)† -
      (r.readFiber t sg)† ⊚ MatOp.diag
        (fun j => Complex.exp (Complex.I * (v ⬝ᵥ r.leftFreq t (sg j.2) j.1)))) (‖v‖ / w)

/-- Moving frames: estimates additional to `RakeBasic`. -/
class RakeDynamics [RakeData] [Yard] [Kit] : Prop where
  rays {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    Ev (
      let r := rake p R tc
      ∀ t₀ t s j, Ray.flow Yard.dome s t₀ t (r.pos t₀ s j, r.freq t₀ s j) =
        (r.pos t s j, r.freq t s j))
  residual {p R : Hy ℝ} (h : RakeScale p R) (tc t : Hy ℝ) :
    OMB faint 1 1 ((rake p R tc).residual t) 1
  profile {p R tc t : Hy ℝ} (h : RakeScale p R)
      (ht : Ev (|t - tc| ≤ 0.003 * R)) {I : Type} [Fintype I] (sg : Hy (I → Sense)) :
    RakeProfile (rake p R tc) (rakeWidth p R) t sg

/-- Temporal frequency at label. -/
def Rake.rayTau [Yard] [UIdx] (r : Rake) (t : ℝ) (s : Sense) (j : Fin r.n) : ℝ :=
  Ray.Ham Yard.dome s t (r.pos t s j, r.freq t s j)

/-- Temporal modulation of a packet at its ray frequency. -/
class RakePhase [RakeData] [Yard] : Prop where
  approx {p R tc t : Hy ℝ} (h : RakeScale p R)
      (ht : Ev (|t - tc| ≤ 0.003 * R)) {I : Type} [Fintype I] (sg : Hy (I → Sense)) :
    let r : Hy Rake := rake p R tc
    OMB faint 1 1 (Complex.I • (r.readDeriv t sg)† -
      (r.readFiber t sg)† ⊚ MatOp.diag (fun j => (r.rayTau t (sg j.2) j.1 : ℂ)))
      ((rakeWidth p R)⁻¹)

open MeasureTheory

section

omit [Request] [Design] [Scene]

/-- Spatial supremum on each slice. -/
def slicePeak [Period] (x : Wave) (t : ℝ) : ℝ :=
  ⨆ y, ‖stoFn (atTime x t) y‖

/-- Spatial spectral cutoff. -/
def Below (p : ℝ) (x : Wave) : Prop :=
  ∀ j, x j ≠ 0 → slam j.1.2 ≤ p

end

/--
Endpoint Strichartz estimate with sub-power loss.
For smoother paths, `RM.stoFn_atTime` identifies the slice values
with the cylinder-field values.
-/
class FrameEndpoint [Kit] : Prop where
  physical :
    Ev (∀ (p : ℝ) (x : Wave), Fits (full 1) x → Below p x →
      Continuous (fun z : ESU => stoFn (atTime x z.1) z.2) ∧ Continuous (slicePeak x) ∧
        ∀ t y, ‖stoFn (atTime x t) y‖ ≤ slicePeak x t)
  bound {p : Hy ℝ} (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1) {x : Hy Wave}
      (hx : Ev (Fits (full 1) x)) (hs : Ev (Below p x)) :
    lpNorm (slicePeak x) 2 timeVol ≲[faint] p * X opPath x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
