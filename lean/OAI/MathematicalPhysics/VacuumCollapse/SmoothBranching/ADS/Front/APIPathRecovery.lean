module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs

/-!
# Wave path bounds and recovery

This is the interface for results about X at the nonstandard
scale, including the statements implementing our version of
path recovery with a rough phase budget (ADS Xray §6).

* `EnergyAPI`: energy and dual testing.
* `RakeTransfer`: X vs T on packet coefficients.
* `VeilPathAPI`: the scalar phase estimate on the packet paths.
* `RecoveryAPI`: form bound for the potential; and path recovery.

Here we can afford floors which are arbitrarily small powers of the
scale. The subpower factors also absorb logarithmic losses.
In the language of ADS Xflat §1 this allows us to compare
different choices of summation convention for modulation
frequencies in polynomial ranges. We have to work with
scale-invariant norms even on small patches, and budgets
that can use cancellation along rays.

See also Basic (definitions), Atomic (elementary bounds, interpolation),
TCook (T toolkit).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory
open Micro Ultra RM Action Years WGeo
open scoped Real

/-! ## Energy -/

/-- Atom cost for time multipliers. -/
def timeCost [Period] (R : ℝ) (a : ℝ → ℂ) : ℝ :=
  √(lpNorm a 2 timeVol *
    (pathMass R * lpNorm a 2 timeVol + lpNorm (deriv a) 2 timeVol))

section

variable [Request] [Design] [Scene]

class EnergyAPI [Kit] : Prop where
  /-- Slice energy is controlled by X, without loss. -/
  energy :
    Ev (∀ x, Fits (full 1) x → ∀ t, Ball 1 (atTime x t) (2 * X opPath x))
  dual :
    Ev (∀ x, Fits (full 1) x → Xdual opPath (opPath x) ≤ X opPath x)
  time :
    Ev (∀ (R : ℝ) (a : ℝ → ℂ), Function.Periodic a Period.len → ContDiff ℝ 1 a →
      ∀ x, Fits (full 1) x →
        let y := scalarOp (fun z => a z.1) x
        Fits (full 1) y ∧ Xr opPath R y ≤ 16 * timeCost R a * X opPath x)
  /-- Can test against just regular paths. -/
  dual_test {f : Hy Wave} (hf : OBall coarse (full 1) f 1)
    {A : Hy ℝ} (hA : 1 ≲[coarse] A)
    (h : ∀ x : Hy Wave, (∀ s : ℝ, OBall coarse (full s) x 1) → Ev (X opPath x ≤ 1) →
      ‖pair x f‖ ≲[faint] A) :
    Xdual opPath f ≲[faint] A

end

/-! ## Packet transfer -/

/-- Supported in a closed time interval. -/
def PathSupp (tc rad : ℝ) {E : Type} [Zero E] (a : ℝ → E) : Prop :=
  ∀ t, a t ≠ 0 → |t - tc| ≤ rad

/-- Exact identities at a fixed index. -/
structure Rake.Rules [Period] [KitPt] (r : Rake) : Prop where
  coeff_cont {x} (hx : Fits (full 1) x) : Continuous (r.coeff x)
  coeff_diff {x} (hx : Fits (full 2) x) : ContDiff ℝ 1 (r.coeff x)
  transport {x} (hx : Fits (full 2) x) (t) :
    r.iSign • deriv (r.coeff x) t =
      r.coeff (opPath x) t + WithLp.toLp 2 (r.residual t (atTime x t))
  rebuild_fits {tc a} (ha : Tpath a) (hs : PathSupp tc 1 a) :
    Fits (full 1) (r.rebuild tc a)
  rebuild_slice {tc a} (ha : Tpath a) (hs : PathSupp tc 1 a) (t : ℝ) :
    atTime (r.rebuild tc a) t =
      let s := tc + fold (t - tc)
      r.synth s (a s)
  rebuild_pair {tc a} (ha : Tpath a) (hs : PathSupp tc 1 a) {f} (hf : Fits 1 f) :
    pair (r.rebuild tc a) f = ∫ t, inner ℂ (a t) (r.coeff f t)

section

variable [Request] [Design] [Scene]

class RakeTransfer [Kit] [RakeData] : Prop where
  rules {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    Ev (rake p R tc).Rules
  analysis {p R tc : Hy ℝ} (h : RakeScale p R)
    {χ : Hy (ℝ → ℂ)} (hχ : Ev (Tpath χ)) (hs : Ev (PathSupp tc 1 χ))
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) :
    T R (χ • (rake p R tc).coeff x) ≲[faint] T R χ * X opPath x
  analysis_deriv {p R tc : Hy ℝ} (h : RakeScale p R)
    {χ : Hy (ℝ → ℂ)} (hχ : Ev (Tpath χ)) (hs : Ev (PathSupp tc 1 χ))
    {x : Hy Wave} (hx : Ev (Fits (full 2) x)) :
    lpNorm (deriv (χ • (rake p R tc).coeff x)) 2 volume ≲[faint]
      lpNorm (deriv χ) 2 volume * X opPath x + T R χ * Xgraph opPath 1 x
  synthesis {p R tc : Hy ℝ} (h : RakeScale p R)
    {a : [UIdx] → ℝ → (rake p R tc).Fiber} (ha : Ev (Tpath a)) (hs : Ev (PathSupp tc 1 a)) :
    Xr opPath R ((rake p R tc).rebuild tc a) ≲[faint] T R a

end

/-! ## Potential on the labels -/

/-- The potential along a trajectory. -/
def PartVeil.rate (v : PartVeil) (r : Rake) (t : ℝ) (j : r.Label) : ℂ :=
  v.val (r.side j) t (r.center t j) (r.mom t j)

/-- Smaller support than `Support.time`. -/
def PartVeil.TightTime [Period] (v : PartVeil) : Prop :=
  ∀ s t x ξ, v.sym s t x ξ ≠ 0 → arc t v.tc ≤ 0.001 * v.R

namespace Veil

/-- Total potential. -/
def val (v : Veil) (s : Sense) (t : ℝ) (x : S3) (ξ : V 3) : ℂ :=
  (v.map (fun u => u.val s t x ξ)).sum

def rate (v : Veil) (r : Rake) (t : ℝ) (j : r.Label) : ℂ :=
  v.val (r.side j) t (r.center t j) (r.mom t j)

theorem rate_eq (v : Veil) (r : Rake) (t : ℝ) (j : r.Label) :
    v.rate r t j = (v.map (fun u => u.rate r t j)).sum := rfl

/-- Scalar residual on labels. -/
def equation (v : Veil) (r : Rake) (a : ℝ → r.Fiber) (t : ℝ) : r.Fiber :=
  r.iSign • deriv a t + v.rate r t • a t

attribute [irreducible] equation

end Veil

variable [Request] [Design] [Scene]

/--
A path on a short interval satisfying a mixed T-dual and L²
bound for its residual. Here `E` is the T-dual error and
`G` is the (scaled) L² bound.
-/
structure PhaseInput (v : Hy Veil) (r : Hy Rake) (R tc E G : Hy ℝ)
    (a : [UIdx] → ℝ → r.Fiber) : Prop where
  path : Ev (Tpath a)
  supp : Ev (PathSupp tc (0.002 * R) a)
  graph : Tgraph R a ≲[coarse] 1
  nonneg : Ev (0 ≤ E ∧ 0 ≤ G)
  test (f : [UIdx] → ℝ → r.Fiber) (hf : Ev (Tpath f)) :
    ‖∫ t, inner ℂ (f t) (v.equation r a t)‖ ≲[faint]
      E * T R f + G / √R * lpNorm f 2 volume

/-- Approximation with purely L² residual; see `VeilPathAPI.phase_approx`. -/
structure PhaseApprox (v : Hy Veil) (r : Hy Rake) (R tc L E G u : Hy ℝ)
    (a z : [UIdx] → ℝ → r.Fiber) : Prop where
  path : Ev (Tpath z)
  supp : Ev (PathSupp tc (0.0021 * R) z)
  zero : Ev (∀ j, (∀ t, a t j = 0) → ∀ t, z t j = 0)
  norm : Ev (lpNorm z 2 volume ≤ lpNorm a 2 volume)
  residual : √R * lpNorm (v.equation r z) 2 volume ≲[faint] L * E / u + G
  error (k : ℝ) : T R (a - z) ≲[faint] L * (L * E + u * G + m ^ k)

class VeilPathAPI [Kit] [RakeData] [Press] [Yard] : Prop where
  /-- The scalar equation gives T control. In particular if energy and
  the T-dual error are tiny and the scaled L² term bounded, then T can be
  tiny (depending also on the ray budget L). -/
  phase_bound {p R tc : Hy ℝ} (h : RakeScale p R)
    {v : Hy Veil} (hv : Veil.Basic v) (hs : Veil.Scalar v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {E G : Hy ℝ} {a : [UIdx] → ℝ → (rake p R tc).Fiber}
    (ha : PhaseInput v (rake p R tc) R tc E G a) (k : ℝ) :
    let A : Hy ℝ := lpNorm a 2 volume / √R
    T R a ≲[faint] L * (L * E + √(A * G) + A + m ^ k)

  /-- We can approximate in T by paths with better L² control on
  the residual. The parameter u sets the scale u²R to smooth at
  after demodulation by the phase. -/
  phase_approx {p R tc : Hy ℝ} (h : RakeScale p R)
    {v : Hy Veil} (hv : Veil.Basic v) (hs : Veil.Scalar v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {E G : Hy ℝ} {a : [UIdx] → ℝ → (rake p R tc).Fiber}
    (ha : PhaseInput v (rake p R tc) R tc E G a)
    {u : Hy ℝ} (hu : Ev (u ∈ Set.Ioc 0 0.01)) :
    ∃ z, PhaseApprox v (rake p R tc) R tc L E G u a z

  /-- Packet form of a phase piece. -/
  part_pair {v : Hy PartVeil} (hv : PartVeil.Basic v) (ht : Ev v.TightTime)
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    let r : Hy Rake := rake v.p v.R v.tc
    ‖pair y (v.op x) -
        ∫ t in (v.tc - 0.002 * v.R)..(v.tc + 0.002 * v.R),
          inner ℂ (r.coeff y t) (v.rate r t • r.coeff x t)‖ ≲[faint]
      N ^ (-0.0005 : ℝ) * X opPath x * X opPath y

/-! ## Recovery -/

class RecoveryAPI [Kit] [Press] [Yard] : Prop where
  form_piece {v : Hy PartVeil} (hv : PartVeil.Basic v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : PartVeil.LightOn v (Ray.flow Yard.dome) L)
    {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xdual opPath (v.op x) ≲[faint] L * X opPath x
  form {v : Hy Veil} (hv : Veil.Basic v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xdual opPath (v.op x) ≲[faint] L * X opPath x

  /-- Recovery of the full path norm, even with phase. -/
  recovery {v : Hy Veil} (hv : Veil.Basic v) (hs : Veil.Scalar v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {x : Hy Wave} (hx : OBall coarse (full 1) x 1) (k : ℝ) :
    X opPath x ≲[faint]
      L ^ 4 * (wnorm 1 x + Xdual opPath (opPath x + v.op x) + m ^ k)
  free {x : Hy Wave} (hx : OBall coarse (full 1) x 1) (k : ℝ) :
    X opPath x ≲[faint] wnorm 1 x + Xdual opPath (opPath x) + m ^ k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
