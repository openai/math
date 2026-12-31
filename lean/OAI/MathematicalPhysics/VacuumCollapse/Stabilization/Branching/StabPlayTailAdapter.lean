module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailStationTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailSolver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFocusPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Tail optics: the incoming solver at a station

The variable is a ray label and the time; coordinates in spacetime are
`χ`. The base operator and its tangent form a `TailRun` on any tray of
lanes, ending with a margin strictly before focus. The solver then produces
incoming waves by ordinary retarded integration. See [V] H5.

Besides verifying this setup we have Lorenz and TT propagation for the
leading message pair. We state this in Eulerian variables.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching
open Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ}

namespace Stab.Laser.Ray.Fleet
open SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray.Fleet

/-- Label tray with margins in aperture and time.
Typically `w < 16`, `δ > 0`. -/
def tray (f : Fleet n) (i : Fin n) (w δ : ℝ) : Set (V 4) :=
  {y | f.size (Label.unpack y) < w ∧ y 0 + δ < f.clock i (y 1)}

end Stab.Laser.Ray.Fleet

namespace Wedge
open SmoothBranching.Wedge

local notation "Z" => V 4

structure TailDeck (θ : Turf) (n : ℕ) where
  τ : Take θ
  f : Fleet n
  i : Fin n
  shape : ℝ → ℝ
  P : Z → Reduced.Param
  ν : ℝ
  song : Song θ
  dP : Z → Reduced.Param

variable {θ : Turf}

namespace TailDeck

variable (a : TailDeck θ n)

abbrev tray := a.f.tray a.i

def u (σ : ℝ) : Z → Ten ℝ := a.τ.u.uncurry + σ • a.song.u.uncurry
def param (σ : ℝ) := a.P + σ • a.dP

def euler (σ : ℝ) (x : Z) : LC SymIx ℝ :=
  Reduced.form.lin (a.param σ x, j2 (a.u σ) x)

def χ (σ : ℝ) : Z → Z :=
  Frame.chart (a.τ.varFrame a.song σ) ∘ Frame.unchart a.τ.frame ∘ a.f.map a.i

def ζ (σ : ℝ) : Z → Z :=
  a.f.inv ∘ Frame.chart a.τ.frame ∘ Frame.unchart (a.τ.varFrame a.song σ)

abbrev d (y : Z) : ℝ := a.τ.rates.d 0 (y 0)

def run : TailRun SymIx where
  l σ y := a.d y • (a.euler σ (a.χ σ y)).push (j2 (a.ζ σ) (a.χ σ y))
  φ y := a.shape (y 1)
  R σ t := ((a.τ.tip.alc + σ • a.τ.tip.dalc (songTip a.song)) (tx t 0)).redR a.τ.rates
  J σ t := (a.τ.tip.J t + σ • a.τ.tip.dJ (songTip a.song) t) * a.τ.rates.msg t
  μ := a.τ.rates.m * a.τ.rates.κ
  ε := 0.4 * θ.α * a.τ.rates.κ
  ν := a.ν * a.τ.rates.κ

/-- Eulerian phase, momentum and leading pair. -/
def phase (σ : ℝ) := a.run.phase σ ∘ a.ζ σ

def k (σ : ℝ) := grad (a.phase σ)
def L (σ : ℝ) := a.run.L σ ∘ a.ζ σ

def gram (σ : ℝ) (x : Z) :=
  (a.L σ x)ᵀ * Reduced.tt (a.u σ x) * a.L σ x

/-- Parameters can be chosen freely provided they match tip settings on
the past tails. -/
structure Parameters : Prop where
  smooth {l x} (hx : a.f.On a.i .back l x) :
    ContDiffAt ℝ ∞ a.P x ∧ ContDiffAt ℝ ∞ a.dP x
  past : ∀ᶠ t in atBot, ∀ l x, a.f.On a.i .back l x → x 0 = t →
    a.P =ᶠ[𝓝 x] a.τ.tip.env ∧ a.dP =ᶠ[𝓝 x] 0

def Choice : Prop :=
  (a.P = a.τ.tip.env ∧ a.dP = 0) ∨
  (a.P = (a.τ.scene.env a.τ.u).uncurry ∧
    a.dP = (a.τ.scene.denv a.τ.u a.song.u).uncurry) ∨
  a.Parameters

structure Setup [Cusp.Engine] [Gear.Climate] [Tracks]
    (s : Show θ) (M : Mold) (w : ℝ) : Prop where
  vocal : Vocal s s.toTake M
  take : a.τ = s.toTake
  metric : a.f.g = s.site.i
  core : ∃ D, a.f.BaseCore D ∧ D ⊆ M.D s.view 2 2
  tail : ∃ C, a.f.Tail a.τ C
  width : w < 16
  shape (l : Label) : a.f.size l ≤ w →
    ContDiffAt ℝ ∞ a.shape l.1 ∧ deriv a.shape l.1 ≠ 0
  exponent : -(0.4 * θ.α) < a.ν
  rates : a.song.rates = 0
  input : (a.song = 0 ∧ a.ν = 0) ∨ WInput .base a.τ M.lo a.song a.run.v
  param : a.Choice

structure Chart (y x : Z) : Prop where
  on_ : a.f.On a.i .back (Label.unpack y) x
  image : a.χ 0 y = x
  preimage : a.ζ 0 x = y
  left_inv : ∀ᶠ z in 𝓝 (0, y), a.ζ z.1 (a.χ z.1 z.2) = z.2
  right_inv : ∀ᶠ z in 𝓝 (0, x), a.χ z.1 (a.ζ z.1 z.2) = z.2
  χ_cd : ContDiffAt ℝ ∞ (Function.uncurry a.χ) (0, y)
  ζ_cd : ContDiffAt ℝ ∞ (Function.uncurry a.ζ) (0, x)
  u_cd : ContDiffAt ℝ ∞ (Function.uncurry a.u) (0, x)
  param_cd : ContDiffAt ℝ ∞ (Function.uncurry a.param) (0, x)
  euler_cd : ContDiffAt ℝ ∞ (Function.uncurry a.euler) (0, x)

structure Point (y x : Z) : Prop extends a.Chart y x where
  phase_cd : ContDiffAt ℝ ∞ (Function.uncurry a.phase) (0, x)
  k_cd : ContDiffAt ℝ ∞ (Function.uncurry a.k) (0, x)
  L_cd : ContDiffAt ℝ ∞ (Function.uncurry a.L) (0, x)
  good : Reduced.Good (a.u 0 x)
  nonzero : a.k 0 x ≠ 0
  tc : (a.euler 0 x).tc (a.k 0 x) ≠ 0
  eik : Teq (fun σ => symb (a.euler σ x).a (a.k σ x)) 0
  transport : Teq (fun σ => fderiv ℝ (a.L σ) x ((a.euler σ x).vel (a.k σ x)))
    (fun σ => (a.euler σ x).phaseRate (jCov (a.phase σ) x) * a.L σ x)
  lor : Teq (fun σ => Reduced.proj2 (a.u σ x) (a.k σ x) * a.L σ x) 0
  lor_sC : Teq (fun σ => Reduced.sC (a.u σ x) (a.k σ x) * a.L σ x) 0
  tt : Teq (fun σ => a.gram σ x) (fun σ => a.gram σ x 0 0 • 1)
  tt_pos : 0 < a.gram 0 x 0 0

structure Works (w δ : ℝ) : Prop where
  parameters : a.Parameters
  χ_zero : a.χ 0 = a.f.map a.i
  ζ_zero : a.ζ 0 = a.f.inv
  phase_zero : a.phase 0 = a.shape ∘ a.f.phase
  good : a.run.Good (a.tray w δ)
  point {y x} (hy : y ∈ a.tray w δ) (he : x = a.f.map a.i y) :
    a.Point y x

end TailDeck

class TailAdapterAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  works {θ : Turf} {n : ℕ} {a : TailDeck θ n} {s M w}
      (h : a.Setup s M w) {δ : ℝ} (hδ : 0 < δ) :
    a.Works w δ

namespace TailDeck

namespace Setup

export TailAdapterAPI (works)
end Setup

variable (a : TailDeck θ n)

lemma u_zero : a.u 0 = a.τ.u.uncurry := by simp [u]
lemma param_zero : a.param 0 = a.P := by simp [param]

lemma χ_time (σ y) : a.χ σ y 0 = y 0 := Fleet.place_time ..
lemma ζ_time (σ x) : a.ζ σ x 0 = x 0 := rfl

lemma d_pos (y) : 0 < a.d y := a.τ.rates.d_pos ..

lemma l_eq (σ y) : a.run.l σ y =
    a.d y • (a.euler σ (a.χ σ y)).push (j2 (a.ζ σ) (a.χ σ y)) := rfl

lemma euler_zero (x) :
    a.euler 0 x = Reduced.form.lin (a.P x, j2 a.τ.u.uncurry x) := by
  rw [euler, u_zero, param_zero]

lemma R_zero : a.run.R 0 = a.τ.tip.redR := by
  simp [run]
  rfl

lemma J_zero : a.run.J 0 = fun t => a.τ.tip.J t * a.τ.rates.msg t := by simp [run]

def vary (ν : ℝ) (song : Song θ) (dP : Z → Reduced.Param) : TailDeck θ n :=
  { a with ν, song, dP }

lemma vary_χ_zero (ν song dP) : (a.vary ν song dP).χ 0 = a.χ 0 := by
  simp [vary, χ, Take.varFrame]

lemma vary_ζ_zero (ν song dP) : (a.vary ν song dP).ζ 0 = a.ζ 0 := by
  simp [vary, ζ, Take.varFrame]

lemma vary_same (ν song dP) : (a.vary ν song dP).run.Same a.run where
  l := by
    funext y
    rw [l_eq, l_eq, euler_zero, euler_zero, vary_χ_zero, vary_ζ_zero]
    rfl
  φ := rfl
  R := by rw [R_zero, R_zero]; rfl
  J := by rw [J_zero, J_zero]; rfl

end TailDeck
end Wedge

/-! ## Chart change for WKB transport -/

namespace WJ

variable {I K : Type*} [NormedRing K] [NormedAlgebra ℝ K] [Fintype I] [DecidableEq I]
local notation "X" => V 4

namespace LC
open SmoothBranching.WJ.LC
open Matrix

omit [Fintype I] in
lemma vec_push (l : LC I K) (f : Jet2 X) (p : X) :
    (l.push f).vec p = f.1.jac *ᵥ l.vec (f.1.jacᵀ *ᵥ p) := by
  simp only [LC.vec, a_push, transpose_mul, transpose_transpose, mulVec_neg,
    mulVec_mulVec, mul_add, add_mul, Matrix.mul_assoc]

lemma phasePot_push (l : LC I K) (f : Jet2 X) (ξ : Cov) :
    (l.push f).phasePot ξ = l.phasePot (ξ.pull f) := by
  suffices e : ∀ v, (l.push f).phasePot ξ *ᵥ v = l.phasePot (ξ.pull f) *ᵥ v by
    ext i j
    simpa using congrFun (e (Pi.single j 1)) i
  intro v
  have h := transport_push l f ξ (v, 0)
  rw [transport_eq_vec, transport_eq_vec] at h
  simpa [Jet1.comp] using h

end LC

/-- Pointwise chart change for an operator and WKB transport, with the
time coordinate preserved (to first order) and a nonzero multiplier. -/
structure Rechart (ζ : X → X) (x y : X) (d : ℝ) (l l' : LC I K) : Prop where
  eq : ζ x = y
  cd : ContDiffAt ℝ 2 ζ x
  time (v : X) : fderiv ℝ ζ x v 0 = v 0
  ne : d ≠ 0
  push : l' = d • l.push (j2 ζ x)

namespace Rechart

variable {ζ : X → X} {x y : X} {d : ℝ} {l l' : LC I K}
    (h : Rechart ζ x y d l l')
include h

lemma diff : DifferentiableAt ℝ ζ x := h.cd.differentiableAt (by decide)

lemma resid {u : X → I → K} (hu : ContDiffAt ℝ 2 u y) :
    l'.resid (j2 u y) = d • l.resid (j2 (u ∘ ζ) x) := by
  rw [h.push, LC.smul_resid, LC.resid_push, j2_comp (by rwa [h.eq]) h.cd, h.eq]

variable {φ : X → ℝ} (hp : ContDiffAt ℝ 2 φ y)
include hp

lemma cov : jCov (φ ∘ ζ) x = (jCov φ y).pull (j2 ζ x) := by
  rw [jCov_comp (by rwa [h.eq]) h.cd, h.eq]

lemma grad_eq :
    grad (φ ∘ ζ) x = (j2 ζ x).1.jacᵀ *ᵥ grad φ y := by
  change (jCov _ _).1 = _
  rw [h.cov hp]
  rfl

lemma transport {u : X → I → K} (hu : DifferentiableAt ℝ u y) :
    l'.transport (jCov φ y) (j1 u y) =
      d • l.transport (jCov (φ ∘ ζ) x) (j1 (u ∘ ζ) x) := by
  rw [h.push, j1_comp (by rwa [h.eq]) h.diff, h.eq, h.cov hp, LC.transport,
    LC.smul_resid, ← LC.transport, LC.transport_push]
  rfl

lemma symbol :
    symb l'.a (grad φ y) = d * symb l.a (grad (φ ∘ ζ) x) := by
  rw [h.push, h.grad_eq hp]
  change symb (d • (l.push (j2 ζ x)).a) _ = _
  rw [symb_smul, LC.a_push, symb_push]

lemma vec :
    l'.vec (grad φ y) = d • fderiv ℝ ζ x (l.vec (grad (φ ∘ ζ) x)) := by
  rw [h.push, LC.smul_vec, LC.vec_push, h.grad_eq hp, ← jacmat_mulVec]
  rfl

lemma tc :
    l'.tc (grad φ y) = d * l.tc (grad (φ ∘ ζ) x) := by
  rw [LC.tc, h.vec hp, Pi.smul_apply, h.time]
  rfl

lemma vel :
    l'.vel (grad φ y) = fderiv ℝ ζ x (l.vel (grad (φ ∘ ζ) x)) := by
  rw [LC.vel, h.tc hp, h.vec hp, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ h.ne,
    mul_one, ← map_smul]
  rfl

lemma rate :
    l'.phaseRate (jCov φ y) = l.phaseRate (jCov (φ ∘ ζ) x) := by
  have e : l'.phasePot (jCov φ y) = d • l.phasePot (jCov (φ ∘ ζ) x) := by
    rw [h.push, LC.smul_phasePot, LC.phasePot_push, h.cov hp]
  rw [LC.phaseRate, e, show (jCov φ y).1 = grad φ y from rfl,
    h.tc hp, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ h.ne, mul_one]
  rfl

end Rechart
end WJ

namespace Wedge.TailDeck
open SmoothBranching.Wedge

variable {θ : Turf} {a : TailDeck θ n} {y x : V 4}

lemma rechart {σ : ℝ}
    (e : a.χ σ y = x) (e' : a.ζ σ x = y) (cd : ContDiffAt ℝ 2 (a.ζ σ) x) :
    Rechart (a.ζ σ) x y (a.d y) (a.euler σ x) (a.run.l σ y) where
  eq := e'
  cd := cd
  ne := (a.d_pos y).ne'
  push := by rw [a.l_eq, e]
  time v := by
    let c : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have dc := c.hasFDerivAt.comp x (cd.differentiableAt (by decide)).hasFDerivAt
    have eq := dc.unique (c.hasFDerivAt (x := x))
    exact DFunLike.congr_fun eq v

lemma Chart.rechart (h : a.Chart y x) :
    Rechart (a.ζ 0) x y (a.d y) (a.euler 0 x) (a.run.l 0 y) := by
  apply TailDeck.rechart h.image h.preimage
  have cd : ContDiffAt ℝ 2 (Function.uncurry a.ζ) (0, x) := h.ζ_cd.of_le (by decide)
  exact cd.comp (f := fun x => ((0:ℝ), x)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma Chart.rechart_right (h : a.Chart y x) :
    ∀ᶠ z in 𝓝 (0, x), Rechart (a.ζ z.1) z.2 (a.ζ z.1 z.2)
      (a.d (a.ζ z.1 z.2)) (a.euler z.1 z.2) (a.run.l z.1 (a.ζ z.1 z.2)) := by
  have cd : ContDiffAt ℝ 2 (Function.uncurry a.ζ) (0, x) := h.ζ_cd.of_le (by decide)
  filter_upwards [h.right_inv, cd.eventually (by decide)] with z he cd
  exact TailDeck.rechart he rfl
    (cd.comp (f := fun x => (z.1, x)) z.2 (contDiffAt_const.prodMk contDiffAt_id))

lemma Chart.rechart_left (h : a.Chart y x) :
    ∀ᶠ z in 𝓝 (0, y), Rechart (a.ζ z.1) (a.χ z.1 z.2) z.2
      (a.d z.2) (a.euler z.1 (a.χ z.1 z.2)) (a.run.l z.1 z.2) := by
  have t : Tendsto (fun z => (z.1, a.χ z.1 z.2)) (𝓝 (0, y)) (𝓝 (0, x)) := by
    rw [← h.image]
    exact continuousAt_fst.prodMk_nhds h.χ_cd.continuousAt
  filter_upwards [t.eventually h.rechart_right, h.left_inv] with z hz he
  simpa only [he] using hz

end Wedge.TailDeck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
