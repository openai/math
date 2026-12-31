module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamFilm
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Score
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Pin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Transport for the exterior expansion

Contracts for the fast part of the exterior matching games (Hl; [V] K).

* `Board.PhasePlayer`: phase correction with interior edge retrieval;
  also, in pinned play, incoming phase acquisition with matching to long
  reads.
* `Board.WavePlayer`: oscillatory amplitude correction with edge
  retrieval.
* `Board.Burst`: the leading amplitude.
* `Board.ShiftPlayer`: pinned exterior wave response to pressure-inducing
  amplitudes sent from the interior.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Ray
open scoped ContDiff Real
open scoped SmoothBranching.FastInstances

set_option genInjectivity false
set_option genSizeOf false

open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {θ : Turf} (B : Board θ)

/-! ## Phase player -/

/-- Short notation for the edge equation with the *total* phase
source `s` (the mean increment is already incorporated). -/
def Inbox (T : ℝ) (s : Hy (Duo PhaseFn)) (h : Half)
    (ψ : Slot B.key → Hy PhaseFn) : Prop :=
  ∀ q, B.key.PhaseAt q.1 T (0, s q.2, 0) h 0 (ψ q)

/-- Result: eikonal solved on the aperture, with exact edge increment.
The argument `s` is the same total source. -/
def PhaseReturn (pin : Bool) (φ : Scalar) (z : Hy ℂ) (T : ℝ)
    (s : Hy (Duo PhaseFn)) (ψb ψo : Slot B.key → Hy PhaseFn) : Prop :=
  ∃ p : Hy (Duo (PhRaw B.count)), (B.phaseRaw pin z).Ok B.ω.sub 1 p ∧
    (∀ i, Ev (∀ x ∈ B.rays 10, B.key.D φ (p i).1 x = -s i x)) ∧
    (∀ q : Slot B.key, Ev (Set.EqOn (p q.2).1
      (B.key.combine q.1 (ψb q) (ψo q)) (B.key.aperture q.1 T)))

/-- The phase drive due to a played song. -/
def songDrift (φ : Scalar) (a : Song θ) : Scalar :=
  B.drift φ a.u.uncurry fun t => (a.slots t).frame

/-- Strategy for the exterior player in the pinned phase step.
Given a provisional source and the source updated by a macro response,
the strategy phases at the seam agree up to exactly the response's
phase reading from the remote past to the seam. -/
structure Handle (v : Show θ) (φ : Scalar) (z : Hy ℂ) (T : ℝ)
    (H : Hy (Duo PhaseFn) → Slot B.key → Hy PhaseFn) : Prop where
  inbox {s} : B.PhaseSource z s → B.Inbox T s .back (H s)
  solve {s ψo} : B.PhaseSource z s → B.Inbox T s .out ψo →
    B.PhaseReturn true φ z T s (H s) ψo
  zero {s} {δ r : Hy ℝ} :
    B.PhaseSource z s → δ ≺ 1 → r ≺ 1 → (∀ i, Ev (Set.EqOn (s i) 0 (B.rays 10))) →
    ∀ q, Ev (∀ l ∈ duty δ r, H s q (B.key.seam q.1 .back l) = 0)
  pays {s₀ s₁} {δ r : Hy ℝ} {song : Hy (Cx (Song θ))} :
    B.PhaseSource z s₀ → B.PhaseSource z s₁ → δ ≺ 1 → r ≺ 1 →
    (∀ i, Ev (Set.EqOn (s₁ i - s₀ i) (B.songDrift φ (song (probe i))) (B.rays 10))) →
    (∀ i, Ev (Differentiable ℝ (fun t => ((song (probe i)).slots t).frame))) →
    (∀ i j, Ev (∀ l ∈ duty δ r,
      Sky.Reads B.key.fleet.g (fun t => (v.slots t).frame) (v.portVary (song (probe i)))
        (B.key.fleet.sky j l) (B.key.readLong v (song (probe i)) j l))) →
    B.key.Pays v song (H s₁) δ r (fun q => H s₀ q ∘ B.key.seam q.1 .back)

structure PhasePlayer (v : Show θ) (φ : Scalar) : Prop where
  free {z T s ψb ψo} :
    B.Allowed false z → B.key.Range T → B.PhaseSource z s →
    B.Inbox T s .back ψb → B.Inbox T s .out ψo →
    B.PhaseReturn false φ z T s ψb ψo
  pin {z T} :
    B.Allowed true z → B.key.Range T → ∃ H, B.Handle v φ z T H

/-! ## Wave player -/

/-- Legal wave increment, with no leading signal. -/
structure Shout (z : Hy ℂ) (n : ℕ) (v : Hy (Duo WaveFn)) : Prop where
  ok (silent) : (B.ampRaw silent z).Ok B.ω.sub 1 (fun i => (v i, 0))
  mirror (i) : Ev (AmpMirror (n := B.count) (v i, 0) ((-1 : ℝ) ^ n • (v i, 0)))
  tuned : ∃ k, ∀ i, Ev (AmpTuned (n := B.count) k (v i, 0))

def OnEdge (T : ℝ) (v : Hy (Duo WaveFn)) (w : Slot B.key → Hy WaveFn) : Prop :=
  ∀ q, Ev (Set.EqOn (v q.2) (w q) (padded (B.key.overlap q.1 T)))

def Pulled (T : ℝ) (n : ℕ) (s : Hy (Duo WaveFn)) (h : Half)
    (w : Slot B.key → Hy WaveFn) : Prop :=
  ∀ q, B.key.WaveDriven q.1 T n (0, 0, s q.2) h (w q)

def WaveZero (φ : Scalar) (v : Hy (Duo WaveFn)) : Prop :=
  ∀ i, Ev (∀ y ∈ padded B.E, B.key.W φ (v i) y = 0)

structure WavePlayer (φ : Scalar) : Prop where
  drive {pin z T n s} :
    B.Allowed pin z → B.key.Range T → B.WaveSource z n s →
    ∃ w, B.Pulled T n s .back w ∧ ∀ u, B.Pulled T n s .out u →
      ∃ v, B.Shout z n v ∧
        B.OnEdge T v (fun q => w q + u q) ∧
        ∀ i, Ev (∀ y ∈ padded B.E, B.key.W φ (v i) y = -s i y)
  receive {pin z T n} {w : Slot B.key → Hy WaveFn} :
    B.Allowed pin z → B.key.Range T → (∀ q, B.key.WaveFree q.1 T n (w q)) →
    ∃ v, B.Shout z n v ∧ B.OnEdge T v w ∧ B.WaveZero φ v

/-! ## Leading amplitude -/

/-- A minimal match at the root. -/
def Level (l : Lilt θ) : Prop :=
  (B.stem l).J = B.τ.tip.J

theorem level_of_lens {B : Board θ} {l : Lilt θ} {n : ℕ}
    (h : (B.stem l).lens n = B.τ.tip.lens n) : B.Level l := by
  unfold Level
  funext t
  rw [Cusp.Input.J, Cusp.Input.J,
      ← Cusp.Input.view_lens (n := n) (i := B.stem l), h, Cusp.Input.view_lens]

/-- Strong properties of the leading wave. -/
structure LeadingWave (φ : Scalar) (seed : Fin B.count → Hy WaveFn)
    (W : Hy WaveFn) : Prop where
  edge {T} : B.key.Range T → ∀ i, Ev (Set.EqOn W (seed i) (padded (B.key.overlap i T)))
  wave : Ev (∀ y ∈ padded B.E, B.key.W φ W y = 0)
  frequency : Ev (∀ x ∈ B.E,
    circular (B.key.base x) (grad φ x) (firstHarmonic W x) ∧
    ∀ t, W (x,t) = carrier 1 (firstHarmonic W x) t)
  quad : Ev (∀ x ∈ B.E,
    ∃ c, ∀ t, Reduced.qform.fastQuad (B.key.param x, B.key.base x)
      (grad φ x) (jFast W (x,t)) = c)

structure Burst (φ : Scalar) (seed : Fin B.count → Hy WaveFn)
    (a : Hy (AmpRaw B.count)) : Prop where
  ok : (B.ampRaw false 1).Ok B.ω.slim 1 (fun _ => a)
  mirror : Ev (AmpMirror a (-a))
  tuned : Ev (AmpTuned 1 a)
  leading {l : Lilt θ} : B.Level l → B.LeadingWave φ seed (B.carrierFilm l a)

/-! ## Pressure shift player -/

/-- Cross part of the effective stress, Eulerian at leading order. -/
def crossMean (φ : Scalar) (W v : WaveFn) (x : Sp) :=
  circleMean (fun t => Reduced.qform.cross
    (B.key.param x, B.key.base x) (grad φ x)
    (jFast W (x, t)) (jFast v (x, t)))

/-- A polynomial outgoing wave reply.
Every coefficient sample itself achieves the desired stress correction
(independent of log). -/
structure ShiftReply (φ : Scalar) (z : Hy ℂ) (T : ℝ)
    (W : Hy WaveFn)
    (w : Slot B.key → Hy (ℝ → WaveFn))
    (force : Duo (Hy MeanFn))
    (v : Hy (ℝ → Duo WaveFn)) : Prop where
  poly : ∃ d, Ev (P1 d v)
  edge (q) : Ev (∀ t, Set.EqOn (v t q.2) (w q t) (padded (B.key.overlap q.1 T)))
  shout (t : ℝ) : B.Shout z 1 (v t)
  wave (t : ℝ) : B.WaveZero φ (v t)
  stress (t : ℝ) (i) : Ev (Set.EqOn (B.crossMean φ W (v t i)) (force i) B.E)

variable [Tracks]

/-- Given the interior answer (a polynomial), together with a broadcast,
extend to the exterior with the required mean stress. -/
def ShiftPlayer (v : Show θ) (φ : Scalar) (seed : Fin B.count → Hy WaveFn)
    (a : Hy (AmpRaw B.count)) : Prop :=
  ∀ {l z T δ r dev} {h : Fin B.count → Hy ℝ} {F y song p Z}
    {w : Slot B.key → Hy (ℝ → WaveFn)},
    B.Level l → B.Allowed true z → B.key.Range T → δ ≺ 1 → r ≺ 1 →
    B.key.Twined z F → B.key.Broadcast v δ r dev z h F y song p Z →
    (∀ q, B.key.Emits q.1 T (seed q.1) (Z q.2 q.1) (w q)) →
    ∃ V, B.ShiftReply φ z T (B.carrierFilm l a) w
      (fun i => (F (probe i)).uncurry - (song (probe i)).force.uncurry) V

/-- Full suite of fast solvers. -/
structure Beams (v : Show θ) (φ : Scalar) (seed : Fin B.count → Hy WaveFn)
    (a : Hy (AmpRaw B.count)) : Prop where
  phase : B.PhasePlayer v φ
  wave : B.WavePlayer φ
  burst : B.Burst φ seed a
  shift : B.ShiftPlayer v φ seed a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
