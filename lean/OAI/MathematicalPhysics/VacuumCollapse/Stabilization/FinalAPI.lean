module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementClaims
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Interfaces for tuning

* `API`: A+B example with extra structure for branch analysis (C).
* `AvenueAPI`: the input to tuning, a full matrix disk.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Final
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Set Filter Stabilization.Public SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## After tuning

We produce A+B together with the hypotheses needed for C:

* The hypotheses on the path of expanding station frames, usable as input
  to the reduced bifurcation solver; no infinitesimal isometries in the
  exterior at marginality.
* Advice on any branch field returned by that solver: from a sufficiently
  close reduced solution, we immediately get the station and the spectral
  information in public form.
-/

section

variable {d : ℕ}

/-- A level of regularity sufficient even at branch stations with some losses. -/
@[upar_def] def level (θ : Turf) : ℕ := θ.S / 10

structure Track (ex : Example d) (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d)
    (θ : Turf) (γ : ℕ) (β : ℝ) (R : East.Reader d) : Prop where
  size : ex.S = θ.Splan
  center : PeriodBranch.Center θ γ ex.P (level θ) (ex.cyl 0).east (ex.cyl 0).v β R Q
  noKilling : Coord.NoKilling (Regauge.physical (ex.cyl 0).v) {z | 0.130 < radF (sp z)}
  frame : ∀ σ ∈ ex.interval,
    East.Frame θ γ ex.P (level θ) (ex.cyl σ).east (ex.cyl σ).v β R
  czero : ∀ σ ∈ ex.interval, (ex.cyl σ).eScene.C (ex.cyl σ).v = 0
  linear : ∀ σ ∈ ex.interval,
    (East.ret γ ex.P β (ex.cyl σ).east (ex.cyl σ).v).action R = 1 + σ • A
  close {σ : Hy ℝ} (in_interval : Ev (σ ∈ ex.interval)) (near : Near (𝓝 0) σ) :
    East.Close ex.P (level θ) (ex.cyl 0).east (ex.cyl 0).v
      (ex.cyl σ).east (ex.cyl σ).v
  advice : ∃ δ > (0 : ℝ), ∀ σ ∈ ex.interval, ∀ v,
    Iso (level θ - 2000) univ (v - (ex.cyl 0).v) δ →
    PeriodBranch.Root γ ex.P (level θ - 2000) (ex.cyl σ).east (ex.cyl σ).v v →
    East.Frame θ γ ex.P (level θ - 2000) (ex.cyl σ).east v β R →
    (ex.cyl σ).eScene.C v = 0 ∧
    ∃ r b, Cylinder.Replies {ex.cyl σ with v} ex.P ex.S (- (β * ex.P)) r b ∧
      b.M = (East.ret γ ex.P β (ex.cyl σ).east v).action R

class API : Prop where
  realize {d : ℕ} (G : Network) (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d)
    (M : ℝ) (hd : 0 < d) (ha : Hurwitz A) (symm : ∀ x y, Q x y = Q y x) :
    ∃ ex : Example d, M ≤ ex.S ∧ ex.Claims G A Q ∧ ∃ θ γ β R, Track ex A Q θ γ β R

theorem headlineAB [API] : Public.TheoremAB := by
  intro d G A Q M hd ha symm
  obtain ⟨ex, large, claims, -⟩ := API.realize G A Q M hd ha symm
  exact ⟨ex, large, claims⟩

end

/-!
## Matrix disk input to the final split

The construction done twice, in reverse and then forward orientations,
yields a disk with exact full matrix control, with any requested
nondegeneracy width for the square.

`Cue` records the background hypotheses already achieved on such
a disk, to preserve upon splitting.
-/

@[upar_def] abbrev branchLevel (θ : Turf) := level θ - 2000

def RadiusWorks (θ : Turf) (P δ : ℝ) (u v : Ground (Ten ℝ)) (W E : Set (V 4)) : Prop :=
  ∀ u' v', Function.Periodic u' P → Function.Periodic v' P → Cuff u' v' →
    Iso (branchLevel θ) univ (u' - u) δ →
    Iso (branchLevel θ) univ (v' - v) δ →
    Clearance P δ u' v' W E

/-- Robust interior location. -/
def Robust (θ : Turf) (P : ℝ) (u v : Ground (Ten ℝ)) (W E : Set (V 4)) : Prop :=
  ∃ δ > (0 : ℝ), RadiusWorks θ P δ u v W E

/-- Shared across family. -/
structure Common where
  P : ℝ
  γ : ℕ
  rates : Frame.Rates
  decay : ℝ
  C : ℝ
  west : Setup
  east : Setup

/-- Partial physical hypotheses, to be combined with E frame and `Inside`. -/
structure Stage (θ : Turf) (P : ℝ) (p : Cylinder) : Prop where
  west : Station P θ.Splan 0.133 DI .i p.iScene p.u
  west_setup : p.west.RightI ⌈0.02 * θ.Splan⌉₊ P
  temporal : Temporal p.u rad 0.123 0.133
  cuff : Cuff p.u p.v
  consistent : p.Consistent
  czero : p.eScene.C p.v = 0
  vacuum : Physics.Vacuum p.v

structure Cue (G : Network) (θ : Turf) (c : Common) (p : Cylinder) : Prop where
  stage : Stage θ c.P p
  critical : |c.rates.s - θ.Splan| < 0.01
  interior : Public.West G θ c.rates c.P c.decay c.C p.west p.u
  west : p.west = c.west
  west_right : c.west.RightI ⊤ c.P
  east_right : c.east.RightE ⊤ c.P
  east : Agrees c.east p.east
  robust : Robust θ c.P p.u p.v p.west.locus p.east.locus
  nokill : Coord.NoKilling (Regauge.physical p.v) {z | 0.130 < radF (sp z)}

def Varies (θ : Turf) (P : ℝ) {X : Type} [TopologicalSpace X]
    (p : X → Cylinder) (x : X) : Prop :=
  ∀ y : Hy X, Near (𝓝 x) y →
    (p y).u - (p x).u ≺₀g[Iso (level θ) univ] 1 ∧
    East.Close P (level θ) (p x).east (p x).v (p y).east (p y).v

local notation "Op" d:arg => V d →L[ℝ] V d

/-- Spectral control. -/
structure Hit (θ : Turf) (c : Common) (β : ℝ) {n : ℕ} (R : East.Reader n)
    (p : Cylinder) (M : Op n) : Prop where
  frame : East.Frame θ c.γ c.P (level θ) p.east p.v β R
  linear : (East.ret c.γ c.P β p.east p.v).action R = M

abbrev square (c : Common) (β : ℝ) {n : ℕ} (R : East.Reader n) (p : Cylinder) :=
  (East.cell p.east p.v).square c.γ c.P β R

structure Avenue (G : Network) (d : ℕ) (θ : Turf) (c : Common) (β : ℝ)
    {n : ℕ} (R : East.Reader n) (p : (Op n) → Cylinder) : Prop where
  neg : β < 0
  disk : ∀ᶠ M in 𝓝 1,
    Cue G θ c (p M) ∧ Varies θ c.P p M ∧ Hit θ c β R (p M) M
  armed : Armed (width d) (square c β R (p 1))
  lip : ∃ K, ∃ S ∈ 𝓝 1, LipschitzOnWith K (fun M => square c β R (p M)) S

class AvenueAPI : Prop where
  build (G : Network) (d : ℕ) (M : ℝ) :
    ∃ (θ : Turf) (c : Common) (β : ℝ) (n : ℕ) (R : East.Reader n) (p : (Op n) → Cylinder),
      M ≤ θ.Splan ∧ Avenue G d θ c β R p

/-! ## Elementary consequences -/

variable {θ : Turf}

lemma height (h : θ.Valid) : Physics.Height θ θ.Splan (level θ) := by
  constructor <;> upar at h.tower

lemma branchHeight (h : θ.Valid) : Physics.Height θ θ.Splan (branchLevel θ) := by
  constructor <;> upar at h.tower

variable {p : Cylinder} {P : ℝ}

lemma east_inside {δ W E u v} (c : Clearance P δ u v W E) (hd : 0 < δ) :
    Inside P (rflip 0.123) .e v E := by
  obtain ⟨h, hh⟩ := c.east
  exact ⟨h, { hh with
    inside := fun _ hz => hh.inside _ (image_mono (Metric.self_subset_thickening hd _) hz) }⟩

variable [Physics.API] {γ k d : ℕ} {β : ℝ} {R : East.Reader d}

lemma Stage.solves (h : Stage θ P p) (b : East.Base θ γ P k p.east p.v) :
    Physics.ReducedEq p.east p.v :=
  (Physics.API.solve_iff b h.czero).mpr h.vacuum

lemma Stage.respond (h : Stage θ P p) (hk : Physics.Height θ θ.Splan k)
    (hf : East.Frame θ γ P k p.east p.v β R) (hb : β < 0)
    (hi : Inside P (rflip 0.123) .e p.v p.east.locus) :
    p.Replies P θ.Splan (- (β * P)) (Physics.step γ P β p.east p.v)
      (Physics.block γ P β p.east p.v R) ∧
      (ReturnIndex 0 ((East.ret γ P β p.east p.v).action R) →
        (Physics.step γ P β p.east p.v).Stable DE P (0.01 * θ.Splan)) := by
  have r := Physics.API.east hk hf hb h.czero (h.solves hf.toBase) hi
  refine ⟨⟨?_, r.evolution, r.block⟩, r.stable⟩
  refine ⟨h.west, r.station, h.cuff, h.temporal, ?_, h.west_setup,
    hf.hall.studio.setup.of_le ?_, hf.no_alloc, h.consistent, r.propagation⟩
  · exact fun z hz => hf.hall.studio.rim z ⟨hz.1, hz.2.trans (by norm_num)⟩
  · exact_mod_cast show ⌈0.02 * θ.Splan⌉₊ ≤ k from by upar at hf.valid.tower [hk.low]

end Final
end

namespace Public.Agrees
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha

variable {a b : Setup}

lemma locus (h : Agrees a b) : b.locus = a.locus := by
  unfold Setup.locus Setup.sensors Setup.senders
  rw [h.recvX, h.recvC, h.recvA, h.sendX, h.sendC, h.sendA]

end Public.Agrees

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
