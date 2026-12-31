module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailTrench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Regular plots for tail shell tests

* `Calyx.cribs`: from a regular aligned plot near the axis, get
  the Cribs hypotheses for applying the wedge-local estimates.
  `Ground.stage`: stage-scale data, useful for the Plays hypothesis.
* `Cribs.linearize`: nonlinear error estimate with cusp cancellation;
  used for upgrading an approximate tail expansion to high order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate -- internal

noncomputable section
section
namespace Focus

open Wedge Cyl ER Filter Topology

variable {c : Source.Config} {n : ℕ}

public section
open scoped EvRW

@[expose] section

def Chord.desk (b : Chord c) (j : Job c) : Desk c :=
  ⟨j.base.par.base, b.slots⟩

/-- Standard shell test for unit costs. -/
def Job.shell (j : Job c) (G : Gauge) (p : ℋ (X n)) (M : Mask (Fin n))
    (τ : ℋ ℝ) (x : ℋ (X 4)) : Shell n :=
  ⟨G, ⊤, c, j.root.v, τ, p, x, 1, 1, 1, M⟩

/-- Regularity at an axial event and nearby, with ordinary
bounds on the slice through the test parameter. -/
structure Calyx (j : Job c) (G : Gauge) (p : ℋ (X n)) (M : Mask (Fin n))
    (b : ℋ (X n → Chord c)) (t : ℋ ℝ) : Prop where
  metric (y : ℋ (X 3)) (_ : Cv y focus) :
    G.Sym ⊤ (fun z => (b z.1).metric z.2) (p, X.cons t y) 1 1 M.left
  metric_slice (y : ℋ (X 3)) (_ : Cv y focus) :
    ordinary.Sym ⊤ (b p).metric (X.cons t y) 1 1
  slots : G.Sym ⊤ (fun z => (b z.1).slots z.2) (p, t) 1 1 M.left
  slots_slice : ordinary.Sym ⊤ (b p).slots t 1 1
  pose : ordinary.Safe {z | Source.Pose.Valid z} ((b p).slots t).pose
  temporal : ordinary.Safe {z | Temporal (unpack z)} (((b p).play j).G (X.cons t focus))
  velocity : Ev (∀ᶠ z : X n × ℝ in 𝓝 (p, t),
    HasDerivAt (b z.1).slots (((b z.1).play j).velocity z.2) z.2)

end

variable [c.Ready] {j : Job c} {G : Gauge}

-- begin internal

open Petal Gauge

private theorem supplied {ι κ P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℋ P} {M : Mask ι} {x : ℋ E}
    {u : ℋ (P → E → F)} (h : G.Sym ⊤ (Function.uncurry u) (p, x) 1 1 M.left)
    (hc : ordinary.Sym ⊤ (u p) x 1 1) (n : ℕ) :
    Supplied G n u p x 1 1 M where
  sym w _ := by
    rw [show (fun _ : κ => 1 : κ → ℝ) = 1 by rfl, Sum.elim_one_one]; exact fiberPDs h w
  tame w _ := by simpa [Pi.one_def] using hc.bound w le_top trivial

private theorem exactAt (hg : Ground j) (b : Chord c) (t : ℝ)
    (hv : ((b.play j).pose t).Valid) (ht : (b.play j).G (X.cons t focus) ∈ Timed)
    (hp : CAt c.arity (b.play j).pose t)
    (h : CAt c.arity (b.play j).G (X.cons t focus))
    (hs : HasDerivAt b.slots ((b.play j).velocity t) t) :
    Desk.ExactAt ⟨j.base.par.base, b.slots⟩ (b.play j).G j.root.v t :=
  ⟨(velocity hg (s := b.slots t) hv ht (lab_eq hp hv h)) ▸ hs,
    hv.scale_cov (host hg).settings.scale t⟩

private theorem timed_on {T : Shell n} (h : T.Cradle) {x : ℋ (X 4)} (hx : T.On x)
    {g : ℋ TenF} (ht : ordinary.Safe Timed (g T.root))
    (hg : ∀ y : ℋ (X 4), T.On y → ordinary.Sym ⊤ g y 1 1) :
    ordinary.Safe Timed (g x) := by
  refine safe_along timed_open ht (tiny h hx) (fun y hy => hg y ?_)
  unfold Shell.On
  evt [hx, hy] with hx hy
  exact (convex_segment (𝕜 := ℝ) T.root T.y).segment_subset (left_mem_segment ..) hx hy

-- end internal

theorem Ground.stage (hg : Ground j) (G : Gauge) :
    Source.StageScale G c j.root.v j.root.L j.box := /-impl-/ by
  obtain ⟨v, hv⟩ := hg.scene
  have hr : Source.Good c j.root.v := (host hg).feed.rates
  have hp : 0 < j.root.L := (host hg).stage.pos
  have safe {y : ℋ (X 3)} (hy : Ev (y ∈ j.box)) : G.Safe j.box y :=
    .of_compact hv.compact hy
  exact
    { good := .all hr
      limited := .const _
      speed := Safe.dom_one_left (.const hr.pos)
      pos := .all hp
      step := Safe.dom_one_left (.const hp)
      tight := .all ⟨hv.compact, fun y hy => (hv.packed y hy).1⟩
      limited_box := fun _ hy => (safe hy).dom
      off := fun _ hy => Safe.dom_one_left
        ((safe hy).map (f := fun y => ‖X.tail y‖) (by fun_prop)
          (fun y hz => norm_pos_iff.mpr (hv.packed y hz).1)) }

theorem Calyx.cribs {p : ℋ (X n)} {M : Mask (Fin n)} {τ} {x : ℋ (X 4)} {b}
    (hc : Calyx j G p M b (x 0)) (hg : Ground j)
    (hT : (j.shell G p M τ x).Cradle) :
    (j.shell G p M τ x).Cribs (fun q => (b q).desk j)
      (fun q => ((b q).play j).G) := /-impl-/ by
  let T := j.shell G p M τ x
  let r : ℋ (X n → Aug.Play c) := fun u => (b u).play j
  have ride : Ride G p M (fun q => (r q).pose) (x 0) := Ride.slots hc.slots hc.pose
  have ride' : Ride ordinary p M (fun _ => (r p).pose) (x 0) :=
    Ride.slots (lift hc.slots_slice p M) hc.pose
  have ry {y : ℋ (X 4)} (hy : T.On y) : Ride G p M (fun q => (r q).pose) (y 0) := by
    evrw [hy.time]; exact ride
  have ry' {y : ℋ (X 4)} (hy : T.On y) : Ride ordinary p M (fun _ => (r p).pose) (y 0) := by
    evrw [hy.time]; exact ride'
  have echo {y : ℋ (X 4)} (hy : T.On y) : Ev (y = X.cons (x 0) (X.tail y)) := by
    have : Ev (y 0 = x 0) := hy.time
    evt [this] with e; rw [← e, X.cons_tail]
  have fields (y : ℋ (X 4)) (hy : T.On y) :
      G.Sym ⊤ (fun z => (r z.1).G z.2) (p, y) 1 1 M.left := by
    apply (ry hy).metric
    evrw [echo hy]
    exact hc.metric _ (tiny_spatial hT hy)
  have fixed (y : ℋ (X 4)) (hy : T.On y) :
      ordinary.Sym ⊤ (r p).G y 1 1 := by
    apply slice ((ry' hy).metric (j := j) (b := fun _ => b p) ?_)
    evrw [echo hy]
    exact lift (hc.metric_slice _ (tiny_spatial hT hy)) _ _
  refine
    { slots := supplied (u := fun q => (b q).slots) hc.slots hc.slots_slice _
      fields := fun y hy => supplied (u := fun q => (r q).G) (fields y hy) (fixed y hy) _
      data := fun y hy => supplied ((ry hy).data hg (tube_on hT hy))
        (slice ((ry' hy).data hg (tube_on hT hy))) _
      pose := hc.pose
      temporal := fun y hy => timed_on hT hy hc.temporal fixed
      germ := ?_ }
  have ha := fields T.root T.on_root
  evt [hc.velocity, (ride.sym.uc.lower le_top).ev_nat (n := c.arity),
      (ha.uc.lower le_top).ev_nat (n := c.arity), hc.pose.mem, hc.temporal.mem]
    with vel hp h hv ht
  filter_upwards [vel, axis_germ (q := r) hp h hv ht] with z u ⟨vz, tz, pz, hz⟩
  exact exactAt hg _ _ vz tz pz hz u

end
end Focus
end

namespace Wedge.Shell
open scoped Dominance

open ER
variable {n : ℕ} {T : Shell n}

/-- Subtracting background force and linearized operator on H leaves
a term of much higher tail order (vs. the assumed order m for H).
The linear term on the cusp is quiet to this order; the remaining
terms are quadratic in the metric perturbation, including the cusp. -/
public theorem Cribs.linearize
    {D : ℋ (X n → Desk T.c)} {B H : ℋ (X n → TenF)}
    {L : ℝ} {φ : ℋ (X n → Source.Profile)}
    (hc : T.Cribs D B) (hT : T.Cradle) (hr : T.G.Dom T.R 1) (hl : T.Lit)
    (hp : T.Plays L φ) (hH : T.At ⊤ H (T.d ^ Source.m T.b)) :
    T.At ⊤ (fun q =>
      (D q).F (B q + (D q).cusp (B q) T.b L (φ q) + H q) -
        (D q).F (B q) - (D q).linF (B q) (H q))
      (T.d ^ (Source.m T.b + T.c.α * T.c.D / 20)) := /-impl-/ by
  let u : ℋ (X n → TenF) := fun q => (D q).cusp (B q) T.b L (φ q)
  have cheap (k : ℕ) (t : ℋ ℝ) : T.G.Dom (T.R ^ k * t) t := by
    simpa using (hr.pow k).mul_right t
  have hd : T.At ⊤ (B+u+H-B) (T.d ^ Source.m T.b) := by
    simp only [add_assoc, add_sub_cancel_left]
    exact ((hc.cusp hT hl hp).mono (cheap ..)).add hH
  obtain ⟨m1, m2⟩ := Focus.Petal.slack_m hT
  refine hc.residue hT hl hp (hT.shifts hd) ?_ ?_ ?_ (cheap ..)
  · dominance only [hr, hT.depth, T.d_pos, m1]
  · exact Ev.all fun p => by simp [add_assoc]
  · dominance only [hr, hT.depth, T.d_pos, m2]

end Wedge.Shell

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
