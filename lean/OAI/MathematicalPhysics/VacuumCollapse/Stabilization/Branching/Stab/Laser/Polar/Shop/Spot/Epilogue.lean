module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.Pin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot

/-!
# After capturing an interior expansion

Physical outputs in the fixed region and retarded responses near a node.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Reef Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Stab.Port SmoothBranching.Stab.Port
open Reef.Cove hiding diamond
open scoped Quick
attribute [local instance] staff

section

variable {c : Spot} {P X E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Passing small errors to jets -/

def Adj (c : Spot) (x y : Hy X) : Prop :=
  Ev (dist y x ≤ c.a^8)

def Ethereal (c : Spot) (f : Hy (X → E)) (x : Hy X) : Prop :=
  AllJetAt c.freq.poly 1 f x ∧ Mote c.freq.poly (f x)

variable {x y : Hy X}

section
omit [NormedSpace ℝ X] [NormedSpace ℝ P]
lemma Adj.refl : c.Adj x x := .of_forall (by intro; rw [dist_self]; positivity)

lemma Adj.near {z} (e : c.Adj x y) (h : Near (𝓝 z) x) : Near (𝓝 z) y := by
  apply h.trans_dist
  have b : Near (𝓝 0) (c.a^8) := by
    simpa using! c.pier.a_near.pow 8
  exact squeeze_zero' (.of_forall (fun _ ↦ dist_nonneg))
    (e.mono (by intro _ h; rw [dist_comm]; exact h)) b.tendsto

lemma Adj.fst {x y : Hy (X × P)} (e : c.Adj x y) : c.Adj x.1 y.1 :=
  e.mono fun h ↦ (le_max_left ..).trans h
lemma Adj.snd {x y : Hy (X × P)} (e : c.Adj x y) : c.Adj x.2 y.2 :=
  e.mono fun h ↦ (le_max_right ..).trans h

lemma Adj.limited (e : c.Adj x y) (h : Limited x) : Limited y := by
  obtain ⟨C,k,l⟩ := h
  have b : Near (𝓝 0) (c.a^8) := by simpa using! c.pier.a_near.pow 8
  refine ⟨C+1,by positivity,?_⟩
  simp only [abs_norm,abs_one,mul_one]
  simp only [abs_norm,abs_one,mul_one] at l
  filter_upwards [e,l,b.ev (ge_mem_nhds zero_lt_one)] with _ u v w
  linarith [norm_sub_norm_le y x, dist_eq_norm y x]

end

variable {f : Hy (X → E)}

lemma Ethereal.congr_point (h : c.Ethereal f x) (e : Ev (x = y)) : c.Ethereal f y :=
  ⟨h.1.congr_point e,h.2.congr (e.mono (by intro _ k; exact congrArg f k.symm))⟩

lemma fades (h : ∀ y : Hy X, c.Adj x y → c.Ethereal f y) :
    Far.FadesAt c.freq f x := by
  intro n
  refine ⟨((h x .refl).1 n).1, vanish (s:=Metric.closedBall x (c.a^8)) ?_
    (fun z e ↦ (h z e).2) (fun z e ↦ (h z e).1) _⟩
  refine InterpCone.halo.mono fun y hy ↦ ?_
  simp only [Metric.mem_closedBall,dist_eq_norm]
  ugrow [hy,c.freq.a_poly]

abbrev stage (c : Spot) := c.cove.diamond c.low

namespace Core
open SmoothBranching.Ultra.Extensions

variable (g : c.Core)
include g

lemma eight : c.low ≤ c.k.fleet.maxT := g.geometry.eight

lemma arena : IsOpen c.stage := g.geometry.diamond_open _ g.eight

lemma seven : 7 * c.k.fleet.L < c.low := by
  dsimp [Spot.low,Key.low]; linarith [g.pos]

lemma stretch : c.region ⊆ c.stage := c.cove.diamond_mono g.seven.le

lemma widen {x y : Hy (V 4)} (hx : Ev (x ∈ c.region)) (e : c.Adj x y) :
    Ev (y ∈ c.stage) := by
  have s : diaClosed (7*c.k.fleet.L) ⊆ dia c.low := fun _ k ↦ lt_of_le_of_lt k g.seven
  have cp := (compact_diaClosed _).image_of_continuousOn
    (f:=c.chart) (fun _ k ↦ (g.geometry.chart_cd _ (dia_mono g.eight (s k))).continuousAt.continuousWithinAt)
  have r : c.region ⊆ c.chart '' diaClosed (7*c.k.fleet.L) :=
    Set.image_mono (show dia (7*c.k.fleet.L) ⊆ diaClosed _ from by
      intro z h; change _ ≤ (7 * c.k.fleet.L); exact le_of_lt h)
  obtain ⟨w,hw,n⟩ := cp.exists_near
    (hx.mono fun h ↦ r h)
  exact (e.near n).open g.arena (Set.image_mono s hw)

end Core

/-! ## Evaluating the sheet and a thread -/

variable {s : StateFam P} {u : Hy State} {A : Hy DomeAmp}
  {t : Hy P} {α : P →L[ℝ] ℝ} {nl : Hy P → Role}

structure Photo (c : Spot) (u : Hy State) : Prop where
  core : c.Core
  stamp : c.pier.Stamp c.low 2 u
  exact : c.pier.Exact c.low (c.cove.error c.a u)

structure Album (c : Spot) (A : Hy DomeAmp) (α : P →L[ℝ] ℝ) (s : StateFam P) : Prop where
  photo (t : Hy P) : Limited t → c.Photo (s t)
  joint (t : Hy P) : Limited t → c.pier.Joint c.low t s
  glint (t : Hy P) : Limited t → c.pier.Glint c.low (c.cove.dawn (α t • A)) (s t)

lemma album [FiniteDimensional ℝ P] (g : c.Core) (h : (c.sheet A α nl).Captured c.k s) :
    c.Album A α s where
  photo t k := ⟨g,(h.rate 1 t k).2.1,Pier.exact_iff.mpr fun n ↦ (h.rate n t k).2.2.2⟩
  joint t k := (h.rate 1 t k).1
  glint t k := (h.rate 1 t k).2.2.1

lemma Photo.mild (h : c.Photo u) : c.pier.Mild c.low u := h.stamp.mild

lemma Photo.near (h : c.Photo u) (x : Hy (V 4)) (hx : Ev (x ∈ c.region)) :
    ‖c.phys c.a u x - c.k.base x‖ ≺ 1 := by
  obtain ⟨z,g,e⟩ := h.core.low.hall.seated (h.core.widen hx .refl)
  let y : Hy (V 4) := c.pier.seat z
  have s := g.still h.mild
  have k : Mote .base (c.cove.slow u y) := Budget.strict_base.mpr s.inc
  have j : Mote .base (c.a^4 • c.wave u (y,c.phase c.a u y / c.a^4)) :=
    Budget.strict_base.mpr (s.crest _)
  have w : Mote .base (c.phys c.a u x - c.k.base x) := (k.add j).congr (e.mono ?_)
  · unfold Mote at w; ugrow [w]
  intro _ a; rw [← a]
  change (c.k.base y+c.cove.slow u y)+ c.a^4 • c.wave u (y,_) - c.k.base y = _
  rw [add_assoc,add_sub_cancel_left]

namespace Album

variable (h : c.Album A α s) (l : Limited t)
include h l

lemma jet (x : Hy (V 4)) (hx : Ev (x ∈ c.region)) :
    AllJetAt c.freq.poly 1 (fun y ↦ c.phys c.a (s y.1) y.2) (t,x) := by
  have k := (h.photo t l).core
  obtain ⟨z,g,e⟩ := k.low.hall.seated (k.widen hx .refl)
  have a : c.pier.Sitting c.low z t s := ⟨g,h.joint t l⟩
  have j := (a.cam (Center.const (c:=0))).jet
  simp only [cam_zero] at j
  exact j.congr_point (e.mono fun i ↦ Prod.ext rfl i)

lemma resid [Reduced.ReducedAPI] (x : Hy (V 4)) (hx : Ev (x ∈ c.region)) :
    Far.FadesAt c.freq (fun y ↦ c.equation (c.phys c.a (s y.1)) y.2) (t,x) := by
  refine fades fun y a ↦ ?_
  have l' := a.fst.limited l
  have p := h.photo _ l'
  obtain ⟨z,g,e⟩ := p.core.low.hall.seated (p.core.widen hx a.snd)
  refine Ethereal.congr_point (x:=(y.1,c.pier.seat z)) ?_ (e.mono fun i ↦ Prod.ext rfl i)
  have r : c.pier.Sitting c.low z y.1 s := ⟨g,h.joint _ l'⟩
  have j := (r.equation (Center.const (c:=0))).jet
  have w := g.accurate 0 p.mild p.exact
  simp only [cam_zero] at j w
  exact ⟨j,w⟩

end Album

variable {job : Role} {v : Hy State}

lemma Photo.reply [Reduced.ReducedAPI] (p : c.Photo u)
    (solo : c.Solo α t job) (h : ∀ n, c.LRate job n u v) :
    c.Reply job u v := by
  have stamp := (h 0).1
  have k := p.core
  refine ⟨?_,?_,k.support stamp,?_⟩
  · intro x hx
    obtain ⟨z,g,e⟩ := k.low.hall.seated (k.widen hx .refl)
    have j := (g.camD p.mild stamp.mild 0).jet
    simp only [camD_zero] at j
    exact j.congr_point e
  · intro x hx
    refine fades fun y a ↦ ?_
    obtain ⟨z,g,e⟩ := k.low.hall.seated (k.widen hx a)
    refine Ethereal.congr_point ?_ e
    have j := (g.dEquation p.mild stamp.mild 0).jet
    have w := g.accurateD 0 p.mild p.exact stamp.mild
      (Pier.exact_iff.mpr fun n ↦ (h n).2)
    simp only [camD_zero,cam_zero] at j w
    have l := Budget.bound_base.mp (g.hall.chart_jet g.dia).val
    refine ⟨j.sub ?_,w⟩
    have a : TameAt c.freq.poly job.force (c.pier.seat z) :=
      ⟨(solo.bound _ l).mono_budget c.freq.sub_le,fun _ ↦ solo.smooth.mono fun i ↦ i.contDiffAt⟩
    exact (JAt.smul1 (f:=fun _ ↦ c.a^4) (.const (by ugrow [c.freq.a_poly])) a).jet
  · filter_upwards [k.variation,k.support p.stamp,k.support stamp]
      with _ i j l using i _ _ j l

/-! ## Pocket threads -/

def Silent (c : Spot) (b τ : ℝ) (v : State) : Prop :=
  ∀ x ∈ c.stage, x 0 ≤ τ → ∀ u, c.vary b u v x = 0

variable {τ δ r : Hy ℝ} {H bg : Hy Story} {n : ℕ} {d e : ℝ} {D : Hy Control.Device}

lemma Core.silent (g : c.Core) (h : c.pier.Dark c.low (c.cut τ) H) :
    Ev (c.Silent c.a τ (H c.a)) := by
  filter_upwards [h,c.pier.a_ok] with _ h k x hx m u
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨a,b,w⟩ := h c.a k z hz ((g.low.cut_iff hz).mpr m)
  have l : c.cove.toChart (c.cove.chart z) = z := g.low.left hz
  have eq : (fun t : ℝ ↦ c.phys c.a (u + t • H c.a) (c.cove.chart z)) =
      (fun _ ↦ c.phys c.a u (c.cove.chart z)) := by
    funext t
    simp [phys,Cove.phys,Cove.phase,Cove.offset,media,Cove.wave,l,a,b,w]
  exact (congrArg (deriv · 0) eq).trans (deriv_const _ _)

def Attempt (c : Spot) (e : ℝ) (job : Role) (A : Hy DomeAmp) (τ : Hy ℝ) (bg : Hy Story)
    (n : ℕ) (s : Stage) : Prop :=
  ∃ H : Hy Story, c.pier.Run e job.kind n s (job.gain • A) job.force bg H ∧
    c.pier.Dark e (c.cut τ) H

structure LocalTest (c : Spot) (α : P →L[ℝ] ℝ) (t : Hy P) (job : Role) (τ : Hy ℝ) : Prop where
  solo : c.Solo α t job
  pin : job.kind = .pin
  bounded : Ev (|job.gain| ≤ 8)
  moment : c.Moment τ
  past : Ev (∀ x, x 0 ≤ τ → job.force x = 0)

variable [Reduced.ReducedAPI] [Spindle] [Loom]
  [Transit] [Tram] [Passages] [SeedAPI] [Reduced.PolarAPI] [Quart.Theory] [PhaseAPI]
  (inp : c.Supply δ r D A)

namespace LocalTest

variable (w : c.LocalTest α t job τ)
include inp w

lemma step {q} (g : c.Tighten d e)
    (k : c.pier.Built d (n+1) (job.gain • A) bg)
    (a : c.Attempt d job A τ bg n q) :
    c.Attempt e job A τ bg (q.nextRow n) q.next := by
  obtain ⟨_,b,h⟩ := a
  obtain ⟨_,e,l⟩ := Start.dusk ⟨b,fun _ ↦ k⟩ g inp w.solo.level w.bounded w.pin w.moment
    ⟨w.solo.kind,.of_forall (by intro; exact c.cut_past _),
     w.past.mono (fun i z hz m ↦ i _ ((g.outer.cut_iff hz).mp m)),h⟩
  exact ⟨_,e.run,(h.mono g.lt.le).add l⟩

lemma attempt (g : c.Tighten d e) (k : c.pier.Built d n (job.gain • A) bg) (hn : 4 ≤ n) :
    c.Attempt e job A τ bg n .a := by
  induction n, hn using Nat.le_induction generalizing e with
  | base =>
    exact ⟨_, Pier.Built.linear (k.mono g.lt.le) (w.solo.fee g.inner) (by omega) le_rfl w.solo.kind
      (fun _ ↦ le_rfl),.zero⟩
  | succ m hm ih =>
    obtain ⟨_,g1,r⟩ := g.split
    obtain ⟨_,g2,r⟩ := r.split
    obtain ⟨_,g3,g4⟩ := r.split
    have a := ih g1 (k.down (by omega) (by omega))
    have b := w.step inp g2 (k.mono g1.lt.le) a
    have d := w.step inp g3 (k.mono (g1.trans g2).lt.le) b
    exact w.step inp g4 (k.mono ((g1.trans g2).trans g3).lt.le) d

lemma thread [FiniteDimensional ℝ P] (u : Tune α nl)
    (h : (c.sheet A α nl).Captured c.k s) :
    ∃ v : Hy State, (∀ n, c.LRate job n (s t) v) ∧ Ev (c.Silent c.a τ v) := by
  let cond (n : ℕ) (z : Hy (State × State)) :=
    c.pier.Stamp c.low 2 z.1 ∧
    c.pier.Mark c.low n n n (s t - z.1) ∧
    c.LRate job n z.1 z.2 ∧ Ev (c.Silent c.a τ z.2)
  have pl (n : ℕ) : Plateau (cond n) := by
    refine .and (stamp_pl.pull Prod.fst) (.and ?_ (.and lrate_plateau ?_))
    · exact (Pier.Mark.plateau ..).pull (fun z : State × State ↦ s t - z.1)
    · exact .ev (fun z : State × State ↦ c.Silent c.a τ z.2)
  suffices k : ∃ z : Hy (State × State), ∀ n, cond n z by
    obtain ⟨z,hz⟩ := k
    exact ⟨_, lrate_stable inp.core (hz 0).1.mild (fun n ↦ (hz n).2.1)
      (fun n ↦ (hz n).2.2.1), (hz 0).2.2.2⟩
  refine Plateau.diag pl ?_
  intro n
  obtain ⟨_,x,j,l⟩ := h.approximate (n+4) (by omega)
  have k := w.solo.built u (by omega) (j.good t w.solo.limited)
  obtain ⟨H,b,a⟩ := w.attempt inp inp.core.middle k (by omega)
  refine ⟨(x t c.a,H c.a), fun m hm ↦
    ⟨?_,l m (by omega) t w.solo.limited,lrate_eval inp.core w.solo.kind b (by omega),
      inp.core.silent a⟩⟩
  exact Loom.stamp inp.core.low.hall (k.mono inp.core.middle.lt.le).fit

end LocalTest

include inp in
theorem pocket_test [FiniteDimensional ℝ P] (u : Tune α nl) (l : Limited t)
    (h : (c.sheet A α nl).Captured c.k s) (b : Ev (|α t| ≤ 8)) :
    Focus.Test c.freq (c.k.context c.i).node
      ((c.k.context c.i).lin c.k.param (c.phys c.a (s t))) := by
  intro τ nt f sm j _ past
  change Near (𝓝 (c.chart 0 0)) τ at nt
  rw [chart_zero] at nt
  let job : Role := ⟨.pin,α t,f,0⟩
  have w : c.LocalTest α t job τ :=
    ⟨⟨l,by simp [job],.of_forall rfl,sm.mono fun i ↦ i.1,fun x _ ↦ j x⟩,rfl,b,nt,past⟩
  obtain ⟨v,vh,vs⟩ := w.thread inp u h
  have k := inp.core
  have q := ((album k h).photo t l).reply w.solo vh
  let du : Hy MeanFn := c.vary c.a (s t) v
  refine ⟨(c.a^4)⁻¹ • du, fun x hx ↦ ?_⟩
  have pos : 0 < 7 * c.k.fleet.L := by linarith [k.pos]
  have hr : Ev (x ∈ c.region) := hx.open
    (k.geometry.diamond_open _ (k.seven.le.trans k.eight))
    ⟨0,by simpa [dia] using pos,rfl⟩
  have jt : AllJetAt c.freq.poly 1 du x := q.jet x hr
  have bd : (c.a^4)⁻¹ ≲[c.freq.poly] 1 := by ugrow [c.freq.a_poly]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hr,(jt 2).1,vs] with _ r i n
    refine ⟨by simpa using! i.const_smul (c.a^4)⁻¹,fun g ↦ ?_⟩
    have e : du x = 0 := n x (k.stretch r) g _
    rw [Pi.smul_apply,e,smul_zero]
  · simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    ugrow [bd,jt.val]
  · have m : Mote c.freq.poly (c.dEquation (c.phys c.a (s t)) du x - c.a^4 • f x) := by
      have z := (q.resid x hr 0).2
      rw [Mote]
      simp only [jnorm_zero] at z
      exact z
    suffices o : Mote c.freq.poly
      ((((Reduced.qform.form 1).lin (c.k.param x,j2 (c.phys c.a (s t)) x))).resid
        (j2 ((c.a^4)⁻¹ • du) x) - f x) from by
      unfold Mote at o
      exact o.strict.bound
    apply (m.scale bd).congr
    filter_upwards [c.pier.a_ok] with _ i
    rw [jet_smul,Reduced.qform_one,LC.resid_smul,smul_sub,
      inv_smul_smul₀ (pow_ne_zero _ (show c.a ≠ 0 from i.1))]
    rfl

end

/-! ## Far from the node

Away here is in the standard sense: in the halo of a standard point
different from the node. At such sites, amplitude bounds are ordinary
jet bounds (as opposed to the conormal bounds in general). At an
axial limit site we use that we're off the node: wave jets vanish.
-/

variable {c : Spot} {x : Hy (V 4)} {y : V 4}

structure Look (c : Spot) (y : V 4) (x : Hy (V 4)) : Prop where
  core : c.Core
  mem : y ∈ c.stage
  ne : y ≠ (c.k.fleet.node c.i).event
  near : Near (𝓝 y) x

namespace Look

variable (g : c.Look y x)
include g

lemma adj {x'} (e : c.Adj x x') : c.Look y x' :=
  ⟨g.core,g.mem,g.ne,e.near g.near⟩

lemma stage : Ev (x ∈ c.stage) := g.near.open g.core.arena g.mem

lemma diamond : Polar.diamond c.low (c.loc y) :=
  g.core.geometry.toChart_mem g.core.eight g.mem

lemma dia : Ev (Polar.diamond c.low (c.loc x)) :=
  g.stage.mono fun i ↦ g.core.geometry.toChart_mem g.core.eight i

lemma seat : c.pier.Seat c.low (c.loc x) :=
  ⟨g.core.low.hall,g.dia⟩

lemma max : y ∈ c.k.fleet.diamond c.i c.k.fleet.maxT :=
  c.cove.diamond_mono g.core.eight g.mem

lemma right : c.chart (c.loc y) = y := g.core.geometry.right_inv g.max

lemma eq : Ev (c.chart (c.loc x) = x) :=
  g.stage.mono fun i ↦ g.core.geometry.right_inv (c.cove.diamond_mono g.core.eight i)

lemma coord : Near (𝓝 (c.loc y)) (c.loc x) :=
  g.near.map_nhds (g.core.geometry.toChart_cd _ g.max).continuousAt

lemma away : Away (c.loc x) := by
  intro h
  have e := g.coord.unique h
  have r := g.right
  rw [e,chart_zero] at r
  exact g.ne r.symm

lemma rz_near : Near (𝓝 (rz (c.loc y))) (rz (c.loc x)) :=
  g.coord.map_nhds continuous_rz.continuousAt

lemma cold (k : y ∉ Far.spine c.k) : c.pier.Cold (c.loc x) := by
  rcases (rz_nonneg (c.loc y)).eq_or_lt with h|h
  · exact g.core.low.hall.cold_near_axis g.dia g.away (by rw [h]; exact g.rz_near)
  intro _ i ha
  have n := g.coord.map_nhds ((g.core.cove c.i).origin_cd (s:=i)
    g.core.eight ⟨g.diamond,h⟩).continuousAt
  have e := n.unique ((g.core.active ..).mp ha)
  have a : Active c.k c.i i (c.loc y) :=
    (Near.const _).congr (.of_forall e.symm)
  obtain ⟨_,n,o⟩ := (Chart.active_iff g.core g.core.low.range
    (.of_forall ⟨g.diamond,h⟩)).mp a
  change Ev (c.k.fleet.On _ _ _ (c.chart (c.loc y))) at o
  rw [g.right] at o
  exact k ⟨o.exists.choose_spec.lanes,(n.eq_of_const
    (o.mono fun i ↦ (g.core.geometry.on_label i).symm)).symm⟩

variable (r : y ∈ Far.rays c.k 9)
include r

lemma lane : ∃ i : Half, y ∈ c.k.lane c.i i 9 := by
  obtain ⟨i,o⟩ := g.core.geometry.on_diamond r.1 g.max
  exact ⟨i,_,o,r.2⟩

lemma rad : 0 < rz (c.loc y) := by
  obtain ⟨_,_,o,_⟩ := g.lane r
  exact rad_pos_iff.mpr (g.core.geometry.off_axis o g.max)

lemma rho_large : rho c.a (c.loc x) ≐[c.cost] 1 := by
  have l : 1 ≲[c.cost] rho c.a (c.loc x) := by
    have j := g.rz_near.ev (le_mem_nhds (half_lt_self (g.rad r)))
    refine .trans ?_ (.of_le (.of_forall (half_pos (g.rad r)).le)
      (j.mono fun i ↦ i.trans (rz_le_rho c.a _)))
    ugrow [g.rad r]
  have j : TameAt c.cost (fun _ ↦ c.a) (c.loc x) := .const (by ugrow [c.freq.a_sub])
  exact ⟨(j.rho1 (.id (diamond_bound g.dia)) l).val1,l⟩

lemma flat : Ev (frac c.a (c.loc x) ≤ 1/2) := by
  have n : frac c.a (c.loc x) ≺[c.cost] 1 := by
    unfold frac
    ugrow [c.freq.a_sub,g.rho_large r]
  have w : Ev (|frac c.a (c.loc x)| ≤ 1/2) := by ugrow [n]
  exact w.mono fun i ↦ (le_abs_self _).trans i

lemma phase_germ (u : Hy State) : ∃ i,
    Ev (c.phase c.a u =ᶠ[𝓝 x] c.cove.branch c.a u i ∧
      c.phase c.a u - c.k.fleet.phase =ᶠ[𝓝 x] u.2.1 i ∘ c.loc) := by
  obtain ⟨i,l⟩ := g.lane r
  refine ⟨i,?_⟩
  filter_upwards [g.near.ev (g.core.lane_nhds (g.core.geometry.diamond _ g.max) l),
    g.dia,g.flat r,c.pier.a_ok,g.eq] with _ l d f b e
  rw [← e] at l ⊢
  have m := g.core.low
  have a : 1/4 < aim i (sp (c.loc x)) := (m.aim_lane d l).trans' (by norm_num)
  have w := f.trans_lt (by norm_num : (1:ℝ)/2 < 7/10)
  have p := m.shell.core.phase_branch (m.shell.dia d) b.1 w a u
  refine ⟨p,?_⟩
  filter_upwards [p.trans (m.shell.core.branch_germ (m.shell.dia d) b.1 w u i),
    m.fleet_lane d l] with z h j
  change c.cove.phase c.pier.a _ _ - _ = _
  rw [h,j]
  exact add_sub_cancel_left _ _

end Look

lemma Look.loc (g : c.Look y x) : TameAt c.cost c.loc x :=
  (g.seat.hall.loc_tame g.dia).congr_point g.eq

lemma Look.zoom (g : c.Look y x) (r : y ∈ Far.rays c.k 9) :
    Center c.cost (fun z ↦ sh (rho c.a (c.loc x))⁻¹ (c.loc z)) x :=
  .of_jet ((JAt.const (c:=(rho c.a (c.loc x))⁻¹) (by ugrow [g.rho_large r])).sh1 g.loc)

lemma ray_of_spine (h : y ∈ Far.spine c.k) : y ∈ Far.rays c.k 9 :=
  ⟨h.1,by rw [h.2]; norm_num [Fleet.size]⟩

variable {u : Hy State}

namespace Photo

variable (p : c.Photo u) (g : c.Look y x)
include p g

lemma slow : SmoothJetAt c.cost (c.a^2) (c.mean u - c.k.base) x :=
  (g.loc.comp_left (p.stamp.clear _ g.dia g.away)).congr
    (.of_forall (.of_forall fun _ ↦ add_sub_cancel_left _ _))

lemma phase_est (r : y ∈ Far.rays c.k 9) :
    SmoothJetAt c.cost c.a (c.phase c.a u - c.k.fleet.phase) x := by
  obtain ⟨i,h⟩ := g.phase_germ r u
  have j : c.pier.Con (c.loc x) c.a (u.2.1 i) :=
    (p.stamp.phase i _ g.dia).mono (show c.a^2 * rho c.a (c.loc x) ≲[c.cost] c.a from
      by ugrow [g.rho_large r,c.freq.a_sub])
  apply ((g.zoom r).run j).congr
  filter_upwards [c.pier.a_ok,h] with _ b e
  exact e.2.trans (.of_forall fun z ↦ congrArg (u.2.1 i) (sh_sh_inv (rho_pos b.1 _).ne' _).symm)

lemma circular : Ev (∀ᶠ z in 𝓝 x, Far.Circular (fun θ ↦ c.wave u (z,θ))) := by
  filter_upwards [g.stage,p.stamp.circle] with _ i j
  filter_upwards [g.core.arena.mem_nhds i] with z hz
  exact j _ (g.core.geometry.toChart_mem g.core.eight hz)

lemma support (k : y ∉ Far.spine c.k) : Ev (∀ᶠ z in 𝓝 x, ∀ θ, c.wave u (z,θ) = 0) := by
  filter_upwards [g.loc.sm,p.stamp.hush _ g.dia g.away (g.cold k)] with _ i j
  exact i.continuousAt.eventually j

lemma hush (k : y ∉ Far.spine c.k) (θ : Hy ℝ) :
    Ev (c.wave u =ᶠ[𝓝 (x,θ)] 0) := by
  filter_upwards [p.support g k] with _ i
  exact (continuousAt_fst.eventually i).mono fun _ j ↦ j _

lemma amplitude (θ : Hy ℝ) : SmoothJetAt c.cost c.a (c.wave u) (x,θ) := by
  by_cases k : y ∈ Far.spine c.k
  swap; · exact JAt.zero.congr (p.hush g k θ)
  have r := ray_of_spine k
  have j : c.pier.Angle (c.loc x) θ c.a u.2.2 :=
    (p.stamp.wave _ θ g.dia).mono (show c.a / rho c.a (c.loc x) ≲[c.cost] c.a from
      by ugrow [g.rho_large r])
  have s := Center.self (x:=(x,θ)) (β:=c.cost)
  apply (((s.fst.comp (g.zoom r)).pair s.snd).run j).congr
  filter_upwards [c.pier.a_ok] with _ b
  exact .of_forall fun _ ↦ congrArg u.2.2 (Prod.ext (sh_sh_inv (rho_pos b.1 _).ne' _).symm rfl)

end Photo

abbrev symbol (c : Spot) (u : State) (φ : PhaseFn) (x : V 4) :=
  symb (Reduced.psym (c.mean u x)) (grad φ x)

/-- Entire eikonal symbol of the representation. -/
def optical (c : Spot) (b : ℝ) (u : State) :=
  c.symbol u (c.phase b u)

def field (c : Spot) (b : ℝ) (u : State) (z : V 4 × ℝ) :=
  c.equation (c.cove.cam b u (z.2 - c.phase b u z.1 / b^4)) z.1

def pole (c : Spot) (b : ℝ) (u : State) (z : V 4 × ℝ) :=
  ((b^4)⁻¹ * c.optical b u z.1) • (jFast (c.wave u) z).2.2

lemma del_eq [Reduced.ReducedAPI] {b K : ℝ} (hb : b ≠ 0) (e : b^4 = K⁻¹) {u : State}
    {x : V 4} {θ : ℝ} (m : ContDiffAt ℝ 2 (c.mean u) x)
    (p : ContDiffAt ℝ 2 (c.phase b u) x) (w : ContDiffAt ℝ 2 (c.wave u) (x,θ)) :
    ((c.rep b u).defect Reduced.qform K c.k.param).1 (x,θ) =
    (c.field b u + c.pole b u) (x,θ) := by
  have r : c.cove.cam b u (θ - c.phase b u x / b^4) =
      c.mean u + b^4 • (c.wave u ∘ turnTo (c.phase b u) (b^4) x θ) := by
    funext y
    simp only [cam,turnTo,Pi.add_apply, Pi.smul_apply, Function.comp_apply,div_eq_inv_mul,mul_sub]
    simp only [phase,sub_eq_add_neg]
    rw [add_left_comm _ θ]
  have k := pow_ne_zero 4 hb
  simp only [Next.Rep.defect,Pi.add_apply,field,equation]
  rw [← e,QForm.del_restore _ _ _ _ _ _ _ k, Reduced.qform_one,
    r,jet_modulated_turn k m p w]
  rfl

lemma Photo.symbol {z : Hy (V 4)} (p : c.Photo u) (g : c.pier.Seat c.low z)
    {φ : Hy PhaseFn} (h : TameAt c.freq.poly φ (c.chart z)) :
    TameAt c.freq.poly (c.symbol u φ) (c.chart z) :=
  symb_tame (sliceFixed (g.still p.mild).media) (g.still p.mild).warm
    (readJet reads_jCov h).fst

namespace Photo

variable (p : c.Photo u) (g : c.Look y x)
include p g

lemma optical_tame : TameAt c.freq.poly (c.optical c.a u) x :=
  (p.symbol g.seat (sliceFixed (g.seat.still p.mild).phase)).congr_point g.eq

lemma optical_small (r : y ∈ Far.rays c.k 9) :
    Mote c.freq.poly (c.optical c.a u x) := by
  obtain ⟨i,h⟩ := g.phase_germ r u
  apply (p.exact.eik i _ g.dia (g.flat r)).congr
  filter_upwards [h,g.eq] with _ h e
  change c.optical c.a u x = c.symbol u (c.cove.branch c.a u i) (c.chart (c.loc x))
  rw [e]
  exact congrArg (symb _) (grad_congr h.1)

lemma optical_fades (r : y ∈ Far.rays c.k 9) :
    Far.FadesAt c.freq (c.optical c.a u) x :=
  fades fun _ e ↦ ⟨(p.optical_tame (g.adj e)).jet,p.optical_small (g.adj e) r⟩

variable (θ : Hy ℝ)

lemma wave_tame : TameAt c.freq.poly (c.wave u) (x,θ) :=
  ((p.amplitude g θ).mono_budget c.freq.sub_le).mono c.freq.a_poly.1

lemma pole_est : c.Ethereal (c.pole c.a u) (x,θ) := by
  have j := (readJet reads_jFast (p.wave_tame g θ)).snd.snd
  have i : (c.a^4)⁻¹ ≲[c.freq.poly] 1 := by ugrow [c.freq.a_poly]
  refine ⟨(JAt.smul1 ?_ j).jet,?_⟩
  · exact JAt.mul1 (.const (by ugrow [i]))
      ((Center.self (x:=(x,θ))).fst.run (p.optical_tame g))
  by_cases k : y ∈ Far.spine c.k
  · exact ((p.optical_small g (ray_of_spine k)).scale i).smul j.val
  apply Mote.zero.congr
  filter_upwards [p.hush g k θ] with _ h
  rw [pole,jFast_congr h,jFast_zero]
  exact smul_zero _

variable [Reduced.ReducedAPI]

lemma field_est : c.Ethereal (c.field c.a u) (x,θ) := by
  refine Ethereal.congr_point (x:=(c.pier.seat (c.loc x),θ)) ?_ (g.eq.mono fun i ↦ Prod.ext i rfl)
  refine ⟨?_,g.seat.accurate _ p.mild p.exact⟩
  let z : Hy (V 4 × ℝ) := (c.pier.seat (c.loc x),θ)
  have h : c.pier.Sitting c.low (c.loc x) z (fun _ ↦ u) := ⟨g.seat,.const p.mild⟩
  have b := Center.self (β:=c.freq.poly) (x:=@z)
  have o : Center c.freq.poly (fun w ↦ w.2 - c.phase c.a u w.1 / c.a^4) z := by
    simp only [sub_eq_add_neg]
    exact b.snd.add (.of_jet ((b.pair b.fst).run h.rotation).neg)
  exact ((b.pair b.fst).run (h.equation o)).jet

lemma del :
    c.Ethereal ((c.rep c.a u).defect Reduced.qform c.freq.K c.k.param).1 (x,θ) := by
  have s := g.seat.still p.mild
  have e : Ev (((c.rep c.a u).defect Reduced.qform c.freq.K c.k.param).1 =ᶠ[𝓝 (x,θ)]
      c.field c.a u + c.pole c.a u) := by
    filter_upwards [((sliceFixed s.media).congr_point g.eq).sm,
      ((sliceFixed s.phase).congr_point g.eq).sm,
      (p.wave_tame g θ).sm,c.pier.a_ok,c.freq.a_pow] with _ a b w i k
    have near : Tendsto Prod.fst (𝓝 (x,θ)) (𝓝 x) := continuousAt_fst
    filter_upwards [near.eventually ((a.of_le (m:=2) (by decide)).eventually (by decide)),
      near.eventually ((b.of_le (m:=2) (by decide)).eventually (by decide)),
      (w.of_le (m:=2) (by decide)).eventually (by decide)]
      with z m φ w using del_eq i.1 k m φ w
  have j := p.field_est g θ
  have k := p.pole_est g θ
  exact ⟨(j.1.add k.1).congr e,(j.2.add k.2).congr (e.mono fun i ↦ i.eq_of_nhds)⟩

end Photo

lemma eval_eq {K b : ℝ} (e : b^4 = K⁻¹) (u : State) :
    c.phys b u - (c.rep b u).eval K = 0 := by
  refine sub_eq_zero.mpr (funext fun x ↦ ?_)
  rw [Next.Rep.eval,← e]
  rw [phys,Cove.phys,div_eq_inv_mul]
  rfl

lemma eval_fade :
    Far.FadesAt c.freq (c.phys c.a u - (c.rep c.a u).eval c.freq.K) x := by
  refine fades fun z _ ↦ ?_
  have e : Ev (c.phys c.a u - (c.rep c.a u).eval c.freq.K =ᶠ[𝓝 z] 0) :=
    c.freq.a_pow.mono fun i ↦ EventuallyEq.of_eq (eval_eq i u)
  exact ⟨AllJetAt.zero.congr e,Mote.zero.congr (e.mono fun i ↦ i.eq_of_nhds)⟩

theorem Photo.regular [Reduced.ReducedAPI] (p : c.Photo u) (hy : y ∈ c.region)
    (hne : y ≠ (c.k.fleet.node c.i).event) :
    Far.Regular c.k Reduced.qform c.k.param (c.phys c.a u) (c.rep c.a u) y := by
  intro x hx
  have g : c.Look y x := ⟨p.core,p.core.stretch hy,hne,hx⟩
  exact {
    slow := (p.slow g).jet
    phase r := (p.phase_est g r).jet
    amp θ := (p.amplitude g θ).jet
    circular := p.circular g
    support := p.support g
    del _ := fades fun _ e ↦ p.del (g.adj e.fst) _
    eik := p.optical_fades g
    eval := eval_fade }

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot
