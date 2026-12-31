module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPolarLocalExposure
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot

/-!
# Interior cell: bookkeeping and radar

Implementation of `Staff` with laws for mixing and saturation in both the nonlinear and
linear families. Then overlap geometry and interface with edge readings.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Reef Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Stab.Port SmoothBranching.Stab.Port

namespace Quick

@[reducible] scoped instance (priority := 1002) : AddCommGroup State := by infer_instance
@[reducible] scoped instance (priority := 1002) : AddCommMonoid State := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ State := by infer_instance

end Quick

open scoped Quick

abbrev pier (c : Spot) := c.k.pier c.i
abbrev low (c : Spot) := c.k.low

variable {c : Spot} {d e : ℝ}

structure Room (c : Spot) (d : ℝ) : Prop where
  core : c.Core
  range : c.Range d

lemma Room.hall (g : c.Room d) : c.pier.Hall d :=
  ⟨g.core.pier _,g.range⟩

lemma Room.shell (g : c.Room d) : c.cove.Shell d :=
  ⟨g.core.cove _,g.range⟩

structure Tighten (c : Spot) (d e : ℝ) : Prop where
  outer : c.Room d
  inner : c.Room e
  lt : e < d

lemma Tighten.pier (g : c.Tighten d e) : c.pier.Tighten d e :=
  ⟨g.outer.hall,g.inner.range,g.lt⟩

lemma Tighten.trans (g : c.Tighten d e) {f} (h : c.Tighten e f) : c.Tighten d f :=
  ⟨g.outer,h.inner,h.lt.trans g.lt⟩

lemma Tighten.split (g : c.Tighten d e) : ∃ f, c.Tighten d f ∧ c.Tighten f e := by
  obtain ⟨f,a,b⟩ := exists_between g.lt
  have r : c.Room f :=
    ⟨g.outer.core,g.inner.range.1.trans a.le,b.trans g.outer.range.2⟩
  exact ⟨f,⟨g.outer,r,b⟩,r,g.inner,a⟩

lemma Room.widen (g : c.Room d) : ∃ f, c.Tighten f d := by
  obtain ⟨f,a,b⟩ := exists_between g.range.2
  exact ⟨f,⟨g.core,g.range.1.trans a.le,b⟩,g,a⟩

namespace Core

variable (g : c.Core)
include g

lemma pos : 0 < c.k.fleet.L := (g.pier c.i).L_pos

lemma low : c.Room c.low := ⟨g,le_rfl,by dsimp [Spot.low,Key.low]; linarith [g.pos]⟩

lemma middle : c.Tighten c.k.middle c.low := by
  have h : 8*c.k.fleet.L < 12*c.k.fleet.L := by linarith [g.pos]
  exact ⟨⟨g,h.le,by unfold Key.middle; linarith [g.pos]⟩,g.low,h⟩

lemma tighten (t : c.k.Tighten d e) : c.Tighten d e :=
  ⟨⟨g,t.large⟩,⟨g,t.small⟩,t.lt⟩

end Core

/-! ## The interior cell -/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev StoryFam (P : Type) := HistFam P State
abbrev StateFam (P : Type) := Hy (P → State)

def Rate (c : Spot) (A : Hy DomeAmp) (α : P →L[ℝ] ℝ)
    (n : ℕ) (s : StateFam P) : Prop :=
  ∀ t : Hy P, Limited t →
    c.pier.Joint c.low t s ∧
    c.pier.Stamp c.low 2 (s t) ∧
    c.pier.Glint c.low (c.cove.dawn (α t • A)) (s t) ∧
    c.pier.Focus c.low n (c.cove.error c.a (s t))

def Close (c : Spot) (n : ℕ) (s u : StateFam P) : Prop :=
  ∀ t : Hy P, Limited t → c.pier.Mark c.low n n n (u t - s t)

def LRate (c : Spot) (r : Role) (n : ℕ) (u v : Hy State) : Prop :=
  c.pier.Stamp c.low (rating r.kind) v ∧
    c.pier.Focus c.low n (c.cove.dError r.force c.a u v)

def Ready (c : Spot) (A : Hy DomeAmp) (r : Role) (n : ℕ) (s : Stage) (d : ℝ)
    (bg H : Hy Story) : Prop :=
  2 ≤ n → c.pier.Run d r.kind n s (r.gain • A) r.force bg H

@[instance_reducible] def staff : Staff where
  prepare c A α :=
    { view := c.project
      Ready := c.Ready A
      Shift := fun n d ↦ c.pier.Shift d n
      NRate := c.Rate A α
      Close := c.Close
      LRate := c.LRate }

attribute [local instance] staff

abbrev sheet (c : Spot) (A : Hy DomeAmp) (α : P →L[ℝ] ℝ) (nl : Hy P → Role) :=
  (c.cell A α).sheet nl

variable {A : Hy DomeAmp} {α : P →L[ℝ] ℝ} {nl : Hy P → Role}
  {t : Hy P} {r : Role} {n : ℕ} {bg H : Hy Story}
  {δ w : Hy ℝ} {D : Hy Control.Device}

/-! ## Calibration -/

lemma Supply.rune (s : c.Supply δ w D A) (hd : c.Range d) :
    c.pier.Rune c.freq.slim d A where
  tame := s.seed.tame hd
  screen i := s.seed.screen i hd
  profile := (s.seed.links hd).mono fun l t ht ↦ (l t ht).profile
  pure i := s.seed.pure i hd

lemma Supply.gained (s : c.Supply δ w D A) (hd : c.Range d) {b : Hy ℝ} (hb : b ≲ 1) :
    c.pier.Rune c.cost d (b • A) :=
  ((s.rune hd).smul (c.freq.slim.of_bound hb)).transfer (.refl _) c.freq.slim_le le_rfl
    (.of_forall rfl)

lemma knob (α : P →L[ℝ] ℝ) (l : Limited t) : α t ≲ 1 := by
  exact Budget.bound_base.mp ((JAt.id (s:=True) (x:=@t) (Budget.base.of_bound l)).map α).val1

lemma Tune.level (u : Tune α nl) (l : Limited t) : (nl t).gain ≲ 1 :=
  (knob α l).congr ((u.gain _).mono Eq.symm) (.of_forall rfl)

lemma Solo.level (u : c.Solo α t r) : r.gain ≲ 1 :=
  (knob α u.limited).congr (u.gain.mono Eq.symm) (.of_forall rfl)

lemma Solo.fee (u : c.Solo α t r) (g : c.Room d) : c.pier.Force d r.force := by
  intro z hz
  have h := g.hall.chart_jet hz
  exact (h.mono_budget (Budget.base_le _)).comp_left
    ⟨u.bound _ (Budget.bound_base.mp h.val),fun _ ↦ u.smooth.mono fun i ↦ i.contDiffAt⟩

lemma built_congr {a b : Hy DomeAmp} (e : Ev (a = b)) (h : c.pier.Built d n a H) :
    c.pier.Built d n b H :=
  Pier.Run.transfer h (.refl _) le_rfl e (by simp) (by simp) (.of_forall rfl)

lemma Tune.good (u : Tune α nl) :
    (c.sheet A α nl).Good n d t H ↔
    (2 ≤ n → c.pier.Built d n (α t • A) H) := by
  change (2 ≤ n → c.pier.Run d (nl t).kind n .a _ _ _ _) ↔ _
  rw [u.nonlinear]
  have e : Ev ((nl t).gain • A = α t • A) := (u.gain t).mono fun j ↦ by rw [j]
  exact ⟨fun h hn ↦ built_congr e (h hn).built,
    fun h hn ↦ (built_congr (e.mono Eq.symm) (h hn)).run⟩

lemma Solo.built (v : c.Solo α t r) (u : Tune α nl) (hn : 2 ≤ n)
    (h : (c.sheet A α nl).Good n d t H) :
    c.pier.Built d n (r.gain • A) H :=
  built_congr (v.gain.mono fun j ↦ by rw [j]) (u.good.mp h hn)

/-! ## Evaluated conditions are countable intersections -/

omit [NormedSpace ℝ P] in
private lemma unlimited : Plateau (fun t : Hy P => ¬Limited t) := by
  refine ⟨fun n t => ¬ ‖t‖ ≤ n,fun t => ?_⟩
  simp only [Limited,Bound,abs_norm,abs_one,mul_one,ev_not, ← not_exists]
  apply not_congr
  constructor
  · rintro ⟨c,_,hc⟩
    obtain ⟨n,e⟩ := exists_nat_gt c
    exact ⟨n,hc.mono fun i ↦ i.trans e.le⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by positivity,h.mono fun i ↦ i.trans (by linarith)⟩

lemma stamp_pl {p : Pier} : Plateau (p.Stamp d n) :=
  Pier.Stamp.plateau p.ω p.L d n (fun _ ↦ p.c) (fun _ ↦ p.spread) id

lemma focus_pl {p : Pier} : Plateau (p.Focus d n) :=
  Pier.Focus.plateau p.ω p.L d n (fun _ ↦ p.c) (fun _ ↦ p.spread) id

lemma glint_pl {p : Pier} : Plateau (fun z : Hy (WaveFn × State) ↦ p.Glint d z.1 z.2) :=
  Pier.Glint.plateau p.ω p.L d (fun _ ↦ p.c) (fun _ ↦ p.spread) Prod.fst Prod.snd

lemma rate_plateau : Plateau (c.Rate A α n) := by
  unfold Rate
  refine .all (.imp (unlimited.pull Prod.snd) (.and ?_ (.and ?_ (.and ?_ ?_))))
  · exact (Pier.Joint.plateau ..).pull Prod.swap
  · exact stamp_pl.pull (fun z : (P → State) × P ↦ z.1 z.2)
  · exact glint_pl.pull (fun z : (P → State) × P ↦ (c.cove.dawn (α z.2 • A),z.1 z.2))
  · exact focus_pl.pull (fun z : (P → State) × P ↦ c.cove.error c.a (z.1 z.2))

lemma lrate_plateau : Plateau (fun z : Hy (State × State) ↦ c.LRate r n z.1 z.2) := by
  unfold LRate
  refine .and (stamp_pl.pull Prod.snd) ?_
  exact focus_pl.pull (fun z : State × State ↦ c.cove.dError r.force c.a z.1 z.2)

section

omit [NormedSpace ℝ P]
lemma close_plateau (s : StateFam P) : Plateau (c.Close n s) := by
  unfold Close
  refine .all (.imp (unlimited.pull Prod.snd) ?_)
  exact (Pier.Mark.plateau ..).pull (fun z : (P → State) × P ↦ z.1 z.2 - s z.2)

lemma close_equivalent : Equivalence (c.Close (P:=P) n) where
  refl _ _ _ := Pier.Mark.zero.congr (.of_forall (by intro; rw [sub_self]))
  symm h t l := (h t l).neg.congr (.of_forall (by intro; rw [neg_sub]))
  trans h g t l :=
    ((g t l).add (h t l)).congr (.of_forall (by intro; rw [sub_add_sub_cancel]))

end

/-! ## Laws for linear responses -/

lemma start_two {k : Kind} (hk : k ≠ .nonlinear) : 2 ≤ k.start := by
  cases k <;> simp_all [Kind.start]

lemma start_four (k : Kind) : k.start ≤ 4 := by cases k <;> decide

variable [Reduced.ReducedAPI]

lemma lrate_stable (g : c.Core) {u w v : Hy State} (hu : c.pier.Mild c.low u)
    (h : ∀ n, c.pier.Mark c.low n n n (w-u))
    (k : ∀ n, c.LRate r n u v) (n : ℕ) :
    c.LRate r n w v :=
  ⟨(k n).1,Pier.exact_iff.mp (Pier.beside g.low.hall hu (k n).1.mild h
    (Pier.exact_iff.mpr fun i ↦ (k i).2)) n⟩

variable [Spindle] [Loom]

lemma lrate_eval (g : c.Core) (hk : r.kind ≠ .nonlinear) {m}
    (h : c.pier.Run c.low r.kind n .a A r.force bg H) (hm : m ≤ n) :
    c.LRate r m (bg c.a) (H c.a) := by
  have z := (h.focus g.low.hall).down hm
  simp only [Cove.active,ite_eq_right hk] at z
  exact ⟨Loom.stamp g.low.hall h.fit,z⟩

variable [FiniteDimensional ℝ P]

lemma thread_laws (g : c.Core) (u : Tune α nl) (v : c.Solo α t r) :
    ((c.cell A α).thread r).Laws (c.sheet A α nl) c.k r.kind.start t where
  initial hd h hn := (v.built u (by omega) h).linear (v.fee ⟨g,hd⟩) hn
    (start_four _) v.kind (by intro e; rw [e]; exact le_rfl)
  eval _ hn hk _ h := lrate_eval g v.kind (h (by omega)) hk
  plateau_rate _ := lrate_plateau
  stable s _ h k := lrate_stable g (s.rate 0 t v.limited).2.1.mild (fun n ↦ h n t v.limited) k

/-! ## Laws for the nonlinear family -/

section

omit [Reduced.ReducedAPI] [Spindle] [Loom]

lemma grid_joint {s : StateFam P} {g : Grid P} (hs : Ev (g.Reps s))
    (h : ∀ i, c.pier.Mild d (s (g.node i))) (l : Limited t) :
    c.pier.Joint d t s := by
  obtain ⟨x,hx⟩ := Pier.limit_point l
  have k (I : Finset g.Idx) :
      c.pier.Joint d t (fun y ↦ ∑ i ∈ I, g.wt i y • s (g.node i)) := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Pier.Joint.zero
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      have w : TameAt c.cost (g.wt i) t :=
        .of_near (.of_forall fun _ ↦ (g.wt_smooth _).contDiffAt) hx
      exact ((Pier.Joint.const (h i)).scale w).add ih
  have pl : Plateau (c.pier.Joint d t) := (Pier.Joint.plateau ..).pull (Prod.mk t)
  exact (pl.ev_congr (hs.mono fun i ↦ funext i)).mp (k .univ)

lemma clean_shift {u : StoryFam P} {g : Grid P} (v : Tune α nl) (hn : 1 ≤ n)
    (h : (c.sheet A α nl).Clean n d g u) (hx : n = 1 → Ev (u = 0))
    (l : Limited t) : c.pier.Shift d 1 (u t) := by
  rcases hn.eq_or_lt with e|e
  · exact Pier.Shift.zero.congr ((hx e.symm).mono fun i ↦ by rw [i]; rfl)
  · exact (v.good.mp (h.good t l) e).fit.first

end

lemma rate_eval {u : StoryFam P} {g : Grid P} (h : c.Core) (v : Tune α nl)
    (hn : 2 ≤ n) {m} (hm : m ≤ n) (k : (c.sheet A α nl).Clean n c.low g u) :
    c.Rate A α m (c.k.evalFam u) := by
  intro t l
  have r := h.low.hall
  have j := v.good.mp (k.good t l) hn
  refine ⟨?_,Loom.stamp r j.fit,Loom.glint r j,(j.focus r).down hm⟩
  refine grid_joint (k.reps.mono fun i ↦ i.apply _) (fun i ↦ ?_) l
  exact (Loom.stamp r (v.good.mp (k.good _ (.const _)) hn).fit).mild

lemma sheet_laws (s : c.Supply δ w D A) (v : Tune α nl) :
    (c.sheet A α nl).Laws c.k where
  origin _ hd := v.good.mpr fun hn ↦ by
    simp only [map_zero,zero_smul]
    exact .zero (Room.hall ⟨s.core,hd⟩) hn
  initial _ _ hn := by omega
  restrict _ _ g h hn := (h hn).mono g.lt.le
  lower hm hn _ _ h := v.good.mpr fun _ ↦ (v.good.mp h (by omega)).down hm hn
  zero _ _ := Pier.Shift.zero
  add _ _ := Pier.Shift.add
  shrink _ g h := Pier.Shift.mono h g.lt.le
  mix := by
    intro n d g G x y hn hd nx c₀ hx ry hy hs t l
    have h : c.pier.Hall d := Room.hall ⟨s.core,hd⟩
    have e : Ev (G.mix (fun i ↦ α (G.node i) • A) t = α t • A) :=
      .of_forall ((Grid.Reps.id (g:=G)).map (α.toLinearMap.smulRight _) _)
    obtain ⟨b,k⟩ := Pier.Built.mix h hn nx c₀.reps
      (fun _ ↦ clean_shift v hn c₀ hx (.const _)) ry
      (fun i ↦ v.good.mp (hy i) (by omega)) hs l e (s.gained hd (knob α l))
    exact ⟨v.good.mpr fun _ ↦ b,k⟩
  eval hn := rate_eval s.core v (by omega)
  close {_ n _ _ x y} _ hk _ _ _ h t l := by
    have r : c.pier.Mark c.low n n n ((y t - x t) c.a) := Pier.mark (h t l)
    exact r.down hk
  equivalence _ := close_equivalent
  plateau_rate _ := rate_plateau
  plateau_close _ := close_plateau

end

open Reef.Cove hiding diamond

variable {d' : ℝ} {z : V 4} {u v : State}

/-! ## Radar

On the overlap, off the phase aperture even the wave jet vanishes.
Here we identify the edge readings, for both ordinary and variational
stories. In particular this applies right on the axis (away
from the focus since we are on the overlap).
-/

abbrev Lane (c : Spot) (z : V 4) (i : Half) :=
  c.chart z ∈ c.k.lane c.i i 10

abbrev OpenLane (c : Spot) (z : V 4) :=
  ∃ i, c.Lane z i

abbrev Verge (c : Spot) (d : ℝ) (z : V 4) :=
  Polar.diamond d z ∧ c.chart z ∈ c.k.fleet.exterior

lemma at_verge {x : V 4} (hx : x ∈ c.k.overlap c.i d) :
    ∃ z, c.Verge d z ∧ c.chart z = x := by
  obtain ⟨⟨z,hz,rfl⟩,h⟩ := hx
  exact ⟨z,⟨hz,h⟩,rfl⟩

lemma Verge.mono (hz : c.Verge d z) (hd : d ≤ d') : c.Verge d' z := ⟨hz.1.mono hd,hz.2⟩

lemma Verge.overlap (hz : c.Verge d z) : c.chart z ∈ c.k.overlap c.i d :=
  ⟨⟨_,hz.1,rfl⟩,hz.2⟩

variable {i : Half}

namespace Room

variable (g : c.Room d)
include g

lemma left (hz : Polar.diamond d z) : c.loc (c.chart z) = z := g.shell.left hz

lemma zone (hz : Polar.diamond d z) : c.chart z ∈ c.k.zone :=
  g.core.geometry.diamond _ ⟨_,g.shell.dia hz,rfl⟩

lemma verge_away {z : Hy (V 4)} (hz : Ev (c.Verge d z)) : Away z := by
  intro hn
  have ht : Ev (|z 0| ≤ c.k.fleet.L) :=
    ((hn.apply 0).map_nhds continuous_abs.continuousAt).ev
      (ge_mem_nhds (by simpa using g.core.geometry.L_pos))
  have hr : Ev (rz z ≤ 2*c.k.fleet.L) :=
    (hn.map_nhds continuous_rz.continuousAt).ev
      (ge_mem_nhds (by simpa [rz] using g.core.geometry.L_pos))
  exact ev_const.mp (by
    filter_upwards [hz, ht, hr] with j a t r
    apply a.2 c.i 0
    rw [Fleet.step_zero, sub_zero]
    exact ⟨_,⟨t,r⟩,rfl⟩)

lemma lane_active {z : Hy (V 4)} (hz : Ev (punct d z)) (ha : c.pier.Active i z) :
    Ev (c.Lane z i) := by
  obtain ⟨l, n, o⟩ := (Chart.active_iff g.core g.range hz).mp ((g.core.active _ _ _).mp ha)
  have e : Ev (c.k.fleet.size l < 10) :=
    (n.map_nhds (c.k.fleet.cd_size (m := ∞)).continuous.continuousAt).ev
      (gt_mem_nhds (by norm_num [Fleet.size]))
  exact (o.and e).mono fun a => ⟨_,a⟩

lemma nonlane {z : Hy (V 4)} (hz : Ev (Polar.diamond d z)) (off : Ev (¬ c.OpenLane z)) : c.pier.Cold z :=
  fun hp i ha => ev_const.mp ((off.and (g.lane_active (hz.and hp) ha)).mono
    fun a => a.1 ⟨i,a.2⟩)

variable {w : ℝ}

lemma punct_lane (hz : Polar.diamond d z) (l : c.chart z ∈ c.k.lane c.i i w) : punct d z := by
  have h := g.core.geometry.off_axis l.choose_spec.1 ⟨_,g.shell.dia hz,rfl⟩
  change sp (c.loc (c.chart z)) ≠ 0 at h
  rw [g.left hz] at h
  exact ⟨hz,rad_pos_iff.mpr h⟩

lemma aim_lane (hz : Polar.diamond d z) (l : c.chart z ∈ c.k.lane c.i i w) :
    0.98 < aim i (sp z) :=
  Chart.on_north g.core g.range (g.punct_lane hz l) l.choose_spec.1

lemma verge_wide (hz : c.Verge d z) (l : c.chart z ∈ c.k.lane c.i i w) :
    c.k.fleet.L / 2 < rz z :=
  g.core.geometry.overlap_rad (g.shell.dia hz.1) l.choose_spec.1 hz.2

lemma fleet_lane (hz : Polar.diamond d z) (l : c.chart z ∈ c.k.lane c.i i w) :
    c.k.fleet.phase =ᶠ[𝓝 (c.chart z)] c.k.fleet.φ c.i i := by
  have e := (g.core.geometry.diamond_open c.i le_rfl).mem_nhds
    (show c.chart z ∈ c.k.fleet.diamond c.i c.cove.maxT from ⟨_,g.shell.dia hz,rfl⟩)
  filter_upwards [g.core.lane_nhds (g.zone hz) l, e] with _ h k
  exact g.core.geometry.phase_eq h.choose_spec.1 k

lemma select_lane {x} (l : x ∈ c.k.lane c.i i 10) : c.select x = i := by
  cases i with
  | out => exact ite_eq_left l
  | back => exact ite_eq_right fun k => Half.noConfusion (g.core.unique_side l k)

lemma project_lane (hz : Polar.diamond d z) (l : c.Lane z i) :
    (c.project u).2.1 =ᶠ[𝓝 (c.chart z)] c.cove.fork i u := by
  filter_upwards [g.core.lane_nhds (g.zone hz) l] with x k
  change u.2.1 (c.select x) _ = _
  rw [g.select_lane k]
  rfl

lemma cap_lane (hz : Polar.diamond d z) (l : c.Lane z i) : cap i (sp z) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [g.aim_lane hz l])

lemma verge_rad {z : Hy (V 4)} (hz : Ev (c.Verge d z ∧ c.OpenLane z)) : Away (rz z) := by
  intro hn
  have hr : Ev (rz z ≤ c.k.fleet.L/2) :=
    hn.ev (ge_mem_nhds (by linarith [g.core.pos]))
  exact ev_const.mp ((hz.and hr).mono fun ⟨⟨h,_,l⟩,r⟩ ↦ (g.verge_wide h l).not_ge r)

end Room

/-- History projected on the edge. -/
def border (c : Spot) (H : Story) : ℝ → View := fun b ↦ c.project (H b)

lemma key_face (h : ∀ z, c.Verge d z →
      u.1 z = v.1 z ∧
      (∀ θ, u.2.2 (z,θ) = v.2.2 (z,θ)) ∧
      (c.OpenLane z → ∀ i, u.2.1 i z = v.2.1 i z))
    (g : c.Room d) : c.k.Face c.i d (c.project u) (c.project v) where
  mean x hx := by
    obtain ⟨z,hz,rfl⟩ := at_verge hx
    change u.1 (c.loc _) = v.1 (c.loc _)
    rw [g.left hz.1]
    exact (h z hz).1
  phase x hx := by
    obtain ⟨z,hz,rfl⟩ := at_verge hx.1
    change u.2.1 _ (c.loc _) = v.2.1 _ (c.loc _)
    rw [g.left hz.1]
    exact (h z hz).2.2 hx.2 _
  wave := by
    rintro ⟨x,θ⟩ hx
    obtain ⟨z,hz,e⟩ := at_verge hx
    change _ = x at e
    subst x
    change u.2.2 (c.loc _,_) = v.2.2 (c.loc _,_)
    rw [g.left hz.1]
    exact (h z hz).2.1 θ

variable {bg H K : Hy Story}

lemma Room.seen (g : c.Room d) (s : c.pier.Seen d H K) :
    c.k.Seen c.i d (c.border H) (c.border K) := by
  refine ev_forall.mpr fun b ↦ ev_imp.mpr fun hb ↦ ?_
  have ok : Ev (bOK c.a b) := (hb.and c.pier.a_ok).mono fun ⟨h,q⟩ ↦
    ⟨h.1,h.2.trans ((le_abs_self _).trans q.2)⟩
  apply Filter.Eventually.mono _ (fun _ h ↦ key_face h g)
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
  have hd := hz.mono fun j ↦ j.1
  have a := g.verge_away hz
  refine ((s.mean z hd a).and ok).mono (fun x ↦ x.1 _ x.2) |>.and ?_
  refine ((s.wave z hd a).and ok).mono (fun x ↦ x.1 _ x.2) |>.and ?_
  exact ev_imp.mpr fun l ↦
    ((s.phase z hd (g.verge_rad (hz.and l))).and ok).mono fun x ↦ x.1 _ x.2

def Dial (c : Spot) (z : V 4) : Option Half → Prop
  | none => ¬ c.OpenLane z
  | some i => c.Lane z i

lemma dial (c : Spot) (z : Hy (V 4)) : ∃ a, Ev (c.Dial z a) := by
  by_cases h : ∃ i, Ev (c.Lane z i)
  · obtain ⟨i,h⟩ := h; exact ⟨some i,h⟩
  · exact ⟨none,(eventually_all.mpr (fun i ↦ ev_not.mpr (not_exists.mp h i))).mono
      fun _ k ↦ not_exists.mpr k⟩

namespace Room

variable {a : Option Half} (g : c.Room d)
include g

lemma ear {z : Hy (V 4)} (hd : Ev (Polar.diamond d z)) (l : Ev (c.Dial z a)) :
    c.pier.Ear z a := by
  cases a with
  | none => exact g.nonlane hd l
  | some i =>
    exact (hd.and l).mono fun ⟨hd,l⟩ ↦
      ⟨(g.punct_lane hd l).2,le_of_lt (lt_trans (by norm_num) (g.aim_lane hd l))⟩

lemma dial_of_lane (l : c.Dial z a) (h : c.Lane z i) : a = some i := by
  cases a
  · exact (l ⟨_,h⟩).elim
  · exact congrArg some (g.core.unique_side l h)

/-! ### Reading formulas -/

variable (hz : c.Verge d z)
include hz

lemma full_lane (l : c.Lane z i) (u) :
    (c.k.full (c.project u)).2.1 =ᶠ[𝓝 (c.chart z)] c.cove.φ i + c.cove.fork i u :=
  (g.fleet_lane hz.1 l).add (g.project_lane hz.1 l)

lemma phase_jet (l : c.Lane z i) (u) :
    Key.phaseJet (c.k.full (c.project u)) (c.chart z) = c.cove.ping z i u :=
  Prod.ext rfl (grad_congr (g.full_lane hz l u))

lemma phase_jetD (l : c.Lane z i) (u) :
    Key.phaseJet (c.project u) (c.chart z) = c.cove.dPing z i u :=
  Prod.ext rfl (grad_congr (g.project_lane hz.1 l))

lemma scope (l : c.Dial z a) (u b θ) :
    c.k.waveArgs c.i d (b^4) (c.k.param (c.chart z))
      (c.k.full (c.project u)) (c.chart z, θ) = c.cove.scope z a b θ u := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  cases a
  · exact ite_eq_right fun h ↦ l h.2
  · exact (ite_eq_left ⟨hz.overlap,_,l⟩).trans (jCov_congr (g.full_lane hz l u))

lemma dScope (l : c.Dial z a) (u θ) :
    c.k.waveArgs c.i d 0 0 (c.project u) (c.chart z, θ) = c.cove.dScope z a θ u := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  cases a
  · exact ite_eq_right fun h ↦ l h.2
  · exact (ite_eq_left ⟨hz.overlap,_,l⟩).trans (jCov_congr (g.project_lane hz.1 l))

section

variable {k : Kind} {f : MeanFn} {X Y : Story}
  (l : c.Dial z a) (w : c.cove.Watch z a f (canvas k X Y) Y)
include l w

lemma phase_defect (h : c.Lane z i) :
    (fun b ↦ (c.cove.active k f X Y b).1 i z) =ᶠ[𝓝[≠] 0]
      fun b ↦ c.k.phaseDefect k (c.border X b) (c.border Y b) (c.chart z) := by
  simp only [Key.phaseDefect,border,g.phase_jet hz h,g.phase_jetD hz h]
  by_cases e : k = .nonlinear
  · subst k; exact w.phase _ (g.dial_of_lane l h)
  · simp only [canvas, ite_eq_right e] at w
    simp only [Cove.active, ite_eq_right e]
    exact w.phaseD _ (g.dial_of_lane l h)

lemma wave_defect (θ) :
    (fun b ↦ (c.cove.active k f X Y b).2 (z,θ)) =ᶠ[𝓝[≠] 0]
      fun b ↦ c.k.waveDefect c.i d k f b (c.border X b) (c.border Y b) (c.chart z, θ) := by
  simp only [Key.waveDefect,border,g.scope hz l,g.dScope hz l]
  by_cases e : k = .nonlinear
  · subst k; exact w.wave θ
  · simp only [canvas, ite_eq_right e] at w
    simp only [Cove.active, ite_eq_right e]
    exact w.waveD θ

end
end Room

/-- Edge readings of one sample of the outer bill. -/
structure Reading (c : Spot) (z : V 4) (R : Res) (v : View) : Prop where
  mean : v.1 (c.chart z) = charge R z
  phase (i : Half) : c.Lane z i → v.2.1 (c.chart z) = R.1 i z
  wave (i : Half) : c.Lane z i → ∀ θ, v.2.2 (c.chart z, θ) = wobble i R (z, θ)

def Read (c : Spot) (d : ℝ) (R : Res) (v : View) :=
  ∀ z, c.Verge d z → c.Reading z R v

lemma Room.reading {k : Kind} {f : MeanFn} {X Y : Story} {S : ℝ → Res}
    {n} {a : Option Half}
    (g : c.Room d) (de : d ≤ e) (hz : c.Verge d z) (l : c.Dial z a)
    (w : c.cove.Watch z a f (canvas k X Y) Y)
    (im : Image e .ext n (c.cove.active k f X Y) S)
    (wt : ∀ θ, Trace n (fun b ↦ (c.cove.active k f X Y b).2 (z, θ)) (fun ℓ ↦ (S ℓ).2 (z, θ)))
    (ℓ : ℝ) :
    c.Reading z (S ℓ) (c.k.reading c.i d k f n (c.border X) (c.border Y) ℓ) := by
  obtain ⟨m,u⟩ := Key.reading_wave (c:=fun t θ ↦ (S t).2 (z,θ)) hz.overlap
    (fun θ ↦ (wt θ).congr (g.wave_defect hz l w θ)) ℓ
  refine ⟨m,?_,?_⟩
  · intro i h
    exact Key.reading_phase ⟨hz.overlap,_,h⟩
      ((im.eik i z ((g.punct_lane hz.1 h).mono de)).congr (g.phase_defect hz l w h)) ℓ f
  · intro i h θ
    rw [wobble,g.cap_lane hz.1 h,one_smul]
    exact u θ

lemma radar [Reduced.ReducedAPI] {r : Role} {n s A S}
    (g : c.Tighten d e) (h : c.pier.Trial d r.kind r.force bg H)
    (b : c.pier.Bill d r.kind n s A r.force bg H S) (ℓ : ℝ) :
    Ev (c.Read e (S ℓ) (c.k.radar c.i e r n (c.border bg) (c.border H) ℓ)) := by
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
  obtain ⟨a,l⟩ := dial c z
  have hd := hz.mono fun j ↦ j.1.mono g.lt.le
  have aw := g.inner.verge_away hz
  have w := (g.outer.ear hd l).watch g.outer.hall h.canvas_fit h.fit.reg hd aw
  filter_upwards [hz,l,w,b.image,b.wave z hd aw] with j hz l w im wt
  exact g.inner.reading g.lt.le hz l (w _) im wt ℓ

/-! ### Physical edge -/

lemma Supported.line {x y : View} (h : c.Supported x) (k : c.Supported y) (t : ℝ) :
    c.Supported (x+t•y) := by
  intro z hz o θ
  change x.2.2 _ + t • y.2.2 _ = 0
  rw [h _ hz o,k _ hz o,smul_zero,zero_add]

namespace Core

variable (g : c.Core)
include g

lemma support {m} {u : Hy State} (h : c.pier.Stamp c.low m u) :
    Ev (c.Supported (c.project u)) := by
  have e : Ev (∀ z, c.Verge c.low z → ¬ c.OpenLane z → ∀ θ, u.2.2 (z,θ) = 0) := by
    refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ev_imp.mpr fun o ↦ ?_
    have hd := hz.mono fun j ↦ j.1
    exact (h.hush z hd (g.low.verge_away hz) (g.low.nonlane hd o)).mono fun j ↦ j.self_of_nhds
  filter_upwards [e] with j k x hx o θ
  obtain ⟨z,hz,rfl⟩ := at_verge hx
  change u.2.2 (c.loc _,_) = 0
  rw [g.low.left hz.1]
  exact k z hz (fun l ↦ o ⟨hx,l⟩) θ

lemma phase_edge :
    Ev (∀ x ∈ c.k.aperture c.i c.low, ∀ u, c.phase c.a u x = (c.k.full (c.project u)).2.1 x) := by
  have k : Ev (c.a^4 < c.k.fleet.L/8) :=
    (c.pier.a_near.map_nhds (continuousAt_id.pow 4)).ev
      (gt_mem_nhds (by simpa using div_pos g.pos (by norm_num : (0:ℝ) < 8)))
  filter_upwards [k,c.pier.a_ok] with j k h x hx u
  obtain ⟨z,hz,rfl⟩ := at_verge hx.1
  obtain ⟨i,l⟩ := hx.2
  have s : c.cove.Listening z (some i) c.a := by
    refine ⟨g.cove _, g.low.shell.dia hz.1, h.1, ?_⟩
    rintro _ ⟨⟩
    refine ⟨?_,le_of_lt (lt_trans (by norm_num) (g.low.aim_lane hz.1 l))⟩
    rw [frac, div_le_iff₀ (rho_pos (show c.a ≠ 0 from h.1) _)]
    linarith only [g.low.verge_wide hz l,rz_le_rho c.a z,k]
  exact (s.phase u).eq_of_nhds.trans (g.low.full_lane hz l u).eq_of_nhds.symm

lemma realize :
    Ev (∀ u, c.Supported (c.project u) →
      Set.EqOn (c.phys c.a u) (c.k.realize c.a (c.project u)) c.edge) := by
  filter_upwards [g.phase_edge] with j e u h x hx
  rw [Key.realize]
  refine congrArg₂ (·+·) rfl (congrArg (_ • ·) ?_)
  change (c.project u).2.2 (x,c.phase c.a u x / _) = _
  by_cases l : x ∈ c.k.aperture c.i c.low
  · rw [e x l]; rfl
  · rw [h x hx l, h x hx l]

lemma variation :
    Ev (∀ u v, c.Supported (c.project u) → c.Supported (c.project v) →
      Set.EqOn (c.vary c.a u v)
        (c.k.variation c.a (c.project u) (c.project v)) c.edge) := by
  filter_upwards [g.realize] with j e u v h k x hx
  have eq (t : ℝ) : c.phys c.a (u+t•v) x =
      c.k.realize c.a (c.project u+t•c.project v) x := by
    rw [← map_smul, ← map_add]
    exact e _ (by rw [map_add,map_smul]; exact h.line k t) hx
  exact congrArg (deriv · 0) (funext eq)

end Core

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot
