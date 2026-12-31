module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim.Barrier

/-!
# Looking towards scri

We work in the lab with retention-gated solution (Barrier). We now
have to check the points of interest belong to the retained set.

First, on the bottom up to the marker cut: this uses exact normalization
in the sleeve.

Next, take any row of the distant slab. From the outer end (slip near
the early cut) to the model late cut or all the way to center (quiet
model), lab positions cluster on model scri. In particular we can
read off time and top-cut margins except at limiting corners; and
the branch check (sign distinguishing the two sides of the quiet
tip, even on this perturbed solution) is unambiguous. We can then
propagate this check radially. This handles the lane.

At the marker, we also propagate the orientation agreement from
the bend and check that the marker lies strictly above the bottom
(except on the rim where we know it exactly).

Finally we use limiting separations to complete the certificate
from Stop, obtaining the actual excision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra

namespace Lab
open SmoothBranching.Extensions Ultra.Extensions
open scoped FilterAll
variable (l : Lab)

/-! ## The bent bottom -/

lemma cut : Ev (l.b.GoodCut l.R) := l.huge.ev l.bend.goodCut
lemma cut_top : Near atTop (l.b.cut l.R) := l.huge.map l.bend.cut_top
lemma cut_pos : Ev (0 < l.b.cut l.R) := l.cut_top.ev (eventually_gt_atTop 0)
lemma cut_lim : Near (𝓝 l.m.sl.early) (2*l.R - l.b.cut l.R) := l.huge.map l.bend.cut_lim

lemma depth_lim : Near (𝓝 l.m.R) (depth l.b l.R) := l.cut_top.map l.bend.index_lim
lemma radius : Ev (0 < depth l.b l.R) := (Near.const 0).ev_lt l.depth_lim l.valid.radius
lemma depth_lt : Ev (depth l.b l.R < l.m.R) :=
  l.cut_pos.mono fun p => l.bend.index_lt p.le

variable {x : Hy (V 3)}

lemma direction (ne : Ev (x ≠ 0)) : ∃ v : V 3, rad v = 1 ∧ v ≠ 0 ∧ Near (𝓝 v) (dir x) := by
  obtain ⟨v,r,h⟩ := (isCompact_rad_eq (n := 3) 1).exists_near (ne.mono fun n => rad_dir n)
  exact ⟨_,r,rad_pos_iff.mp (zero_lt_one.trans_eq (show rad v = 1 from r).symm),h⟩

lemma near_tx {s : Hy ℝ} {v : V 3} {t : ℝ} (hs : Near (𝓝 t) s) (hx : Near (𝓝 v) x) :
    Near (𝓝 (tx t v)) (tx s x) :=
  (hs.prodMk hx).map_nhds (continuousAt_fst.tx continuousAt_snd)

lemma sleeve_high (huge : Near atTop (rad x)) (le : Ev (rad x ≤ l.b.cut l.R)) :
    Ev (floorR l.R ≤ l.f.Ω (l.b.seat x)) := by
  let q : Hy (V 4) := plot (l.b.beta (rad x) - rad x) (rad x)⁻¹ x
  have pos := huge.ev (eventually_gt_atTop 0)
  obtain ⟨v,r,n,h⟩ := direction (pos.mono fun p => rad_pos_iff.mp p)
  have b : Near (𝓝 0) (rad x)⁻¹ := tendsto_inv_atTop_zero.comp huge.tendsto
  have qn : Near (𝓝 (l.m.sl.rim v)) q := by
    simpa [q,plot,Sleeve.rim_eq,dir,r] using
      near_tx (huge.map l.bend.beta_lim) (((Near.const 1).add b).smul h)
  have factor := (l.valid.sleeve n).self_of_nhds.1
  have t : Near (𝓝 0) (l.m.sl.factor q * floorR l.R * (3*l.R)) := by
    have e := ((qn.map_nhds factor.cd_factor.continuousAt).mul (l.tiny.pow 3)).mul (.const 3)
    rw [zero_pow (by decide), mul_zero, zero_mul] at e
    apply e.congr
    filter_upwards [l.pos] with i p
    unfold floorR
    field_simp
  have c := qn.open (l.m.sl.isOpen_collar _) (l.m.sl.rim_mem_collar n l.blend.pos)
  filter_upwards [t.ev_lt (.const 1) zero_lt_one, c,l.blend.sleeve,huge.ev l.bend.seat_sleeve,
    l.cut,pos,le] with i lt c sleeve eq cut pos le
  have g := (sleeve q c).1
  apply le_of_mul_le_mul_left _ g.pos
  rw [eq _ rfl]
  change _ ≤ l.m.sl.scale l.f q
  rw [g.scale]
  unfold q
  rw [zed_plot (rad_pos_iff.mp pos) (by positivity)]
  have le' := le.trans cut.mem.2.le
  conv_rhs => rw [← one_div]
  exact le_trans ((le_div_iff₀ (pos.trans_le le')).mpr lt.le) (one_div_le_one_div_of_le pos le')

lemma rim_bottom (lim : Near (𝓝 l.m.R) (rad x)) (le : Ev (rad x ≤ depth l.b l.R)) :
    Ev (tx 0 x ∈ l.m.K ∧ floorR l.R ≤ l.f.Ω (tx 0 x)) := by
  obtain ⟨y,h⟩ : ∃ y : Hy (V 3), Ev (rad y ≤ l.b.cut l.R ∧ l.b.seat3 y = x) :=
    ev_exists.mp (filter_all _ => l.bend.onto_seat3 (¡l.cut_pos).le ¡le)
  have huge : Near atTop (rad y) := by
    refine near_atTop.mpr fun a => ?_
    rcases le_total a 0 with neg|pos
    · exact .of_forall (neg.trans (rad_nonneg _))
    filter_upwards [h.right,(Near.const _).ev_lt lim (l.bend.index_lt pos)] with i e lt
    rw [← e, l.bend.rad_seat3] at lt
    by_contra! b
    exact lt.not_ge (l.bend.index_mono.monotoneOn (rad_nonneg _) pos b.le)
  filter_upwards [h.right,huge.ev (eventually_ge_atTop l.b.anchor),l.sleeve_high huge h.left]
    with i e a high
  rw [← e]
  exact ⟨(l.bend.seat_bottom a).1,high⟩

lemma bottom_near (ε : Hy ℝ) {p : V 4} (n : Near (𝓝 p) (tx 0 x)) (m : p ∈ l.m.K)
    (le : Ev (rad x ≤ depth l.b l.R)) :
    Ev (tx 0 x ∈ l.K ε ↔ tx 0 x ∈ l.m.K) := by
  have t : p 0 = 0 := (n.apply 0).eq_of_const (.of_forall rfl)
  have b : p ∉ closure l.B := fun h => (l.hood.branch m h).1.ne' t
  have nt : ¬l.m.Tip p := fun h => (l.valid.time_pos h).ne' t
  have good : Ev (0 ≤ l.m.f.Ω (tx 0 x) ∧ floorR l.R ≤ l.f.Ω (tx 0 x)) := by
    rcases (l.valid.Ω_nonneg m).eq_or_lt with z|pos
    · have radp := (l.valid.rim_iff.mpr ⟨t,m,z.symm⟩).2
      have a := (n.map_nhds continuous_sp.continuousAt).map_nhds continuous_rad.continuousAt
      simp only [radp, sp_tx] at a
      exact (l.rim_bottom a le).mono fun h => ⟨l.valid.Ω_nonneg h.1,h.2⟩
    · have h := l.probe n m (.of_forall le_rfl)
      exact ((Near.const 0).ev_lt
        (n.map_nhds h.valid.cd_Ω.continuousAt) pos).and
        (l.floor_tiny.ev_lt h.Ω pos) |>.mono fun a => ⟨a.1.le,a.2.le⟩
  filter_upwards [n.ev (l.valid.local_iff m nt), l.inside n m, good,
    n.open isClosed_closure.isOpen_compl b] with i k c good b
  rw [k, tx_zero]
  constructor
  · exact fun h => ⟨le_rfl,good.1,by simpa using h.top⟩
  · intro h
    exact ⟨interior_subset c,le_rfl,by simpa [threshold] using good.2,by simpa using h.2.2,
      fun m => (b (subset_closure m)).elim⟩

lemma bottom {ε : Hy ℝ} (s : Small ε) :
    Ev (∀ x, rad x ≤ depth l.b l.R → (tx 0 x ∈ l.K ε ↔ tx 0 x ∈ l.m.K)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun le => ev_iff.mpr ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨p,h,a⟩ := InGate.limit (l := l) ⟨s,m⟩
    exact (ev_iff.mp (l.bottom_near ε a.near h le)).mp m
  · obtain ⟨p,h,n⟩ := l.valid.compact.exists_near m
    exact (ev_iff.mp (l.bottom_near ε n h le)).mpr m

/-! ## Rows in distant slab -/

/-- Slip at the outer end of the row. -/
def start : Hy ℝ := 2*l.R - l.b.cut l.R

lemma start_lim : Near (𝓝 l.m.sl.early) l.start := l.cut_lim

lemma start_low : Ev (l.m.sl.early - l.a ≤ l.start) :=
  ((Near.const _).ev_lt l.start_lim (sub_lt_self _ l.margin)).mono fun h => h.le

abbrev Times : Hy (Set ℝ) := Icc l.R (4*l.R)

lemma two : Ev (2*l.R ∈ l.Times) := by
  filter_upwards [l.pos] with i p
  constructor <;> linarith only [p]

variable {t : Hy ℝ}

lemma huge_time (h : Ev (t ∈ l.Times)) : Near atTop t :=
  tendsto_atTop_mono' _ (h.mono fun a => a.1) l.huge.tendsto

lemma roll_gap :
    ∃ d > (0 : ℝ), l.m.quiet = false → ∀ v : V 3, v ≠ 0 → l.m.sl.early + d ≤ l.m.late v := by
  by_cases f : l.m.quiet = false
  · let S := {v : V 3 | rad v = 1}
    have ne : S.Nonempty := by
      obtain ⟨v,n⟩ := exists_ne (0 : V 3)
      exact ⟨_,rad_dir n⟩
    have n {v} (hv : v ∈ S) : v ≠ 0 :=
      rad_pos_iff.mp (zero_lt_one.trans_eq (show rad v = 1 from hv).symm)
    obtain ⟨y,hy,m⟩ := (isCompact_rad_eq _).exists_isMinOn ne
      (show ContinuousOn l.m.late S from fun _ h =>
        (l.coast.late_cd (n h) f).continuousAt.continuousWithinAt)
    refine ⟨_,sub_pos.mpr (l.coast.early_lt (n hy) f),fun _ v a => ?_⟩
    rw [add_sub_cancel, ← l.m.late_dir v]
    exact m (rad_dir a)
  · exact ⟨_,zero_lt_one,fun g => (f g).elim⟩

lemma row_nested (time : Ev (t ∈ l.Times)) :
    Ev (Nested l.m t (t - l.start)) := by
  obtain ⟨d,pos,g⟩ := l.roll_gap
  have s := l.start_lim.ev_lt (.const _) (lt_add_of_pos_right _ pos)
  have huge := l.huge_time time
  have inner : Ev (l.m.quiet = false → ∀ x, l.m.late x + 1 ≤ t) := by
    refine ev_imp.mpr fun f => ?_
    obtain ⟨C,c⟩ := l.coast.late_bounded (ev_const.mp f)
    filter_upwards [huge.ev (eventually_ge_atTop (C+1))] with i le x
    exact (add_le_add ((le_abs_self _).trans (c x)) le_rfl).trans le
  filter_upwards [inner,s,huge.ev (eventually_ge_atTop (l.m.sl.early + d))] with i a b c
  exact {
    pos := sub_pos.mpr (b.trans_le c)
    inner := a
    outer := fun f x n => (sub_sub_cancel _ _).trans_lt (b.trans_le (g f x n))
    cont := fun f _ n => (l.coast.late_cd n f).continuousAt
  }

lemma cut_start : Ev (2*l.R - l.start = l.b.cut l.R) :=
  .of_forall (sub_sub_cancel _ _)

lemma nested : Ev (Nested l.m (2*l.R) (l.b.cut l.R)) :=
  filter_all _ => (¡l.cut_start) ▸ ¡(l.row_nested l.two)

def GapAt (t : Hy ℝ) (x : Hy (V 3)) :=
  Ev (l.m.quiet = false → t - rad x ≤ l.m.late x - l.δ)

def Early (t : Hy ℝ) (x : Hy (V 3)) :=
  Near (𝓝 l.m.sl.early) (t - rad x)

structure Row (t : Hy ℝ) (x : Hy (V 3)) : Prop where
  time : Ev (t ∈ l.Times)
  label : Ev (x ∈ labels l.m t (t - l.start) 0)

lemma row (time : Ev (t ∈ l.Times)) (low : Ev (l.start ≤ t - rad x))
    (upper : Ev (l.m.quiet = false → t - rad x ≤ l.m.late x)) :
    l.Row t x := by
  refine ⟨time,?_⟩
  filter_upwards [low,upper] with i a b
  exact ⟨by linarith only [a],by simpa using b⟩

structure View (t : Hy ℝ) (x : Hy (V 3)) (p : V 4) : Prop where
  near : Near (𝓝 p) (l.X (tx t x))
  mem : p ∈ l.m.K
  zero : l.m.f.Ω p = 0
  bottom : p 0 = 0 ↔ l.Early t x
  top : l.m.w p = 0 ↔
    l.m.quiet = false ∧ Near (𝓝 0) ((t - rad x) - l.m.late x)

lemma lane_tx (a t R : ℝ) (x : V 3) :
    tx t x ∈ l.m.Lane a R ↔ t ∈ Icc R (4*R) ∧ l.m.Strip a (t - rad x) x := by
  simp [Model.Lane, slip, angle, Model.strip_dir]

namespace Row
variable {l} (h : l.Row t x)
include h

lemma low : Ev (l.start ≤ t - rad x) := by
  filter_upwards [h.label] with i a
  linarith only [a.1]

lemma upper : Ev (l.m.quiet = false → t - rad x ≤ l.m.late x) :=
  h.label.mono fun m => by simpa using m.2

lemma lane : Ev (tx t x ∈ l.m.Lane l.a l.R) :=
  filter_all _ => (l.lane_tx ..).mpr ⟨¡h.time,(¡l.start_low).trans ¡h.low,
    fun f => ((¡h.upper) f).trans (le_add_of_nonneg_right l.margin.le)⟩

variable {u : ℝ}

lemma radius_top (short : Near (𝓝 u) (t - rad x)) : Near atTop (rad x) := by
  refine near_atTop.mpr fun a => ?_
  filter_upwards [short.ev_lt (.const _) (lt_add_one u),
    (l.huge_time h.time).ev (eventually_ge_atTop (u+1+a))] with i b c
  linarith only [b,c]

lemma view_short (b : t - rad x ≲ 1) : ∃ p, l.View t x p := by
  obtain ⟨u,short⟩ : ∃ u, Near (𝓝 u) (t - rad x) := by
    obtain ⟨C,_,c⟩ := b
    simp only [abs_one, mul_one, abs_le] at c
    obtain ⟨u,_,n⟩ := isCompact_Icc.exists_near c
    exact ⟨_,n⟩
  obtain ⟨v,_,ne,a⟩ := direction (((h.radius_top short).ev (eventually_gt_atTop 0)).mono
    fun p => rad_pos_iff.mp p)
  have r (f : l.m.quiet = false) : Near (𝓝 (l.m.late v)) (l.m.late x) :=
    (a.map_nhds (l.coast.late_cd ne f).continuousAt).congr (.of_forall (l.m.late_dir x))
  have early := l.start_lim.le short h.low
  have strip : l.m.Strip 0 u v :=
    ⟨by simpa,fun f => (short.le (r f) (h.upper.mono fun g => g f)).trans_eq (add_zero _).symm⟩
  obtain ⟨face,_⟩ := (l.coast.strip_zero ne).mp strip
  have m := (l.coast.margin face).self_of_nhds
  refine ⟨_,?_,l.coast.mem face,m.scri,?_,?_⟩
  · have look : Near (𝓝 (tx (l.m.sl.tick u) v)) (l.m.sl.view (tx t x)) := by
      simpa [Sleeve.view, slip, angle] using near_tx (short.map_nhds
        (l.m.sl.cd_tick (k := 0) ((sub_lt_self _ zero_lt_one).trans_le early)).continuousAt) a
    exact near_close (look.map_nhds m.cd_pos.continuousAt)
      (l.pier.bounded _ h.lane (by simpa [slip]))
  · rw [l.coast.bottom face, tx_zero, Early]
    constructor
    · intro e
      have k : u = l.m.sl.early := by rw [← l.m.sl.ret_tick u,e,Sleeve.ret_one]
      exact k ▸ short
    · intro g
      rw [short.unique g,Sleeve.tick_early]
  · rw [l.coast.top face,tx_zero,sp_tx]
    refine and_congr_right fun f => ?_
    have d := short.sub (r f)
    constructor
    · intro e
      have k : u - l.m.late v = 0 := by
        rw [Model.late, ← e,Sleeve.ret_tick,sub_self]
      exact k ▸ d
    · intro g
      rw [sub_eq_zero.mp (d.unique g), Model.late,Sleeve.tick_ret]

lemma view : ∃ p, l.View t x p := by
  by_cases b : t - rad x ≲ 1
  · exact h.view_short b
  have ub (c : ℝ) : ¬Ev (t - rad x ≤ c) := by
    intro e
    have lo := l.start_lim.ev (le_mem_nhds (sub_one_lt _))
    let a := l.m.sl.early - 1
    refine b ⟨|a| + |c| + 1,by positivity,?_⟩
    filter_upwards [lo,h.low,e] with i lo low up
    have r : -|a| ≤ t - rad x := (neg_abs_le a).trans (lo.trans low)
    rw [abs_one,mul_one,abs_le]
    constructor
    · linarith only [r,abs_nonneg c]
    · linarith only [up.trans (le_abs_self c),abs_nonneg a]
  have q : l.m.quiet = true := by
    cases f : l.m.quiet
    · obtain ⟨C,c⟩ := l.coast.late_bounded f
      exact (ub C (h.upper.mono fun e => (e f).trans ((le_abs_self _).trans (c _)))).elim
    · rfl
  have c := l.valid.cone q
  refine ⟨_,near_close (.const _) (l.pier.late _ h.lane
    (by simpa [slip] using (show 1 ≺ t - rad x from b))),c.vertex,c.Ω_zero,
    iff_of_false c.time_pos.ne' ?_,?_⟩
  · unfold Early
    exact fun e => ub _ (e.ev (ge_mem_nhds (lt_add_one _)))
  · simp [l.valid.no_top q,q]

end Row

namespace View
variable {l} {p : V 4} (v : l.View t x p)
include v

lemma w (g : l.GapAt t x) : 0 < l.m.w p := by
  refine (l.valid.w_nonneg v.mem).lt_of_ne' fun e => ?_
  obtain ⟨f,n⟩ := v.top.mp e
  have a : 0 ≤ -l.δ := by
    apply n.le (.const (-l.δ))
    filter_upwards [g] with i u
    linarith only [u f]
  exact (neg_neg_of_pos l.gap).not_ge a

lemma pos (h : ¬l.Early t x) : 0 < p 0 :=
  (l.valid.time_nonneg v.mem).lt_of_ne' (fun e => h (v.bottom.mp e))

lemma probe : l.Probe (l.X (tx t x)) p := l.probe_scri v.near v.mem v.zero

end View

/-! ## Radial propagation -/

/-- Positive sign propagates in a row. -/
lemma propagate {m : Model} {t r : ℝ} {F : V 3 → ℝ} {x : V 3}
    (h : Nested m t r) (hF : ∀ x ∈ labels m t r 0,
      ContinuousAt F x ∧ F x ≠ 0 ∧ (rad x = r → 0 < F x))
    (hx : x ∈ labels m t r 0) : 0 < F x := by
  obtain ⟨T,c,s,xt,y,yt,e⟩ := h.reaches (show 0 ≤ (0:ℝ) from le_rfl) hx
  by_contra! le
  obtain ⟨z,zt,n⟩ := c.intermediate_value xt yt
    (fun _ w => (hF _ (s w)).1.continuousWithinAt)
    (show 0 ∈ Icc _ _ from ⟨le,((hF _ (s yt)).2.2 e).le⟩)
  exact (hF _ (s zt)).2.1 n

def slope (X : V 4 → V 4) (p : V 4) : ℝ := pd 0 X p 0

structure Chart (R : ℝ) (f : Rig) (X : V 4 → V 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 1 X p
  sliced : Sliced (Coord.pullback X f.g p)
  time : bil (f.g (X p)) (pd 0 X p) (pd 0 X p) < 0
  ne : slope X p ≠ 0
  high : R⁻¹ ^ 3 ≤ f.Ω (X p)

lemma charts : Ev (∀ p ∈ l.m.Lane l.a l.R, Chart l.R l.f l.X p) := by
  have reg : Ev (∀ p ∈ l.m.Room l.ρ, l.f.Regular l.k p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => l.regular m
  filter_upwards [l.pier.ok,l.pos,reg] with i ok pos reg p hp
  obtain ⟨m,hi,cd,_,s,t⟩ := ok.chart p hp
  let g := l.f.g (l.X p)
  let w := l.f.Ω (l.X p)
  have wpos : 0 < w := lt_of_lt_of_le (by positivity) hi
  have eq : Coord.pullback l.X l.f.g p = w^2 • Coord.pullback l.X l.f.phys p := by
    change pull g _ = _ • pull (w⁻¹ ^ 2 • g) _
    rw [smul_pull, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ wpos.ne'), one_smul]
  have time : bil g (pd 0 l.X p) (pd 0 l.X p) < 0 := by
    have t' : Coord.pullback l.X l.f.g p 0 0 < 0 := by
      rw [eq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos wpos) t
    rw [Coord.pullback, pull_apply] at t'
    exact t'
  exact ⟨cd.self_of_nhds.of_le l.high,eq.symm ▸ s.smul (sq_pos_of_pos wpos),time,
    time_ne (reg _ (interior_subset m)).sliced time,hi⟩

namespace Row
variable {l} (h : l.Row t x)
include h

lemma chart : Ev (Chart l.R l.f l.X (tx t x)) :=
  filter_all _ => (¡l.charts) _ ¡h.lane

lemma rail : Ev (l.r.Works l.f.g (l.X (tx t x))) := by
  obtain ⟨p,v⟩ := h.view
  exact v.probe.works v.mem

omit h in
lemma early_of_rad (e : Ev (rad x = t - l.start)) : l.Early t x :=
  l.start_lim.congr (e.mono fun g => by rw [g, sub_sub_cancel])

lemma grad_pos_here (e : l.Early t x) : Ev (0 < l.f.grad (l.X (tx t x)) 0) := by
  obtain ⟨p,v⟩ := h.view
  have n : ¬l.m.Tip p := fun q => (l.valid.time_pos q).ne' (v.bottom.mpr e)
  exact v.probe.grad_pos (l.valid.scri v.mem n v.zero).1

lemma propagate_row (F : Hy (V 3 → ℝ)) (hyp : ∀ y : Hy (V 3), l.Row t y →
    Ev (ContinuousAt F y ∧ F y ≠ 0 ∧ (rad y = t - l.start → 0 < F y))) :
    Ev (0 < F x) := by
  have u : Ev (∀ y ∈ labels l.m t (t - l.start) 0,
      ContinuousAt F y ∧ F y ≠ 0 ∧ (rad y = t - l.start → 0 < F y)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun m => hyp y ⟨h.time,m⟩
  exact filter_all _ => propagate ¡(l.row_nested h.time) ¡u ¡h.label

lemma sign : Ev (0 < l.f.grad (l.X (tx t x)) 0) := by
  refine h.propagate_row (fun y => l.f.grad (l.X (tx t y)) 0) (fun y g => ?_)
  obtain ⟨p,v⟩ := g.view
  refine Ev.and ?_ ((v.probe.sign_ne v.mem v.zero ?_).and
    (ev_imp.mpr fun e => g.grad_pos_here (early_of_rad e)))
  · filter_upwards [g.chart,l.grad_continuous v.probe.room] with i ch c
    exact continuousAt_pi.mp ((c.comp ch.cd.continuousAt).comp
      (continuousAt_const.tx continuousAt_id)) 0
  · exact filter_all _ => (¡l.cubic).trans (¡g.chart).high

lemma pos (e : ¬l.Early t x) : Ev (0 < l.X (tx t x) 0) := by
  obtain ⟨p,v⟩ := h.view
  exact (Near.const _).ev_lt (v.near.apply 0) (v.pos e)

lemma kept {ε : Hy ℝ} (s : Small ε)
    (gap : l.GapAt t x) (pos : Ev (0 ≤ l.X (tx t x) 0)) :
    Ev (l.X (tx t x) ∈ l.K ε) := by
  obtain ⟨p,v⟩ := h.view
  exact filter_all _ => ⟨interior_subset ¡(l.inside v.near v.mem),¡pos,
    (¡(l.enough v.near)).trans (¡h.chart).high,
    ¡(l.lower s v.near v.mem (v.w gap)),fun _ => (¡h.sign).le⟩

end Row

lemma on_lane {ε : Hy ℝ} (s : Small ε) (mem : Ev (tx t x ∈ l.m.Lane (-l.δ) l.R)) :
    Ev (l.X (tx t x) ∈ l.K ε) := by
  have strip := mem.mono fun m => (l.lane_tx ..).mp m
  have low := strip.right.mono fun u => u.1
  have lt : l.m.sl.early < l.m.sl.early - -l.δ := by simpa using l.gap
  have g : l.GapAt t x := strip.right.mono fun u => u.2
  have r : l.Row t x := l.row strip.left
    (filter_all _ => (¡(l.start_lim.ev (ge_mem_nhds lt))).trans ¡low)
    (filter_all _ => fun f => ((¡g) f).trans (sub_le_self _ l.gap.le))
  have h : ¬l.Early t x := fun e => lt.not_ge ((Near.const _).le e low)
  exact r.kept s g ((r.pos h).mono fun p => p.le)

lemma lane {ε : Hy ℝ} (s : Small ε) :
    Ev (∀ p ∈ l.m.Lane (-l.δ) l.R, l.X p ∈ l.K ε) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun m => ?_
  simpa only [tx_sp] using
    l.on_lane (t := p 0) (x := sp p) s (by simpa only [tx_sp])

/-! ## Marker and outer end -/

lemma Chart.slope_cont {R : ℝ} {f : Rig} {X : V 4 → V 4} {p}
    (h : Chart R f X p) : ContinuousAt (slope X) p :=
  continuousAt_pi.mp ((h.cd.pd 0 (m := 0) (by decide)).continuousAt) 0

/-- Near the outer end compare to the exact bend along a time segment. -/
lemma rising {R : ℝ} {f : Rig} {X : V 4 → V 4} {x : V 3} {b e t : ℝ}
    (lt : b < e) (m : t ∈ Icc b e)
    (zero : X (tx b x) 0 = 0)
    (pos : 0 < X (tx e x) 0)
    (h : ∀ r ∈ Icc b e, Chart R f X (tx r x)) :
    0 < slope X (tx t x) ∧ (b < t → 0 < X (tx t x) 0) := by
  let g := fun r => X (tx r x) 0
  let d := fun r => slope X (tx r x)
  have dg (r) (m : r ∈ Icc b e) : HasDerivAt g (d r) r :=
    hasDerivAt_pi.mp (hasDerivAt_tx_left (h r m).cd.differentiableAt_one) 0
  have gc : ContinuousOn g (Icc b e) := fun _ m =>
    (dg _ m).continuousAt.continuousWithinAt
  have dc : ContinuousOn d (Icc b e) := fun _ m =>
    ((h _ m).slope_cont.comp (f := fun r => tx r x)
      (continuousAt_id.tx continuousAt_const)).continuousWithinAt
  obtain ⟨c,cm,eq⟩ := exists_hasDerivAt_eq_slope g d lt gc
    (fun r m => dg r (Ioo_subset_Icc_self m))
  have pc : 0 < d c := eq.symm ▸ div_pos (sub_pos.mpr (zero.trans_lt pos)) (sub_pos.mpr lt)
  have pd (r) (m : r ∈ Icc b e) : 0 < d r := by
    by_contra! le
    obtain ⟨z,n,w⟩ := isPreconnected_Icc.intermediate_value m (Ioo_subset_Icc_self cm) dc
      (show 0 ∈ Icc _ _ from ⟨le,pc.le⟩)
    exact (h z n).ne w
  have mono : StrictMonoOn g (Icc b e) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) gc (fun r n => ?_)
    rw [(dg r (interior_subset n)).deriv]
    exact pd r (interior_subset n)
  exact ⟨pd t m,fun a => zero.symm.trans_lt (mono (left_mem_Icc.mpr lt.le) m a)⟩

abbrev Marker (x : Hy (V 3)) := l.Row (2*l.R) x

lemma marker (mem : Ev (x ∈ slabLabels l.m l.b l.R 0)) : l.Marker x :=
  ⟨l.two,filter_all _ => (¡l.cut_start).symm ▸ ¡mem⟩

namespace Row
variable {l} (h : l.Row (2*l.R) x)
include h

lemma radius : Ev (rad x ≤ l.b.cut l.R) :=
  filter_all _ => (¡h.label).1.trans_eq ¡l.cut_start

omit h in
lemma outer_early (e : Ev (rad x = l.b.cut l.R)) : l.Early (2*l.R) x :=
  early_of_rad (filter_all _ => (¡e).trans (¡l.cut_start).symm)

lemma near_bend (early : l.Early (2*l.R) x) :
    Ev (0 < slope l.X (tx (2*l.R) x) ∧
      (rad x = l.b.cut l.R → l.X (tx (2*l.R) x) = l.b.seat x) ∧
      (rad x < l.b.cut l.R → 0 < l.X (tx (2*l.R) x) 0)) := by
  unfold Early at early
  let b : Hy ℝ := l.b.beta (rad x)
  have huge := h.radius_top early
  have n := huge.ev (eventually_ge_atTop l.b.anchor)
  have seam : Near (𝓝 l.m.sl.early) (b - rad x) := huge.map l.bend.beta_lim
  have b_le : Ev (b ≤ 2*l.R) := by
    filter_upwards [l.cut,n,h.radius] with i c n r
    rcases r.eq_or_lt with e|a
    · exact ((congrArg _ e).trans c.eqn).le
    · exact (c.lt _ n a).le
  have b_time : Ev (b ∈ l.Times) := by
    filter_upwards [early.ev (ge_mem_nhds (lt_add_one _)),
      seam.ev (le_mem_nhds (sub_one_lt _)),l.huge.ev (eventually_ge_atTop 2),b_le]
      with i a c r le
    constructor <;> linarith only [a,c,r,le]
  have low := (Near.const _).ev_lt seam (sub_lt_self _ l.margin)
  have map : Ev (l.X (tx b x) = l.b.seat x) := by
    filter_upwards [l.pier.ok,b_time,low,seam.ev (ge_mem_nhds (lt_add_of_pos_right _ l.margin)),
      huge.ev l.bend.seat_sleeve] with i ok time lo hi seat
    have slip : |slip (tx b x) - l.m.sl.early| ≤ l.a := by
      rw [slip, tx_zero, sp_tx, abs_le]
      constructor <;> linarith only [lo,hi]
    rw [(ok.sleeve _ time slip).self_of_nhds, Sleeve.entry, Exit.slip, tx_zero, sp_tx]
    exact (seat _ rfl).symm

  obtain ⟨d,pos,g⟩ := l.roll_gap
  let w := l.m.sl.early + d
  have lt : l.m.sl.early < w := lt_add_of_pos_right _ pos
  let e : Hy ℝ := rad x + w
  have e_gt : Ev (2*l.R < e) := by
    filter_upwards [early.ev_lt (.const _) lt] with i a
    unfold e
    linarith only [a]
  have eq : Ev (e - rad x = w) := .of_forall (add_sub_cancel_left _ _)
  have endpoint : l.Row e x := by
    apply l.row
    · filter_upwards [l.two,e_gt,eq,h.radius,l.cut,l.huge.ev (eventually_ge_atTop w)]
        with i t gt eq r c le
      exact ⟨t.1.trans gt.le,by linarith only [eq,r,c.mem.2,le]⟩
    · exact filter_all _ => (¡h.low).trans (sub_le_sub_right (¡e_gt).le _)
    · exact filter_all _ => fun f => (¡eq).trans_le (g f _ (rad_pos_iff.mp
        (l.bend.anchor.trans_le ¡n)))
  have p := endpoint.pos (fun a => lt.ne (Near.eq_of_const a eq))

  filter_upwards [b_le,b_time,map,low,n,l.cut,l.charts,e_gt,p,endpoint.time,endpoint.upper]
    with i le time map lo n c charts gt p et u
  obtain ⟨s,m⟩ := rising (le.trans_lt gt) ⟨le,gt.le⟩
    (congrArg (· 0) map) p (fun r a => charts _ ((l.lane_tx ..).mpr
      ⟨⟨time.1.trans a.1,a.2.trans et.2⟩,lo.le.trans (sub_le_sub_right a.1 _),fun f =>
        (sub_le_sub_right a.2 _).trans ((u f).trans (le_add_of_nonneg_right l.margin.le))⟩))
  refine ⟨s,fun z => ?_,fun z => m (c.lt _ n z)⟩
  have k : b = 2*l.R := (congrArg _ z).trans c.eqn
  rw [← k,map]

lemma seat : Ev (rad x = l.b.cut l.R → l.X (Trim.label l.R x) = l.b.seat x) :=
  ev_imp.mpr fun e => e.mp (h.near_bend (outer_early e)).right.left

lemma inner : Ev (rad x < l.b.cut l.R → 0 < l.X (Trim.label l.R x) 0) := by
  by_cases a : l.Early (2*l.R) x
  · exact (h.near_bend a).right.right
  · exact (h.pos a).mono fun p _ => p

lemma nonneg : Ev (0 ≤ l.X (Trim.label l.R x) 0) := by
  filter_upwards [h.radius,h.seat,h.inner] with i r e pos
  rcases r.eq_or_lt with z|a
  · rw [e z]; exact le_rfl
  · exact (pos a).le

lemma rising : Ev (0 < slope l.X (Trim.label l.R x)) := by
  apply h.propagate_row (fun y => slope l.X (Trim.label l.R y))
  intro y g
  exact (g.chart.mono fun c => c.slope_cont.comp
    (continuousAt_const.tx continuousAt_id)).and
    ((g.chart.mono fun c => c.ne).and (ev_imp.mpr fun e =>
      (g.near_bend (early_of_rad e)).left))

end Row

lemma surface : Ev (∀ x ∈ slabLabels l.m l.b l.R 0,
    let p := label l.R x
    ContDiffAt ℝ 1 l.X p ∧
    Sliced (Coord.pullback l.X l.f.g p) ∧
    (Cone.ofSlice (l.f.g (l.X p))).time (pd 0 l.X p) ∧
    l.r.Works l.f.g (l.X p) ∧
    (rad x = l.b.cut l.R → l.X p = l.b.seat x) ∧
    (rad x < l.b.cut l.R → 0 < l.X p 0)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun m => ?_
  have h := l.marker m
  filter_upwards [h.chart,h.rising,h.rail,h.seat,h.inner] with i c t r a b
  exact ⟨c.cd,c.sliced,⟨c.time,t⟩,r,a,b⟩

lemma main_info (m : Ev (x ∈ slabLabels l.m l.b l.R l.δ)) :
    l.Marker x ∧ l.GapAt (2*l.R) x :=
  ⟨l.marker (m.mono fun a => labels_sub l.gap.le a),m.mono fun a => a.2⟩

lemma main {ε : Hy ℝ} (s : Small ε) :
    Ev (∀ x ∈ slabLabels l.m l.b l.R l.δ, l.X (label l.R x) ∈ l.K ε) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun m => ?_
  obtain ⟨h,g⟩ := l.main_info m
  exact h.kept s g h.nonneg

/-! ## Late end and selection of retention -/

def Late : Hy (ℝ → Prop) := fun ε =>
  ∀ x ∈ slabLabels l.m l.b l.R 0,
    l.m.quiet = false → 2*l.R - rad x = l.m.late x →
    let p := l.X (label l.R x)
    p ∉ kept l.m l.B l.C l.H ε l.R l.f ∧ rad (l.r.proj p) < depth l.b l.R ∧
      ∀ y ∈ slabLabels l.m l.b l.R l.δ, l.r.proj p ≠ l.r.proj (l.X (label l.R y))

variable [RailAPI]

lemma late {e : ℝ} (pos : 0 < e) : Ev (l.Late e) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun m => ev_imp.mpr fun f => ev_imp.mpr fun eq => ?_
  replace f := ev_const.mp f
  obtain ⟨p,v⟩ := (l.marker m).view
  have top := v.top.mpr ⟨f,(Near.const _).congr (eq.mono fun h => (sub_eq_zero.mpr h).symm)⟩
  have t := (l.valid.transverse v.mem top v.zero).1
  have low := (v.near.map_nhds
    ((l.valid.cd_w v.mem top).self_of_nhds.continuousAt)).ev_lt
      ((Near.const e).mul (v.near.apply 0)) (top.trans_lt (mul_pos pos t))
  have c := l.r.proj_cd.continuous
  have r := v.near.map_nhds c.continuousAt
  refine Ev.and (low.mono fun lt h => lt.not_ge h.top) (Ev.and
    ((r.map_nhds continuous_rad.continuousAt).ev_lt l.depth_lim (l.proj_lt v.mem t))
    (ev_forall.mpr fun y => ev_imp.mpr fun my => ?_))
  obtain ⟨h,g⟩ := l.main_info my
  obtain ⟨q,u⟩ := h.view
  have n : l.r.proj p ≠ l.r.proj q := fun z =>
    (u.w g).ne' ((l.proj_inj f v.mem u.mem v.zero u.zero z) ▸ top)
  exact r.ev_ne (u.near.map_nhds c.continuousAt) n

lemma choose : ∃ ε : Hy ℝ, Small ε ∧ Ev (l.Late ε) := by
  obtain ⟨N,n,h⟩ := overspill (fun i => l.Late (1 / (i+1 : ℝ))) (fun i => l.late (by positivity))
  exact ⟨1 / (N+1 : ℝ),⟨.of_forall (by intro; positivity),n.map tendsto_one_div_add_atTop_nhds_zero_nat⟩,h⟩

theorem finish : Ev (∃ L, Stopped l.m l.b l.k l.ρ l.δ l.z.R l.f l.μ l.X L) := by
  obtain ⟨ε,s,h⟩ := l.choose
  exact filter_all _ => Certificate.finish {
    low := le_trans (by decide) l.blend.low
    high := l.valid.high
    positive := ¡l.μ_pos
    gap := l.gap
    base := ¡(l.base s)
    works := ¡(l.works s)
    sound := ¡(l.sound s)
    bottom := ¡(l.bottom s)
    lane := ¡(l.lane s)
    nested := ¡l.nested
    radius := ¡l.radius
    surface := ¡l.surface
    main := ¡(l.main s)
    late := ¡h
  }

end Lab

/-! ## Assembly -/

theorem trimAPI [RailAPI] [CoastAPI] : TrimAPI where
  trim {m b k j ρ a δ z f μ X} blend strict bend retain pier high margin pos := by
    have v := blend.valid
    have c := CoastAPI.coast v
    obtain ⟨r,rail⟩ := RailAPI.exists_rail (g := m.f.g) v.compact (fun _ h =>
      ⟨(v.exact_mem h).cd_g.continuousAt,(v.exact_mem h).sliced⟩)
    obtain ⟨H,tilted⟩ := exists_tilt v c
    obtain ⟨B,C,hood⟩ := exists_hood v c blend.pos
    exact Lab.finish {
      m, b, k, j, ρ, a, δ, z, f, μ, X, blend, strict, bend, retain, pier, high, margin
      r, rail, H, tilted, B, C, hood
      coast := c
      gap := pos
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Trim.trimAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Trim
