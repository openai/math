module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Launch
import OAI.MathematicalPhysics.NewtonianGravity.Mismatch
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Straight coasting

A common formula to propagate in straight motion, given
* gains,
* count (departure units),
* signal (own units).

We use it both on the launch signal and on the synthetic expectation.
It reports
* count and sticking state, and start and duration (own units),
* displayed middle coordinates (departure units).

This isolates all the changes of units needed to
1. compare the §K prediction to `straight`,
2. compare §K hypotheses to layout margins.

For (1) we propagate the signal comparison through this formula,
on inverse-length scale through order three. For (2) we need only
tiny variation from references, including when varying the count
over its micro-neighborhood. At references we have exact identities,
in particular the period identity dictated by sticking energies
and the layout.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half

open Geographic NC Filter Topology
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord
open scoped HalfChartCache LaunchCache

set_option maxSynthPendingDepth 3

variable {P : Problem} {s : Side}

-- Keep heavier formulas folded in definitional comparisons.
attribute [local irreducible] K.far Gr.act
attribute [local irreducible] Y.split Y.kinetic Y.free Y.scale Kepler.period showRay

/-! ### Coasting formula -/

abbrev Sites (P : Problem) := Y (Option P.D.Ext) P.D.d
abbrev PathData (P : Problem) := Sites P × ℝ
/-- Count and sticking state; starting split state and duration. -/
abbrev Record (P : Problem) := (ℝ × Y P.D.Ext P.D.d) × PathData P
abbrev Readout (P : Problem) := Record P × Middle P.D.Ext P.D.d

/-- Masses (separate sites) and Kepler constant, gains and scaled count; signal. -/
abbrev Coast (P : Problem) :=
  ((Mass (Option (Option P.D.Ext)) × ℝ) × Gain × ℝ) × Signal P.D

namespace Coast
variable (s : Side) (i : Option P.D.Ext) (x : Coast P)

abbrev m := x.1.1.1
abbrev gain := x.1.2.1
abbrev k := x.1.1.2
abbrev y := x.2.1
abbrev v := x.2.2.1.1
abbrev ray := x.2.2.1.2
abbrev binding := x.2.2.2

def count := x.1.2.2 / x.gain.ratio
def start := Y.split x.m i x.y 0 x.v
def time := s.time (x.count * Kepler.period x.k (-x.binding))

def coast : Readout P :=
  (((x.count, x.y), x.start i, x.time s),
    Y.scale x.gain.1 x.gain.2 (Y.free x.m (x.time s) (x.start i)),
    showRay x.gain.2 x.ray)

lemma nc_coast (hm : x.m.Pos) (hk : 0 < x.k) (hg : x.gain.Pos) (hp : 0 < x.binding)
    (hf : 0 < ⟪axis _ 0, x.ray.1⟫) :
    NCAt (coast s i) x := by
  have hc : NCAt count x := by
    unfold count Gain.ratio gain
    nc
    exact (mul_pos hg.1 (pow_pos hg.2 _)).ne'
  have hs : NCAt (start i) x := by
    unfold start m y v
    nc
  have ht : NCAt (time s) x := by
    unfold time k binding
    nc
    exact Kepler.ncAt_period (by nc) (by nc) hk.ne' (neg_neg_of_pos hp)
  unfold coast m y gain ray
  nc
  exact hg.2

end Coast

section
variable (h : P.Half s)

def rig (u : ℝ) := ((P.sep, P.κ), h.gain, u)

def rawCount (n : ℕ) : ℝ := n / h.q.L

def start (x : Args P.D) := (K.start P.t P.m h.q.site s (h.launch x)).2

/-- §K prediction, rendered, with launch conditions recorded. -/
def report (n : ℕ) (x : Args P.D) : Readout P :=
  (((h.rawCount n, (h.launch x).2), h.start x, (h.prediction n x).2),
    render h.gain (h.prediction n x))

/-- Straight model, rendered, with its analogous conditions. -/
def ideal (u : ℝ) (x : Args P.D) :=
  Coast.coast s h.q.site (h.rig u, h.expect x)

attribute [local irreducible] Bin.ray in
lemma coast_report (n : ℕ) (x : Args P.D) :
    Coast.coast s h.q.site (h.rig (h.count n), h.signal x) = h.report n x := by
  have hc : Coast.count (P := P) (h.rig (h.count n), h.signal x) = h.rawCount n := by
    change (_ / h.dep.L) / h.gain.ratio = _
    rw [div_div, mul_comm, rawCount, h.L_eq]
  rw [Coast.coast, Coast.time, hc, signal, Query.signal, report, prediction_def, K.predict]
  simp only [Coast.binding, neg_neg]
  rfl

lemma side_mul (s : Side) (x y : ℝ) : s.time (x * y) = s.time x * y := by
  cases s <;> simp [Side.time]

lemma gain_time {g : Gain} (h : g.Pos) (s : Side) (u : ℝ) :
    g.1 * g.2 ^ 2 * s.time (u / g.ratio) = s.time u := by
  rw [mul_comm, ← side_mul, ← Gain.ratio, div_mul_cancel₀ _ h.ratio_pos.ne']

def split (x : Args P.D) :=
  Y.split P.sep h.q.site (h.y x) 0 (h.kit x).vel

lemma ideal_straight (u : ℝ) (x : Args P.D) :
    (h.ideal u x).2 = h.straight u x := by
  rw [straight, kit_show]
  refine Prod.ext ?_ rfl
  change Y.scale h.gain.1 h.gain.2 (Y.free P.sep
    (s.time (u / h.gain.ratio * Kepler.period P.κ
      (-(Y.kinetic P.sep (h.split x) - x.1)))) (h.split x)) = h.sites u x
  rw [side_mul, neg_sub, ← Y.atCount, ← Y.atCount_scale _ _ _ _ _ h.gain_pos.2,
    gain_time h.gain_pos, split, Y.scale_split P.sepMass_pos, smul_zero, Kit.vel, ← mul_smul]
  rfl

end

/-! ### The period identity at reference -/

def period (y : Sites P) := Kepler.period P.κ (-Y.kinetic P.sep y)

lemma period_rescale (a b : ℝ) (hb : 0 < b) (y : Sites P) :
    period (Y.scale a b y) = period y / b ^ 3 := by
  rw [period, Y.kinetic_scale, ← mul_neg, period_scale _ _ hb, period]

attribute [local irreducible] period

lemma winding {q : P.Query} (h : q.Exact) :
    q.ω * period (q.startSites .future) = q.time := by
  have hp : 0 < q.ω :=
    (inv_pos.mpr (P.layoutCap_pos _)).trans_le (h.cap .future).wind.1
  have hw : q.ω = q.time / period (q.startSites .future) := by
    rw [Query.ω, Leg.winding, zero_sub, Leg.flightK, Leg.depart_apply, h.src, period]
    rfl
  rw [hw] at hp ⊢
  exact div_mul_cancel₀ _ (fun he => hp.ne' (by rw [he, div_zero]))

lemma time_change (g : Gain) (ω t : ℝ) :
    (ω / g.ratio) * (t / g.2⁻¹ ^ 3) = ω * t / g.time := by
  rw [Gain.ratio, Gain.time]
  vector

lemma own_wind {h : P.Half s} (e : h.dep.Exact) :
    h.q.ownWind s * period (h.q.startSites s) = h.q.ownTime s := by
  cases s
  · exact winding e
  · change h.q.prev.Exact at e
    have eq := e.path
    rw [Query.prev_next] at eq
    rw [Query.ownWind, Query.ownTime, ← eq,
      period_rescale _ _ (inv_pos.mpr e.gain_pos.2), time_change]
    have hp : period (h.q.prev.path .future 1) = period (h.q.prev.startSites .future) := by
      rw [period, Query.path, Y.kinetic_free, period]
    rw [hp, winding e]

lemma period_act {g : Gr P.D.d} (hg : g.Positive) (y : Sites P) :
    period (g.act y) = period y / g.sigma ^ 3 := by
  rw [Gr.act_apply, period, Y.kinetic_act _ (g.isRot_Q P.D.hd).isOrth.norm_map, ← period,
    period_rescale _ _ hg.sigma]

section
variable {h : P.Half s} {g : Gr P.D.d}

lemma count_ref :
    h.refCount g / h.gain.ratio = g.zeta * h.q.ownWind s / 2 := by
  have hw : h.q.ownWind s = h.dep.ω / h.gain.ratio := by
    cases s
    · simp [gain, Gain.ratio]; rfl
    · rfl
  rw [hw, refCount, ← mul_div_assoc, div_right_comm]

lemma split_ref (c : h.Centered) :
    h.split (h.ref g) = g.act (h.q.startSites s) := by
  rw [split, c.y_ref, Query.startSites, Gr.act_apply, Gr.act_apply, Y.scale_split P.sepMass_pos,
    Y.act_split P.sepMass_pos, map_smul, map_zero, smul_zero, map_smul]
  rfl

/-- Reference count, sticking, split and duration, in own flight units. -/
def mark (h : P.Half s) (g : Gr P.D.d) : Record P :=
  ((g.zeta * h.q.ownWind s / 2, g.act h.q.y), g.act (h.q.startSites s),
    s.time (g.timeFactor * h.q.ownTime s / 2))

lemma half_time (z σ w t : ℝ) :
    z * w / 2 * (t / σ ^ 3) = z / σ ^ 3 * (w * t) / 2 := by vector

lemma ideal_ref (e : h.dep.Exact) (c : h.Centered) (hg : g ∈ box P.D.d) :
    (h.ideal (h.refCount g) (h.ref g)).1 = h.mark g := by
  refine Prod.ext (Prod.ext count_ref (c.y_ref g)) (Prod.ext (split_ref c) ?_)
  change s.time (h.refCount g / h.gain.ratio * Kepler.period P.κ
    (-(Y.kinetic P.sep (h.split (h.ref g)) - 0))) =
    s.time (g.timeFactor * h.q.ownTime s / 2)
  rw [count_ref, sub_zero, ← period, split_ref c, period_act (positive hg),
    half_time, own_wind e, Gr.timeFactor]

end

/-! ### Coasting on micro families -/

attribute [local irreducible] Coast.coast Kit.expect report

variable {α : Type} {l : Filter α} {h : α → P.Half s}
    {g : α → Gr P.D.d} {x : α → Args P.D} {n : α → ℕ}

abbrev refU (h : α → P.Half s) (g : α → Gr P.D.d) :=
  fun i => (h i).refCount (g i)

namespace Near
variable (r : Near l h g x) (W : Setup P)
include r W

lemma ref_count :
    OuterBound l (design h) (refU h g) := by
  apply OuterBound.of_lim
  have hw : OuterBound l (design h) (fun i => (h i).dep.ω) := by
    cases s <;> exact W.layouts.ω_unit.bound.comp_tendsto r.active.dep_tendsto
  filter_upwards [hw.fibers, fibers_eventually (design h) r.mem] with u hw hm
  obtain ⟨_, hw⟩ := hw
  obtain ⟨_, _, hg⟩ := compact_limit (isCompact_closedBall ..) hm
  exact ⟨_, (hg.snd_nhds.snd_nhds.mul hw).div_const 2⟩

lemma count_bound (hc : CountNear l h g n) :
    OuterBound l (design h) (fun i => (h i).count (n i)) := by
  apply OuterBound.of_lim
  filter_upwards [(r.ref_count W).fibers, Tiny.fibers hc r.active.above] with u hu he
  obtain ⟨_, ht⟩ := hu
  exact ⟨_, tendsto_of_sub_tendsto he ht⟩

lemma tame_coast {u : α → ℝ} (hu : OuterBound l (design h) u) {k : ℕ} :
    Tame k l (scale h) (fun i => ((h i).rig (u i), (h i).expect (x i)))
      (fun i => Coast.coast (P := P) s (h i).q.site) := by
  suffices NCGuard l (design h) (fun i => (h i).q.site)
      (fun i => ((h i).rig (u i), (h i).expect (x i))) (Coast.coast (P := P) s) from
    this.tame r.active.above
  filter_upwards [r.frames W, hu.fibers] with p pf pu
  obtain ⟨f⟩ := pf
  obtain ⟨_, ht⟩ := pu
  refine ⟨f.b.site, _, f.booth.mono (fun _ => congrArg Prod.fst),
    (tendsto_const_nhds.prodMk_nhds (f.gain.prodMk_nhds ht)).prodMk_nhds f.baseline, ?_⟩
  rw [Kit.expect]
  exact Coast.nc_coast _ _ _ P.sepMass_pos (P.t.k_pos P.m_pos) f.pos
    f.good.binding_pos f.good.front

lemma joint :
    Tame 3 l (scale h) (fun i => (refU h g i, x i))
      (fun i p => (h i).ideal p.1 p.2) := by
  have hu := r.ref_count W
  have hm := (hu.moderate r.active.above).prod (r.moderate W)
  have id := Tame.id (k := 3) hm
  have tg := Tame.const (k := 3) (x := fun i => (refU h g i, x i))
    (r.active.gains.bound.moderate r.active.above)
  have tr := (Tame.const (.const (P.sep, P.κ))).prod (tg.prod id.fst)
  have te := id.snd.trans (r.signal_compare W).baseline
  exact (tr.prod te).trans (r.tame_coast W hu)

lemma port (hc : CountNear l h g n) :
    Compare l (scale h) (errorScale h) x (fun i => (h i).report (n i))
      (fun i => (h i).ideal ((h i).count (n i))) := by
  have hu := r.count_bound W hc
  have mr := (Moderate.const (P.sep, P.κ)).prod
    ((r.active.gains.bound.moderate r.active.above).prod (hu.moderate r.active.above))
  have t := ((Compare.same (Tame.const mr)).prod (r.signal_compare W)).post
    (r.tame_coast W hu) r.active.error_tiny
  exact t.congr (Eventually.of_forall fun _ => ⟨coast_report .., rfl⟩)

public lemma estimates : Estimates l h g x where
  exact := (r.reset_and_exact W).mono fun _ => And.left
  dz := r.dz_iso W
  z := r.z_tame W
  showEllipse := r.show_tame W
  unshow := r.unshow_tame W
  straight := (r.joint W).snd.congr (Eventually.of_forall fun _ => ideal_straight ..)

lemma error (hc : CountNear l h g n) :
    Tame 3 l (scale h) x (fun i z =>
      render (h i).gain ((h i).prediction (n i) z) - (h i).straight ((h i).count (n i)) z)
      (errorScale h) := by
  refine (r.port W hc).error.snd.congr (Eventually.of_forall fun p => ?_)
  rw [← ideal_straight, report]; rfl

lemma variation (hc : CountNear l h g n) :
    Tiny l (scale h) (fun i => ((h i).report (n i) (x i)).1 - (h i).mark (g i)) := by
  have ht := (r.port W hc).tiny r.active.error_tiny
  have hu := (r.center.joint W).tiny (x' := fun i => ((h i).count (n i), x i)) (Tiny.prod hc r.tiny)
  refine (ht.trans hu).fst.congr ?_
  filter_upwards [r.active.dep_tendsto.eventually W.layouts.exact,
    r.active.centered W, r.mem] with i e c hg
  exact congrArg (_ - ·) (ideal_ref e c hg)

end Near

def front (x : Signal P.D) := ⟪axis _ 0, x.2.1.2.1⟫

lemma front_eq (h : P.Half s) (n : ℕ) (x : Args P.D) :
    ⟪axis _ 0, (h.prediction n x).1.1.n⟫ = front (P := P) (h.signal x) := by
  rw [prediction_def]
  rfl

lemma Near.front_pred (r : Near l h g x) (W : Setup P) (n : α → ℕ) :
    ∀ᶠ i in l, 0 < ⟪axis _ 0, ((h i).prediction (n i) (x i)).1.1.n⟫ := by
  simp only [front_eq]
  have ht := (r.signal_compare W).tiny r.active.error_tiny
  refine (transfer (design h)).mp ?_
  filter_upwards [r.frames W, ht.fibers r.active.above] with u f ht
  obtain ⟨f⟩ := f
  have ts := tendsto_of_sub_tendsto ht f.baseline
  rw [Kit.expect] at ts
  exact (tendsto_const_nhds.inner ts.snd_nhds.fst_nhds.snd_nhds.fst_nhds).eventually
    (lt_mem_nhds f.good.front)

/-!
## Clearance and application domain

Pointwise geometry first. At the mark:
* initial gaps from the layout cap on sticking gaps,
* along-path gaps from layout clearance (including not yet reaching target).
These transfer with slack. The clearance `δ = u⁻¹` is less than layout
relief but not tiny on our scale; thus the slack suffices even there.
-/

open Set

lemma collapse_cases {E : Type} {i : Option E} {j k : Option (Option E)}
    (h : j ≠ k) (he : Y.collapse i j = Y.collapse i k) :
    (j = Y.traveler ∧ k = Y.station i) ∨ (j = Y.station i ∧ k = Y.traveler) := by
  induction j using Y.cases_split <;> induction k using Y.cases_split <;>
    simp only [Y.collapse_station, Y.collapse_traveler] at he
  · exact (h rfl).elim
  · exact he.symm ▸ Or.inl ⟨rfl, rfl⟩
  · exact he ▸ Or.inr ⟨rfl, rfl⟩
  · exact (h (congrArg _ he)).elim

lemma exterior {E : Type} {i : Option E} {j k : Option (Option E)}
    (h : K.Exterior i j k) : Y.collapse i j ≠ Y.collapse i k :=
  fun he => (collapse_cases h.1 he).elim h.2.1 h.2.2

abbrev Index (P : Problem) := Option (Option P.D.Ext)

def gap {κ : Type} [Fintype κ] {d : ℕ} (j k : Option κ) :
    Y κ d →L[ℝ] V d := Y.gap j - Y.gap k

def path (P : Problem) (d : PathData P) (τ : ℝ) :=
  Y.free P.sep (d.2 * τ) d.1

lemma width {κ : Type} [Fintype κ] {d : ℕ} (hd : d = 2 ∨ d = 3)
    {g : Gr d} (hg : g ∈ box d) (y : Y κ d) (j k : Option κ) :
    ‖gap j k y‖ ≤ 2 * ‖gap j k (g.act y)‖ := by
  have hp : 1 ≤ 2 * g.lengthFactor := by
    unfold Gr.lengthFactor
    est [(mem_box.mp hg).2.1, (mem_box.mp hg).2.2]
  rw [Gr.act_apply, gap, sub_apply, sub_apply,
    Y.gap_act, Y.gap_act, ← map_sub, (g.isRot_Q hd).isOrth.norm_map,
    Y.gap_scale, Y.gap_scale, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (positive hg).lengthFactor.le, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hp

lemma clock {d : ℕ} (g : Gr d) (s : Side) (t u : ℝ) :
    s.time (g.timeFactor * t / 2) * u * g.sigma =
      g.lengthFactor * s.time (t * (u/2)) := by
  unfold Gr.lengthFactor Gr.timeFactor
  cases s <;> unfold Side.time <;> dsimp only <;> vector

section
variable {h : P.Half s} {g : Gr P.D.d}

lemma mark_path (τ : ℝ) :
    path P (h.mark g).2 τ = g.act (h.q.path s (τ/2)) := by
  dsimp only [path, mark]
  rw [Gr.act_apply, Y.free_act, Y.free_scale _ (clock g ..), Gr.act_apply]
  rfl

variable {j k : Index P}

lemma start_mark (e : h.q.Exact) (hg : g ∈ box P.D.d)
    (ext : K.Exterior h.q.site j k) :
    (P.layoutCap h.q.k)⁻¹ ≤ 2 * ‖gap j k (h.mark g).2.1‖ := by
  refine le_trans ?_ (width P.D.hd hg (h.q.startSites s) j k)
  rw [gap, sub_apply, Query.startSites, Y.gap_split P.sepMass_pos,
    Y.gap_split P.sepMass_pos]
  exact (e.cap s).gap (exterior ext)

lemma path_mark {C} (c : h.q.Clear C) (hg : g ∈ box P.D.d)
    (ext : K.Exterior h.q.site j k) {τ : ℝ} (ht : τ ∈ Icc 0 1) :
    min C⁻¹ h.q.relief ≤ 2 * ‖gap j k (path P (h.mark g).2 τ)‖ := by
  rw [mark_path]
  refine le_trans ?_ (width P.D.hd hg _ j k)
  by_cases he : Y.collapse (h.q.across s).site j = Y.collapse (h.q.across s).site k
  · apply min_le_of_left_le
    have hτ := c.target s (τ := τ/2) (by est [ht.2])
    rcases collapse_cases ext.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hτ
    · rwa [gap, sub_apply, norm_sub_rev]
  · exact min_le_of_right_le (c.apart s (exterior ext) he _)
end

abbrev cap (h : P.Half s) := P.layoutCap h.q.k

structure Margin (h : P.Half s) (C : ℝ) : Prop where
  large : h.permit.C ≤ h.q.L
  pos : 0 < h.clearance
  cap : 8 * h.clearance ≤ h.cap⁻¹
  trail : 4 * h.clearance ≤ min C⁻¹ h.q.relief
  room : 1 ≤ h.q.L * h.clearance ^ 6

structure Close (P : Problem) (δ : ℝ) (p q : Record P) : Prop where
  count : |p.1.1 - q.1.1| ≤ δ
  stick : ‖p.1.2 - q.1.2‖ ≤ δ
  trail (j k : Index P) {τ} (ht : τ ∈ Icc 0 1) :
    ‖gap j k (path P p.2 τ) - gap j k (path P q.2 τ)‖ ≤ δ

section
variable {h : P.Half s} {g : Gr P.D.d} {C : ℝ}
  (hs : Terminal.Sound h.q h.p s h.dispatch) (m : Margin h C)
  (e : h.q.Exact) (hg : g ∈ box P.D.d)

include hs in
lemma permit_large : 4 * h.permit.j⁻¹ ≤ h.cap⁻¹ := by
  est [show 4 * h.cap ≤ h.permit.j from hs.large,
    show 0 < h.cap from P.layoutCap_pos _]

include m in
lemma width_le : h.clearance ≤ 1 := by
  est [m.cap, show 1 ≤ h.cap from P.one_le_layoutCap _]

lemma path_zero (P : Problem) (p : PathData P) : path P p 0 = p.1 := by
  rw [path, mul_zero, Y.free_zero]

include hs m e hg

lemma bounded {p} (z : Close P h.clearance p (h.mark g)) :
    ‖p.1.2‖ < h.permit.j ∧ p.1.1 ∈ Ioo h.permit.j⁻¹ h.permit.j := by
  have t := e.capped s g (subset_box _ hg)
  have lo : h.cap⁻¹ ≤ 2 * (h.mark g).1.1 := by
    dsimp only [mark]
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact t.wind.1
  have hi : 2 * (h.mark g).1.1 ≤ h.cap := by
    dsimp only [mark]
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact t.wind.2
  have hn : ‖(h.mark g).1.2‖ ≤ h.cap := t.norm
  have hl : 4 * h.cap ≤ h.permit.j := hs.large
  have cp : 1 ≤ h.cap := P.one_le_layoutCap _
  exact ⟨by est [hn, hl, cp, width_le m, z.stick],
    by est [lo, permit_large hs, m.cap, m.pos, z.count],
    by est [hi, hl, cp, width_le m, z.count]⟩

lemma clear (c : h.q.Clear C) {p} (z : Close P h.clearance p (h.mark g)) :
    K.Clear h.q.site P.sep p.2.1 p.2.2 h.permit.j h.clearance := by
  constructor
  · intro j k ext
    have w : h.cap⁻¹ ≤ 2 * ‖gap j k (h.mark g).2.1‖ := start_mark e hg ext
    have b := z.trail j k (left_mem_Icc.mpr zero_le_one)
    rw [path_zero, path_zero] at b
    change _ < ‖gap j k p.2.1‖
    est [w, b, permit_large hs, m.cap, m.pos]
  · intro j k ext t ht
    rw [← segment_eq_uIcc, segment_eq_image] at ht
    obtain ⟨τ, hτ, rfl⟩ := ht
    beta_reduce
    rw [smul_zero, zero_add, smul_eq_mul, mul_comm]
    change _ ≤ ‖gap j k (path P p.2 τ)‖
    est [m.trail, path_mark c hg ext hτ, z.trail j k hτ]

lemma pass {x : Args P.D} {n : ℕ} (hx : h.call x ∈ h.dispatch.good)
    (c : h.q.Clear C) (z : Close P h.clearance (h.report n x).1 (h.mark g)) :
    h.Allowed n x := by
  have sound := hs.at_good hx
  have b := bounded hs m e hg z
  have k := clear hs m e hg c z
  rw [report] at b
  rw [report, prediction_def] at k
  exact ⟨sound.cone, sound.bounded, b.1, m.large, b.2, ⟨m.pos, width_le m⟩, m.room, k⟩

end

/-! ### Transferring tiny variations along straight lines -/

section
variable {a δ : α → ℝ} {p q : α → PathData P}

def drift (d : PathData P) := d.2 • Y.drift P.sep d.1

lemma gap_path (d : PathData P) (τ : ℝ) (j k : Index P) :
    gap j k (path P d τ) = gap j k d.1 + τ • gap j k (drift d) := by
  rw [path, Y.free_apply, drift]
  vector

variable (hu : ModUnit l a δ) (hs : ∀ᶠ i in l, 0 < δ i)
include hu hs

lemma slack {E : Type} [NormedAddCommGroup E] {f : α → E} (h : Tiny l a f) :
    ∀ᶠ i in l, ‖f i‖ ≤ δ i / 2 := by
  growth [h, hu, hs]

lemma gap_error (hp : Moderate l a p) (he : Tiny l a (fun i => p i - q i)) :
    ∀ᶠ i in l, ∀ (j k : Index P), ∀ τ ∈ Icc (0:ℝ) 1,
      ‖gap j k (path P (p i) τ) - gap j k (path P (q i) τ)‖ ≤ δ i := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  have t := Tame.id (k := 1) hp
  have d : Tame 1 l a p (fun _ => drift) := t.snd.smul (t.fst.clm _)
  filter_upwards [slack hu hs ((t.fst.clm (gap j k)).tiny he.symm).symm,
    slack hu hs ((d.clm (gap j k)).tiny he.symm).symm] with i h₁ h₂ τ hτ
  rw [gap_path, gap_path, add_sub_add_comm, ← smul_sub]
  exact (norm_add_le ..).trans (by rw [norm_smul]; est [h₁, h₂, hτ.1, hτ.2])

lemma close {p q : α → Record P}
    (hp : Moderate l a p) (he : Tiny l a (fun i => p i - q i)) :
    ∀ᶠ i in l, Close P (δ i) (p i) (q i) := by
  filter_upwards [gap_error hu hs hp.snd he.snd, slack hu hs he.fst.fst,
    slack hu hs he.fst.snd, hs] with i ht hc hd hs
  have h : δ i / 2 ≤ δ i := half_le_self hs.le
  exact ⟨hc.trans h, hd.trans h, fun j k _ => ht j k _⟩

end

/-! ### Application domain -/

variable (r : Near l h g x) (W : Setup P)
include W

lemma Active.margins (a : Active l h) :
    ∀ᶠ i in l, ∃ C, (h i).q.Clear C ∧ (h i).Margin C := by
  have room : ∀ᶠ q in P.queries, 1 ≤ q.L * q.u⁻¹ ^ 6 := by
    growth [P.sep_u_a, P.sep_a_L, @Query.L_pos P, @Query.u_pos P]
  have level : ∀ᶠ q in P.queries, 4 * q.u⁻¹ ≤ q.relief := by
    unfold Query.relief
    growth [P.above_u.tendsto]
  obtain ⟨C, hC⟩ := W.layouts.clear
  obtain ⟨B, hB⟩ := a.permit_bound W Permit.C
  have u := P.above_u.comp_tendsto a.query
  filter_upwards [a.query.eventually hC, hB, a.query.eventually room,
    a.query.eventually level, a.query.eventually (P.above_L B),
    u (fun o => 4 * C o.k), u (fun o => 8 * P.layoutCap o.k)] with i hc hb hr ht hl h₄ h₈
  have aux {K D : ℝ} (hk : 0 < K) (hd : D * K < (h i).q.u) :
      D * (h i).clearance ≤ K⁻¹ := by
    unfold clearance
    est [hk, hd, (h i).q.u_pos]
  exact ⟨_, hc, (le_abs_self _).trans (hb.trans hl.le), inv_pos.mpr (h i).q.u_pos,
    aux (P.layoutCap_pos _) h₈, le_min (aux (zero_lt_one.trans_le hc.one) h₄) ht, hr⟩

include r

lemma Near.allowed (hc : CountNear l h g n) :
    ∀ᶠ i in l, (h i).Allowed (n i) (x i) := by
  have mp := ((r.port W hc).other r.active.error_tiny).moderate
  have cz := close r.active.clearance_unit
    (Eventually.of_forall fun i => inv_pos.mpr (h i).q.u_pos) mp.fst (r.variation W hc)
  filter_upwards [r.active.sound W, r.active.margins W, r.active.centered W, r.mem,
    r.call_good W, cz] with i hs hm c hg hx z
  obtain ⟨_, clear, m⟩ := hm
  exact pass hs m c.exact hg hx clear z

public lemma Near.launch_estimates (hc : CountNear l h g n) :
    LaunchEstimates l h g x n where
  allowed := r.allowed W hc
  front := r.front_pred W n
  reset := (r.reset_and_exact W).mono fun _ => And.right
  launch := r.launch_tame W
  error := r.error W hc
  duration := by
    have := (r.variation W hc).snd.snd
    simp only [report] at this
    exact this

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
