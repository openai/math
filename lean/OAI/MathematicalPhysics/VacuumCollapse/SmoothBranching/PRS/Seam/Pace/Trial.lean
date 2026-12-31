module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace.Pace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Pacing the local correction

In this file we work at a positive infinitesimal pace p; paths near
the reference station path are parametrized by an infinitesimal
trial z, in a weighted sup norm. We show their scaled residuals are
also infinitesimal (even with past exponential charge) and derive
a uniform Lipschitz bound against a future-localized seminorm.

The weight has a slowly changing tilt at the right; this is where
we'll use the tilted-mode hypothesis, and at infinity smoothing
alone. We aim for exact stationarity beyond a finite (hyperreal)
time. The weight doesn't itself force this; we'll impose that trials
vanish on the end.

Finally reduce to solvency: the ability to pay compact targets to
fixed small error. This includes a geometric iteration and a
compactification by a single Picard step.

Part of the proof of `Pace.Solver` (cf. PRS I.D.6–7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra.Extensions
open scoped RealArith

open Filter Set Topology Ultra
open scoped FastInstances FastInstances.Normed

abbrev Path (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction ℝ E

namespace Fast

variable (E : Type) [NormedAddCommGroup E]

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup (Path E) := by infer_instance
@[reducible] scoped instance (priority := 1001) [NormedSpace ℝ E] : NormedSpace ℝ (Path E) :=
  by infer_instance

end Fast

open scoped Fast

/-! ## Scalar and vector estimates -/

variable {E : Type} [NormedAddCommGroup E] {x y : Hy E} {r d : Hy ℝ}

def Tiny (x : Hy E) : Prop := Near (𝓝 0) x
def Modest (x : Hy E) : Prop := ∃ C : ℝ, 0 < C ∧ Ev (‖x‖ ≤ C)

lemma Modest.of_near {a : E} (h : Near (𝓝 a) x) : Modest x := by
  obtain ⟨C, hC, h⟩ := h.bounded
  exact ⟨C, hC, h.mono fun hx => hx.le⟩

lemma Modest.const (x : E) : Modest x := .of_near (.const _)

lemma Modest.near [ProperSpace E] (h : Modest x) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨_, _, h⟩ := h
  exact exists_near_of_norm_le h

lemma Modest.add (h : Modest x) (g : Modest y) : Modest (x+y) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, g⟩ := g
  refine ⟨C+D, add_pos hC hD, ?_⟩
  filter_upwards [h, g] with _ hx hy using (norm_add_le ..).trans (add_le_add hx hy)

lemma Modest.eval {f : Hy (Path E)} (h : Modest f) (s : Hy ℝ) : Modest (f s) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, h.mono fun hf => (f.norm_coe_le_norm _).trans hf⟩

lemma Modest.smul [NormedSpace ℝ E] (h : Modest r) (g : Modest x) : Modest (r • x) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, g⟩ := g
  refine ⟨C*D, mul_pos hC hD, ?_⟩
  filter_upwards [h, g] with _ hr hx
  exact (norm_smul_le ..).trans (mul_le_mul hr hx (norm_nonneg _) hC.le)

lemma Tiny.near (h : Tiny x) : Near (𝓝 0) x := h
lemma Tiny.zero : Tiny (E := E) 0 := Near.const _
lemma Tiny.modest (h : Tiny x) : Modest x := .of_near h
lemma Tiny.strict (h : Tiny r) : r ≺ 1 := near_zero_iff.mp h
lemma Tiny.norm (h : Tiny x) : Tiny ‖x‖ := tendsto_zero_iff_norm_tendsto_zero.mp h

lemma Tiny.congr (h : Tiny x) (g : Ev (x = y)) : Tiny y := h.near.congr g

lemma Tiny.lt (h : Tiny r) {a : ℝ} (ha : 0 < a) : Ev (r < a) :=
  h.near.ev_lt (.const _) ha

lemma Tiny.le (h : Tiny r) {a : ℝ} (ha : 0 < a) : Ev (r ≤ a) := (h.lt ha).mono fun h => h.le

lemma Tiny.squeeze (h : Tiny r) (g : Ev (‖x‖ ≤ r)) : Tiny x :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun _ => norm_nonneg _) g

lemma Tiny.eval {f : Hy (Path E)} (h : Tiny f) (s : Hy ℝ) : Tiny (f s) :=
  h.norm.squeeze (Ev.of_forall (f.norm_coe_le_norm _))

lemma Tiny.add (h : Tiny x) (g : Tiny y) : Tiny (x+y) := by
  unfold Tiny; exact add_zero (0 : E) ▸ h.near.add g.near

lemma Tiny.sub (h : Tiny x) (g : Tiny y) : Tiny (x-y) := by
  unfold Tiny; exact sub_zero (0 : E) ▸ h.near.sub g.near

lemma Tiny.mul (h : Tiny r) (g : Modest d) : Tiny (r*d) := by
  obtain ⟨a, g⟩ := g.near
  unfold Tiny; exact zero_mul a ▸ h.near.mul g

lemma Tiny.const_mul (h : Tiny r) (a : ℝ) : Tiny (a*r) := by
  unfold Tiny; exact mul_zero a ▸ (Near.const a).mul h.near

lemma Tiny.smul [NormedSpace ℝ E] (h : Tiny r) (g : Modest x) : Tiny (r • x) := by
  obtain ⟨C, _, g⟩ := g
  apply (h.norm.mul (.const C)).squeeze
  exact g.mono fun gx => (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left gx (norm_nonneg _))

lemma Tiny.shift (h : Tiny (y-x)) {a : E} (g : Near (𝓝 a) x) : Near (𝓝 a) y := by
  have h := h.near.add g
  simpa only [zero_add, sub_add_cancel] using h

lemma tiny_diff {a : E} (h : Near (𝓝 a) x) (g : Near (𝓝 a) y) : Tiny (x-y) := by
  unfold Tiny; exact sub_self a ▸ h.sub g

structure Faint (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  tiny : Tiny d

lemma Faint.mul (h : Faint d) (g : Modest r) (hr : Ev (0 < r)) : Faint (d*r) :=
  ⟨(h.pos.and hr).mono fun h => mul_pos h.1 h.2, h.tiny.mul g⟩

/-- Two simple forms of countable saturation. -/
lemma castBack (P : Hy (ℝ → Prop)) (h : ∀ d : Hy ℝ, Faint d → Ev (P d)) :
    ∃ d : ℝ, 0 < d ∧ Ev (P d) := by
  obtain ⟨s, hs, H⟩ := exists_set_of_near (l := 𝓝[>] 0) P fun d hd =>
    h d ⟨hd.mem_of_within, hd.of_within⟩
  obtain ⟨d, hd, hd'⟩ := Eventually.exists (inter_mem hs self_mem_nhdsWithin)
  exact ⟨d, hd', H.mono fun h => h d hd⟩

lemma castOut (P : Hy (ℝ → Prop)) (h : ∀ d : ℝ, 0 < d → Ev (P d)) :
    ∃ d : Hy ℝ, Faint d ∧ Ev (P d) := by
  by_contra! hh
  obtain ⟨d, hd, h'⟩ := castBack (fun d => ¬ P d) fun d hd => ev_not.mpr (hh d hd)
  exact ev_not.mp h' (h d hd)

lemma ev_split (P : Hy Prop) : Ev P ∨ Ev (¬ P) :=
  ev_or.mp (.of_forall (em _))

lemma ev_order (s t : Hy ℝ) : Ev (s ≤ t) ∨ Ev (t ≤ s) :=
  ev_or.mp (.of_forall (le_total _ _))

lemma near_large {s : Hy ℝ} (h : ¬ Modest s) (hs : Ev (0 ≤ s)) : Near atTop s := by
  refine near_atTop.mpr fun a => ?_
  rcases ev_order a s with ha|ha
  · exact ha
  exfalso
  refine h ⟨max 1 a, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [ha, hs] with _ ha hs
  rw [Real.norm_of_nonneg hs]
  exact ha.trans (le_max_right ..)

/-! ## The moving frame -/

def station (p s : ℝ) := clip (p*s)
def tilt (p s : ℝ) := max 0 (p*s-1)
def logW (p s : ℝ) := p*s - tilt p s ^ 2 / (2*p) - 2
def weight (p s : ℝ) := Real.exp (logW p s)

abbrev Stage := ℝ × ℝ
def stages : Set Stage := Icc (-1) 1 ×ˢ Icc 0 1
def progress (p s : ℝ) : Stage := (station p s, (1 + tilt p s)⁻¹)
def End (p s : ℝ) : Prop := 1 ≤ p*s ∧ (progress p s).2 ≤ p

lemma stages_compact : IsCompact stages := isCompact_Icc.prod isCompact_Icc

section
variable (p s t : ℝ)

lemma tilt_nn : 0 ≤ tilt p s := le_max_left ..

lemma weight_pos : 0 < weight p s := Real.exp_pos _

lemma weight_cont : Continuous (weight p) := by unfold weight logW tilt; fun_prop
lemma station_cont : Continuous (station p) := by unfold station clip; fun_prop

lemma progress_cont : Continuous (progress p) :=
  (station_cont p).prodMk <| (continuous_const.add (by unfold tilt; fun_prop)).inv₀
    (fun s => (add_pos_of_pos_of_nonneg zero_lt_one (tilt_nn p s)).ne')

lemma station_mem : station p s ∈ Icc (-1) 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

lemma progress_mem : progress p s ∈ stages :=
  ⟨station_mem p s, inv_nonneg.mpr (by rarith [tilt_nn p s]), inv_le_one_of_one_le₀
    (by rarith [tilt_nn p s])⟩

variable {p s t}

lemma station_first (h : p*s ≤ -1) : station p s = -1 :=
  max_eq_left ((min_le_left ..).trans h)

lemma station_last (h : 1 ≤ p*s) : station p s = 1 := by
  rw [station, clip, min_eq_right h]; norm_num

lemma End.mono (h : End p s) (hp : 0 < p) (ht : s ≤ t) : End p t := by
  have h' := mul_le_mul_of_nonneg_left ht hp.le
  have ha : tilt p s ≤ tilt p t := max_le_max le_rfl (sub_le_sub h' le_rfl)
  exact ⟨h.1.trans h', (inv_anti₀ (by rarith [tilt_nn p s]) (add_le_add le_rfl ha)).trans h.2⟩

lemma end_late (hp : 0 < p) : ∀ᶠ s in atTop, End p s := by
  filter_upwards [eventually_ge_atTop ((1+p⁻¹)/p)] with s hs
  have hs := (div_le_iff₀ hp).mp hs
  refine ⟨by rarith [hs, inv_pos.mpr hp], ?_⟩
  change (1 + max 0 (p*s-1))⁻¹ ≤ p
  refine (inv_anti₀ (inv_pos.mpr hp) ?_).trans (inv_inv _).le
  rarith [hs, le_max_right 0 (p*s-1)]

lemma weight_le (hp : 0 < p) (h : p ≤ 1) : weight p s ≤ 1 := by
  rw [weight, Real.exp_le_one_iff, logW]
  have h₁ : p*s-1 ≤ tilt p s := le_max_right ..
  have h₂ : tilt p s - p/2 ≤ tilt p s ^ 2 / (2*p) := by
    rw [le_div_iff₀ (by positivity)]
    rarith [sq_nonneg (tilt p s-p)]
  rarith [h₁, h₂, h]

lemma logW_tangent (hp : 0 < p) (s t : ℝ) :
    logW p t - logW p s ≤ (p - tilt p s)*(t-s) := by
  have h : 2*p*tilt p s*(t-s) ≤ tilt p t ^ 2 - tilt p s ^ 2 := by
    unfold tilt
    rcases max_choice 0 (p*s-1) with h|h
    · rw [h]
      rarith [sq_nonneg (max 0 (p*t-1))]
    · rarith [sq_nonneg (max 0 (p*t-1)-max 0 (p*s-1)),
        (le_max_left 0 (p*s-1))*(le_max_right 0 (p*t-1)),
        h*(max 0 (p*s-1))]
  unfold logW
  field_simp
  rarith [h]

lemma weight_growth (hp : 0 < p) (hst : s ≤ t) :
    weight p t ≤ weight p s * Real.exp (p*(t-s)) := by
  rw [weight, weight, ← Real.exp_add, Real.exp_le_exp]
  rarith [logW_tangent hp s t, (tilt_nn p s)*hst]

lemma progress_bound : ‖progress p t - progress p s‖ ≤ ‖p*(t-s)‖ := by
  rw [mul_sub, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact (abs_max_sub_max_le_max ..).trans <| max_le (by simp) <|
      (abs_min_sub_min_le_max ..).trans (max_le le_rfl (by simp))
  · have a := tilt_nn p s
    have b := tilt_nn p t
    change |(1 + tilt p t)⁻¹ - (1 + tilt p s)⁻¹| ≤ _
    rw [inv_sub_inv (by rarith [b]) (by rarith [a]), abs_div]
    refine (div_le_self (abs_nonneg _) (le_trans ?_ (le_abs_self _))).trans ?_
    · rarith [a, b, a*b]
    rw [add_sub_add_left_eq_sub, abs_sub_comm]
    refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_right]

end

/-- An observation at stage g. Finite tilts correspond to g.2 ≠ 0. -/
def At (p s : Hy ℝ) (g : Stage) := Near (𝓝 g) (progress p s)
def slope (g : Stage) := g.2⁻¹ - 1

variable {p s t : Hy ℝ} {g : Stage}

lemma exists_at (p s : Hy ℝ) : ∃ g, At p s g := by
  obtain ⟨g, -, h⟩ := stages_compact.exists_near (Ev.of_forall (progress_mem p s))
  exact ⟨g, h⟩

lemma At.near (h : At p s g) : Near (𝓝 g) (progress p s) := h

lemma At.mem (h : At p s g) : g ∈ stages :=
  h.near.closed stages_compact.isClosed (.of_forall (progress_mem p s))

lemma At.shift (h : At p s g) (hp : Faint p) (ht : Modest (t-s)) : At p t g :=
  ((hp.tiny.mul ht).norm.squeeze (.of_forall progress_bound)).shift h.near

lemma At.add (h : At p s g) (hp : Faint p) (ht : Modest t) : At p (s+t) g :=
  h.shift hp (by simpa using ht)

lemma At.tilt (h : At p s g) (hg : g.2 ≠ 0) : Near (𝓝 (slope g)) (tilt p s) :=
  ((h.near.snd.inv hg).sub (.const 1)).congr <| Ev.of_forall (by simp [progress])

lemma At.slopes (h : At p s g) (hg : g.2 ≠ 0) :
    0 ≤ slope g ∧ (slope g = 0 ∨ g.1 = 1) := by
  refine ⟨(Near.const 0).le (h.tilt hg) (.of_forall (tilt_nn ..)), ?_⟩
  rcases ev_order 1 (p*s) with e|e
  · exact Or.inr (h.near.fst.eq_of_const (e.mono fun h => station_last h))
  · exact Or.inl ((h.tilt hg).eq_of_const (e.mono fun h => max_eq_left (sub_nonpos.mpr h)))

lemma At.ratio (h : At p s g) (hp : Faint p) (hg : g.2 ≠ 0) {u : ℝ}
    (ht : Near (𝓝 u) (t-s)) :
    Near (𝓝 (Real.exp (-slope g*u))) (weight p t / weight p s) := by
  have n := hp.tiny.near
  have l := (n.sub ((h.shift hp (.of_near ht)).tilt hg)).mul ht
  have r := (n.sub (h.tilt hg)).mul ht
  have a : Near (𝓝 ((0 - slope g)*u)) (logW p t - logW p s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l.tendsto r.tendsto ?_ ?_
    · filter_upwards [hp.pos] with _ hp
      rarith [logW_tangent hp t s]
    · filter_upwards [hp.pos] with _ hp using logW_tangent hp s t
  simpa only [zero_sub, Real.exp_sub, weight] using a.map_nhds Real.continuous_exp.continuousAt

lemma At.drop (h : At p s g) (hp : Faint p) (hg : g.2 = 0) :
    ∃ d : Hy ℝ, Faint d ∧ Tiny (weight p (s+d) / weight p s) := by
  obtain ⟨d, hd, hw⟩ := castOut (fun d => ‖weight p (s+d) / weight p s‖ ≤ d) (by
    intro d hd
    let b := max 1 (1 - Real.log d / d)
    have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
    have q := h.near.snd.ev_lt (.const ((1+b)⁻¹)) (by rw [hg]; positivity)
    filter_upwards [q, hp.pos, hp.tiny.le zero_lt_one] with _ h p0 p1
    have ha : b ≤ Pace.tilt p s := by
      have a : (1 + Pace.tilt p s)⁻¹ ≤ (1+b)⁻¹ := h.le
      exact le_of_add_le_add_left
        ((inv_le_inv₀ (by rarith [tilt_nn p s]) (by positivity)).mp a)
    rw [weight, weight, ← Real.exp_sub, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.le_log_iff_exp_le hd]
    have a : p - Pace.tilt p s ≤ Real.log d / d := by
      rarith [p1, (le_max_right 1 _).trans ha]
    rarith [logW_tangent p0 s (s+d), (le_div_iff₀ hd).mp a])
  exact ⟨d, hd, hd.tiny.squeeze hw⟩

lemma At.last (h : At p s g) (hp : Faint p) (he : Ev (End p s)) : g.2 = 0 :=
  le_antisymm (h.near.snd.le hp.tiny.near (he.mono fun h => h.2)) h.mem.2.1

lemma Faint.small (hp : Faint p) (s : Hy ℝ) : Ev (weight p s ≤ 1) := by
  filter_upwards [hp.pos, hp.tiny.le zero_lt_one] using fun _ => weight_le

lemma Faint.weighted (hp : Faint p) (hd : Faint d) (s : Hy ℝ) : Faint (d*weight p s) :=
  hd.mul ⟨1, zero_lt_one, (hp.small s).mono fun h => (Real.norm_of_nonneg (weight_pos p s).le).le.trans h⟩
    (.of_forall (weight_pos ..))

/-! ## Trials -/

def Ends (p : ℝ) (z : Path E) : Prop := ∀ s, End p s → z s = 0

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Setup (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  M : Model X Y
  c : ℝ
  works : M.Works c
  p : Hy ℝ
  faint : Faint p

def state (M : Model X Y) (p : ℝ) (z : Path (X × Y)) (s : ℝ) : Point X Y :=
  (station p s, M.arc (station p s) + weight p s • z s)

lemma state_sub (M : Model X Y) (p : ℝ) (z z' : Path (X × Y)) (s : ℝ) :
    state M p z s - state M p z' s = (0, weight p s • (z s - z' s)) :=
  Prod.ext (sub_self _) (by simp [state, smul_sub])

lemma state_norm (M : Model X Y) (p : ℝ) (z z' : Path (X × Y)) (s : ℝ) :
    ‖state M p z s - state M p z' s‖ = weight p s * ‖z s - z' s‖ := by
  rw [state_sub, Prod.norm_def]
  simp [norm_smul, abs_of_pos (weight_pos p s)]
  exact mul_nonneg (weight_pos p s).le (norm_nonneg _)

lemma state_zero (M : Model X Y) (p s : ℝ) :
    state M p 0 s = M.point (station p s) := by simp [state, Model.point]

namespace Setup

variable (S : Setup X Y) {z z' : Hy (Path (X × Y))}

/-! The reference path freezes; so do infinitesimal trials. -/

lemma point_near (hs : At S.p s g) :
    Near (𝓝 (S.M.point g.1)) (S.M.point (station S.p s)) :=
  hs.near.fst.prodMk ((hs.near.fst.within (.of_forall (station_mem ..))).map (S.works.arc _ hs.mem.1))

lemma frozen (hz : Tiny z) (hs : At S.p s g) :
    Window (state S.M S.p z) s (fun _ => S.M.point g.1) := by
  intro u r hr
  refine Tiny.shift ?_ (S.point_near (hs.add S.faint (.of_near hr)))
  refine (hz.eval (s+r)).norm.squeeze ?_
  filter_upwards [S.faint.small (s+r)] with _ hw
  rw [← state_zero, state_norm, show (0 : Path (X × Y)) _ = 0 from rfl, sub_zero]
  exact mul_le_of_le_one_left (norm_nonneg _) hw

lemma slow (hz : Tiny z) : S.M.Slow (state S.M S.p z) where
  cont := Ev.of_forall <| (station_cont _).prodMk
    ((S.works.arc.comp_continuous (station_cont _) (station_mem _)).add
      ((weight_cont _).smul z.continuous))
  frozen s := by
    obtain ⟨g, hs⟩ := exists_at S.p s
    exact ⟨_, hs.mem.1, S.frozen hz hs⟩

lemma still (s : Hy ℝ) : S.M.Slow (fun _ => S.M.point (station S.p s)) where
  cont := Ev.of_forall continuous_const
  frozen t := by
    obtain ⟨g, hs⟩ := exists_at S.p s
    exact ⟨_, hs.mem.1, fun _ _ _ => S.point_near hs⟩

def raw [UIdx] (z : Path (X × Y)) (s : ℝ) :=
  (weight S.p s)⁻¹ • S.M.residual (state S.M S.p z) s

lemma raw_cont (hz : Tiny z) : Ev (Continuous (S.raw z)) := by
  have h := S.slow hz
  filter_upwards [h.cont, S.works.cont _ h] with _ hu hm
  exact ((weight_cont _).inv₀ fun s => (weight_pos ..).ne').smul (hu.snd.snd.sub hm)

end Setup

/-- Exact future profile bound (no external constant). -/
def Future (c : ℝ) (u v : ℝ → E) (s b : ℝ) : Prop :=
  ∀ t ≥ s, ‖u t - v t‖ ≤ b * Real.exp (c * (t-s))

lemma Future.now {c s b : ℝ} {u v : ℝ → E} (h : Future c u v s b) : ‖u s - v s‖ ≤ b := by
  simpa using h s le_rfl

lemma Future.nn {c s b : ℝ} {u v : ℝ → E} (h : Future c u v s b) : 0 ≤ b :=
  (norm_nonneg _).trans h.now

lemma Future.path {c : ℝ} (hc : 0 ≤ c) (u v : Path E) (s : ℝ) :
    Future c u v s ‖u-v‖ := fun _ ht =>
  ((u-v).norm_coe_le_norm _).trans <| le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr ht)))

lemma cost_of_future {c : ℝ} {u v : Hy (ℝ → E)} (h : Ev (Future c u v s d)) :
    Cost c u v s d := fun _ ht =>
  Bound.of_le (.of_forall (norm_nonneg _)) ((h.and ht).mono fun h => h.1 _ h.2)

namespace Setup

variable (S : Setup X Y) {z z' : Hy (Path (X × Y))}

def rate := S.c/2
lemma rate_pos : 0 < S.rate := half_pos S.works.pos

lemma future (h : Ev (Future S.rate z z' s d)) :
    Ev (Future S.c (state S.M S.p z) (state S.M S.p z') s (d*weight S.p s)) := by
  filter_upwards [h, S.faint.pos, S.faint.tiny.le S.rate_pos] with _ h hp hpr
  intro t ht
  rw [state_norm]
  refine (mul_le_mul (weight_growth hp ht) (h _ ht) (norm_nonneg _)
    (mul_nonneg (weight_pos ..).le (Real.exp_pos _).le)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm _ d]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg h.nn (weight_pos ..).le)
  unfold rate at *
  rarith [hpr*ht]

/-- The given external Lipschitz estimate for the update controls the
whole residual. -/
lemma residual_lip {u v : Hy (ℝ → Point X Y)} (hu : S.M.Slow u) (hv : S.M.Slow v)
    (h : Ev (Future S.c u v s d)) :
    ∃ C : ℝ, Ev (‖S.M.residual u s - S.M.residual v s‖ ≤ C * d) := by
  obtain ⟨C, -, hc⟩ := S.works.lip u v hu hv s d (cost_of_future h)
  refine ⟨1+C, ?_⟩
  filter_upwards [h, hc] with _ h hc
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg h.nn] at hc
  rw [Model.residual, Model.residual, sub_sub_sub_comm, add_mul, one_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ hc)
  exact (le_max_right ..).trans ((le_max_right ..).trans h.now)

lemma raw_station (hz : Tiny z)
    (h : Ev (Future S.c (state S.M S.p z)
      (fun _ => S.M.point (station S.p s)) s (d * weight S.p s))) :
    ∃ C : ℝ, Ev (‖S.raw z s‖ ≤ C * d) := by
  obtain ⟨C, h⟩ := S.residual_lip (S.slow hz) (S.still s) h
  refine ⟨C, h.mono fun h => ?_⟩
  rw [S.works.stationary _ (station_mem ..), Pi.zero_apply, sub_zero] at h
  rw [raw, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (weight_pos ..),
    inv_mul_le_iff₀ (weight_pos ..)]
  rarith [h]

lemma raw_lip (hz : Tiny z) (hz' : Tiny z') (h : Ev (Future S.rate z z' s d)) :
    ∃ C : ℝ, Ev (‖S.raw z s - S.raw z' s‖ ≤ C * d) := by
  obtain ⟨C, h⟩ := S.residual_lip (S.slow hz) (S.slow hz') (S.future h)
  refine ⟨C, h.mono fun h => ?_⟩
  rw [raw, raw, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (weight_pos ..),
    inv_mul_le_iff₀ (weight_pos ..)]
  rarith [h]

/-! ### At zero trial, even the normalized residual is infinitesimal -/

/-- If the selector moves, we have some exponential gain from localization
even after paying the weight (also far in the past). -/
lemma gain [UIdx] (hp : 0 < S.p) (hr : S.p ≤ S.rate) {s t : ℝ}
    (ht : s ≤ t) (hm : station S.p t ≠ station S.p s) :
    Real.exp (-3) * (1 + S.rate*(t-s)) ≤ weight S.p s * Real.exp (S.c*(t-s)) := by
  have st := mul_le_mul_of_nonneg_left ht hp.le
  have hs : S.p*s ≤ 1 := le_of_not_ge fun h =>
    hm ((station_last (h.trans st)).trans (station_last h).symm)
  have hu : -1 ≤ S.p*t := le_of_not_ge fun h =>
    hm ((station_first h).trans (station_first (st.trans h)).symm)
  rw [add_comm]
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
  rw [weight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, logW, tilt,
    max_eq_left (sub_nonpos.mpr hs)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  unfold rate at *
  rarith [hr*ht, hu]

lemma ref_future (s : Hy ℝ) (b : ℝ) (hb : 0 < b) :
    Ev (Future S.c (state S.M S.p 0) (fun _ => S.M.point (station S.p s)) s (b * weight S.p s)) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨g, hs⟩ := exists_at S.p s
  have q : 0 < b * Real.exp (-3) := by positivity
  suffices h : Ev (‖S.M.point (station S.p t) - S.M.point (station S.p s)‖ ≤
      b * Real.exp (-3) * (1 + S.rate*(t-s))) by
    filter_upwards [ht, h, S.faint.pos, S.faint.tiny.le S.rate_pos] with _ ht h hp hr
    rw [state_zero, mul_assoc]
    by_cases hm : station S.p t = station S.p s
    · rw [hm, sub_self, norm_zero]
      exact mul_nonneg hb.le (mul_nonneg (weight_pos ..).le (Real.exp_pos _).le)
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (S.gain hp hr ht hm) hb.le)
  by_cases hf : Modest (t-s)
  · have d := tiny_diff (S.point_near (hs.shift S.faint hf)) (S.point_near hs)
    filter_upwards [d.norm.le q, ht] with _ hd ht
    exact hd.trans (le_mul_of_one_le_right q.le
      (le_add_of_nonneg_right (mul_nonneg S.rate_pos.le (sub_nonneg.mpr ht))))
  · obtain ⟨g', gt⟩ := exists_at S.p t
    obtain ⟨C, -, hC⟩ := ((S.point_near gt).sub (S.point_near hs)).bounded
    have h := near_large hf (ht.mono fun h => sub_nonneg.mpr h)
    filter_upwards [hC, near_atTop.mp h (C/(b * Real.exp (-3) * S.rate))] with _ hc h
    rarith [hc, q, (div_le_iff₀ (mul_pos q S.rate_pos)).mp h]

lemma raw_ref (s : Hy ℝ) : Tiny (S.raw 0 s) := by
  obtain ⟨d, hd, h⟩ := castOut _ (S.ref_future s)
  obtain ⟨C, h⟩ := S.raw_station .zero h
  exact (hd.tiny.const_mul C).squeeze h

lemma raw_tiny (hz : Tiny z) (s : Hy ℝ) : Tiny (S.raw z s) := by
  obtain ⟨C, h⟩ := S.raw_lip hz .zero (.of_forall (Future.path S.rate_pos.le _ _ s))
  exact (((hz.sub .zero).norm.const_mul C).squeeze h).shift (S.raw_ref s)

lemma raw_late (hz : Tiny z) (he : Ev (Ends S.p z)) :
    Ev (∀ s, End S.p s → S.raw z s = 0) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  obtain ⟨C, h⟩ := S.raw_station (s := s) (d := 0) hz (by
    filter_upwards [he, hs, S.faint.pos] with _ he hs hp
    intro t ht
    have he' := hs.mono hp ht
    simp [state, station_last hs.1, station_last he'.1, he t he', Model.point])
  simpa using h

end Setup

/-! ### Putting the residual in path space -/

lemma path_le {f : Path E} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ s, ‖f s‖ ≤ C :=
  BoundedContinuousFunction.norm_le_of_nonempty

lemma tiny_path {f : Hy (Path E)} (h : ∀ s : Hy ℝ, Tiny (f s)) : Tiny f := by
  obtain ⟨d, hd, h⟩ := castOut (fun d => ∀ s, ‖f s‖ ≤ d) fun d hd =>
    ev_forall.mpr fun s => (h s).norm.le hd
  exact hd.tiny.squeeze (h.mono fun h => path_le.mpr h)

namespace Setup

variable (S : Setup X Y) {z z' : Hy (Path (X × Y))}

open Classical in
def G [UIdx] (z : Path (X × Y)) : Path Y :=
  if h : Continuous (S.raw z) ∧ ∀ s, ‖S.raw z s‖ ≤ 1 then
    .ofNormedAddCommGroup _ h.1 1 h.2
  else 0

lemma valid (hz : Tiny z) : Ev (∀ s, S.G z s = S.raw z s) := by
  have h : Ev (∀ s, ‖S.raw z s‖ ≤ 1) := ev_forall.mpr fun s => (S.raw_tiny hz s).norm.le zero_lt_one
  filter_upwards [S.raw_cont hz, h] with _ hc h
  intro s
  rw [G, dite_eq_left (show Continuous (S.raw z) ∧ _ from ⟨hc, h⟩)]
  rfl

lemma tiny (hz : Tiny z) : Tiny (S.G z) :=
  tiny_path fun s => (S.raw_tiny hz s).congr ((S.valid hz).mono fun h => (h s).symm)

lemma ends (hz : Tiny z) (he : Ev (Ends S.p z)) : Ev (Ends S.p (S.G z)) := by
  filter_upwards [S.valid hz, S.raw_late hz he] with _ h e
  exact fun s hs => (h s).trans (e s hs)

def Lip [UIdx] (R C : ℝ) : Prop :=
  ∀ z z' : Path (X × Y), ‖z‖ ≤ R → ‖z'‖ ≤ R → ∀ s d, Future S.rate z z' s d →
    ‖S.G z s - S.G z' s‖ ≤ C * d

lemma lip_exists : ∃ R : ℝ, 0 < R ∧ Ev (S.Lip R R⁻¹) := by
  apply castBack
  intro r hr
  refine ev_forall.mpr fun z => ev_forall.mpr fun z' =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hz' =>
      ev_forall.mpr fun s => ev_forall.mpr fun d => ev_imp.mpr fun h => ?_
  have tz := hr.tiny.squeeze hz
  have tz' := hr.tiny.squeeze hz'
  obtain ⟨C, hC⟩ := S.raw_lip tz tz' h
  filter_upwards [h, hC, S.valid tz, S.valid tz', hr.pos,
    (hr.tiny.const_mul C).le zero_lt_one] with _ h hC u v rp cr
  rw [u, v]
  rw [← one_div]
  exact hC.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ rp).mpr cr) h.nn)

def radius := S.lip_exists.choose
def cost := S.radius⁻¹
lemma radius_pos : 0 < S.radius := S.lip_exists.choose_spec.1
lemma cost_pos : 0 < S.cost := inv_pos.mpr S.radius_pos
lemma lip : Ev (S.Lip S.radius S.cost) := S.lip_exists.choose_spec.2

lemma lip_at (hz : Tiny z) (hz' : Tiny z') (h : Ev (Future S.rate z z' s d)) :
    Ev (‖S.G z s - S.G z' s‖ ≤ S.cost * d) := by
  filter_upwards [hz.norm.le S.radius_pos, hz'.norm.le S.radius_pos, S.lip, h]
    with _ hz hz' hl h using hl _ _ hz hz' _ _ h

lemma sup_lip :
    Ev (∀ z z', ‖z‖ ≤ S.radius → ‖z'‖ ≤ S.radius →
      ‖S.G z - S.G z'‖ ≤ S.cost * ‖z-z'‖) := by
  filter_upwards [S.lip] with _ hl
  exact fun _ _ hz hz' => path_le.mpr fun _ => hl _ _ hz hz' _ _ (Future.path S.rate_pos.le _ _ _)

lemma sup_lip_at (hz : Tiny z) (hz' : Tiny z') :
    Ev (‖S.G z - S.G z'‖ ≤ S.cost * ‖z-z'‖) := by
  filter_upwards [hz.norm.le S.radius_pos, hz'.norm.le S.radius_pos, S.sup_lip]
    with _ hz hz' h using h _ _ hz hz'

end Setup

/-! ## Improvement suffices -/

/-- The elementary iteration we'll use for residuals (and for linear lifts). -/
lemma descend [CompleteSpace E] {F : Type} [NormedAddCommGroup F] (g : E → F)
    {Z : Set E} (hZ : IsClosed Z) (h0 : 0 ∈ Z) {C R : ℝ} (hC : 0 ≤ C)
    (small : 2*C*‖g 0‖ ≤ R)
    (cont : ContinuousOn g {x | ‖x‖ ≤ R})
    (step : ∀ x ∈ Z, ‖x‖ ≤ R → ∃ y ∈ Z, ‖y-x‖ ≤ C*‖g x‖ ∧ ‖g y‖ ≤ ‖g x‖/2) :
    ∃ x ∈ Z, ‖x‖ ≤ 2*C*‖g 0‖ ∧ g x = 0 := by
  choose! f hf using step
  let a : ℕ → E := Nat.rec 0 fun _ => f
  have inv (n : ℕ) :
      a n ∈ Z ∧ ‖a n‖ + 2*C*‖g (a n)‖ ≤ 2*C*‖g 0‖ ∧ ‖g (a n)‖ ≤ ‖g 0‖ * (1/2)^n := by
    induction n with
    | zero => simp [a, h0]
    | succ n ih =>
      obtain ⟨hZ, hb, hg⟩ := ih
      obtain ⟨hZ, hd, hl⟩ := hf (a n) hZ (by rarith [hb, small, hC*(norm_nonneg (g (a n)))])
      change f (a n) ∈ _ ∧ ‖f (a n)‖ + 2*C*‖g (f (a n))‖ ≤ _ ∧ ‖g (f (a n))‖ ≤ _
      refine ⟨hZ, ?_, ?_⟩
      · rarith [norm_sub_norm_le (f (a n)) (a n), hd, hb, hC*hl]
      · rw [pow_succ]; rarith [hl, hg]
  have bn (n : ℕ) : ‖a n‖ ≤ 2*C*‖g 0‖ := by
    rarith [(inv n).2.1, hC*(norm_nonneg (g (a n)))]
  have cs : CauchySeq a := by
    refine cauchySeq_of_le_geometric (1/2) (C*‖g 0‖) (by norm_num) fun n => ?_
    rw [dist_comm, dist_eq_norm, mul_assoc]
    exact (hf _ (inv n).1 ((bn n).trans small)).2.1.trans
      (mul_le_mul_of_nonneg_left (inv n).2.2 hC)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cs
  have bx := le_of_tendsto' hx.norm bn
  refine ⟨x, hZ.mem_of_tendsto hx (.of_forall fun n => (inv n).1), bx, ?_⟩
  have gx := (cont x (bx.trans small)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx, .of_forall fun n => (bn n).trans small⟩)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (show (1/2 : ℝ) < 1 from by norm_num)).const_mul ‖g 0‖
  have q := le_of_tendsto_of_tendsto' gx.norm lim (fun n => (inv n).2.2)
  simpa using q

lemma closed_ends (p : ℝ) : IsClosed {z : Path E | Ends p z} := by
  simp only [Ends, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

namespace Setup
variable (S : Setup X Y) {z : Hy (Path (X × Y))}

def Improves : Prop :=
  ∀ z : Hy (Path (X × Y)), Tiny z → Ev (Ends S.p z) → Faint ‖S.G z‖ →
    ∃ C : ℝ, Ev (∃ z', Ends S.p z' ∧ ‖z'-z‖ ≤ C*‖S.G z‖ ∧ ‖S.G z'‖ ≤ ‖S.G z‖/2)

lemma uniform (h : S.Improves) :
    ∃ R : ℝ, 0 < R ∧ Ev (∀ z, Ends S.p z → ‖z‖ ≤ R →
      ∃ z', Ends S.p z' ∧ ‖z'-z‖ ≤ R⁻¹*‖S.G z‖ ∧ ‖S.G z'‖ ≤ ‖S.G z‖/2) := by
  apply castBack
  intro d hd
  refine ev_forall.mpr fun z => ev_imp.mpr fun he => ev_imp.mpr fun hz => ?_
  rcases ev_split (0 < ‖S.G z‖) with h0|h0
  · have tz := hd.tiny.squeeze hz
    obtain ⟨C, h⟩ := h z tz he ⟨h0, (S.tiny tz).norm⟩
    filter_upwards [h, hd.pos, (hd.tiny.const_mul C).le zero_lt_one] with _ h hd hc
    obtain ⟨z', he, h, h'⟩ := h
    rw [← one_div]
    exact ⟨z', he, h.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mpr hc) (norm_nonneg _)), h'⟩
  · filter_upwards [he, h0] with _ he h
    have : S.G z = 0 := by simpa using h
    exact ⟨z, he, by simp [this]⟩

lemma exact_trial [CompleteSpace X] [CompleteSpace Y] (h : S.Improves) :
    ∃ z : Hy (Path (X × Y)), Tiny z ∧ Ev (Ends S.p z ∧ S.G z = 0) := by
  obtain ⟨R, hR, h⟩ := S.uniform h
  have t := (S.tiny .zero).norm.const_mul (2*R⁻¹)
  have q : Ev (∃ z, Ends S.p z ∧ ‖z‖ ≤ 2*R⁻¹*‖S.G 0‖ ∧ S.G z = 0) := by
    filter_upwards [h, S.sup_lip, t.le (lt_min hR S.radius_pos)] with _ h hl ht
    refine descend S.G (closed_ends S.p) (fun _ _ => rfl) (by positivity) ht ?_
      (fun z he hz => h z he (le_min_iff.mp hz).1)
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨S.cost, S.cost_pos.le⟩) ?_).continuousOn
    intro z hz z' hz'
    rw [dist_eq_norm, dist_eq_norm]
    exact hl _ _ (le_min_iff.mp hz).2 (le_min_iff.mp hz').2
  obtain ⟨z, hz⟩ := ev_exists.mp q
  exact ⟨z, t.squeeze hz.right.left, hz.left.and hz.right.right⟩

lemma solution [CompleteSpace X] [CompleteSpace Y] (h : S.Improves) :
    ∃ u : Hy (ℝ → Point X Y), S.M.Slow u ∧ Ev (S.M.Runs S.p u) := by
  obtain ⟨z, hz, he⟩ := S.exact_trial h
  refine ⟨_, S.slow hz, ?_⟩
  filter_upwards [he.left, he.right, S.valid hz, S.faint.pos, hz.norm.le zero_lt_one]
    with _ he hg hv hp hz
  refine ⟨fun _ => rfl, ?_, ⟨_, hp, ?_⟩, ?_⟩
  · funext s
    have hv := (hv s).symm
    rw [hg, raw] at hv
    exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero (weight_pos ..).ne')
  · filter_upwards [eventually_le_atBot (-1/S.p)] with s hs
    have h : S.p*s ≤ -1 := (mul_comm S.p s).le.trans <| (le_div_iff₀ hp).mp hs
    rw [← station_first h, ← state_zero, state_norm,
      show (0 : Path (X × Y)) _ = 0 from rfl, sub_zero]
    refine (mul_le_of_le_one_right (weight_pos ..).le ((z.norm_coe_le_norm _).trans hz)).trans ?_
    rw [weight, Real.exp_le_exp, logW]
    have : 0 ≤ tilt S.p s ^ 2 / (2*S.p) := by positivity
    rarith [this]
  · filter_upwards [end_late hp] with s hs
    simp [state, he s hs, station_last hs.1, Model.point]

end Setup

/-! ## The smoothing step reduces improvement to compact payments -/

def UniformPath (f : Hy (Path E)) : Prop :=
  ∀ s t : Hy ℝ, Tiny (t-s) → Tiny (f t - f s)

structure Target (p : Hy ℝ) (f : Hy (Path E)) : Prop where
  shadow : ∀ s : Hy ℝ, ∃ y, Near (𝓝 y) (f s)
  uniform : UniformPath f
  fades : ∀ {s : Hy ℝ} {g}, At p s g → g.2 = 0 → Tiny (f s)

/-- How smoothing will give the payment-target properties. -/
lemma target_of_ratios (hp : Faint p) (f : Hy (Path E)) (hf : Modest f)
    [NormedSpace ℝ E]
    (h : ∀ s : Hy ℝ, ∃ y, ∀ t : Hy ℝ, Ev (s ≤ t) → Tiny (t-s) →
      Near (𝓝 y) ((weight p t / weight p s) • f t)) :
    Target p f := by
  choose y h using h
  have shadow (s : Hy ℝ) : Near (𝓝 (y s)) (f s) := by
    refine (h s s (.of_forall le_rfl) (by simpa using Tiny.zero (E := ℝ))).congr ?_
    exact Ev.of_forall (by intro; rw [div_self (weight_pos ..).ne', one_smul])
  have fade {s : Hy ℝ} {g} (hs : At p s g) (hg : g.2 = 0) : Tiny (f s) := by
    obtain ⟨d, hd, hq⟩ := hs.drop hp hg
    have hy := h s (s+d) (hd.pos.mono fun hd => by rarith [hd]) (by simpa using hd.tiny)
    have hy := hy.unique (hq.smul (hf.eval (s+d))).near
    unfold Tiny
    exact hy ▸ shadow s
  have one_side (s t : Hy ℝ) (ht : Ev (s ≤ t)) (hd : Tiny (t-s)) : y t = y s := by
    obtain ⟨g, hs⟩ := exists_at p s
    by_cases hg : g.2 = 0
    · have ys := (shadow s).unique (fade hs hg).near
      have yt := (shadow t).unique (fade (hs.shift hp hd.modest) hg).near
      exact yt.trans ys.symm
    have q := (hs.ratio hp hg hd.near).smul (shadow t)
    rw [mul_zero, Real.exp_zero, one_smul] at q
    exact q.unique (h s t ht hd)
  refine ⟨fun s => ⟨_, shadow s⟩, ?_, fade⟩
  intro s t hd
  have eq : y t = y s := by
    rcases ev_order s t with h|h
    · exact one_side s t h hd
    · refine (one_side t s h ?_).symm
      simpa using Tiny.zero.sub hd
  exact tiny_diff (eq ▸ shadow t) (shadow s)

namespace Setup
variable (S : Setup X Y) {z : Hy (Path (X × Y))}

/-- One Picard step (in trial units). -/
def smooth [UIdx] (z : Path (X × Y)) : Path (X × Y) :=
  z - .ofNormedAddCommGroup (fun t => (0, S.G z t)) (by fun_prop) ‖S.G z‖ fun t =>
    max_le (by simp) ((S.G z).norm_coe_le_norm t)

lemma smooth_apply [UIdx] (z : Path (X × Y)) (t : ℝ) :
    S.smooth z t = z t - (0, S.G z t) := rfl

lemma step [UIdx] (z : Path (X × Y)) : ‖S.smooth z - z‖ ≤ ‖S.G z‖ := by
  refine path_le.mpr fun t => ?_
  change ‖S.smooth z t - z t‖ ≤ _
  rw [smooth_apply, sub_sub_cancel_left, norm_neg]
  exact max_le (by simp) ((S.G z).norm_coe_le_norm t)

lemma fresh (hz : Tiny z) : Tiny (S.smooth z) :=
  ((S.tiny hz).norm.squeeze (.of_forall (S.step z))).shift hz.near

lemma fresh_end (hz : Tiny z) (he : Ev (Ends S.p z)) : Ev (Ends S.p (S.smooth z)) := by
  filter_upwards [he, S.ends hz he] with _ he hg
  intro t ht
  rw [smooth_apply, he _ ht, hg _ ht]
  exact sub_self _

lemma smooth_eq (hz : Tiny z) :
    Ev (∀ t, weight S.p t • S.G (S.smooth z) t =
      S.M.update (state S.M S.p z) t - S.M.update (state S.M S.p (S.smooth z)) t) := by
  filter_upwards [S.valid hz, S.valid (S.fresh hz)] with _ v v'
  intro t
  rw [v' t, raw, smul_inv_smul₀ (weight_pos ..).ne', Model.residual]
  congr 1
  change (S.M.arc _).2 + weight S.p t • (S.smooth z t).2 = _
  rw [smooth_apply]
  change (S.M.arc _).2 + weight S.p t • ((z t).2 - S.G z t) = _
  rw [smul_sub, v, raw, smul_inv_smul₀ (weight_pos ..).ne', ← add_sub_assoc]
  exact sub_sub_cancel _ _

def target [UIdx] (z : Path (X × Y)) : Path Y :=
  - (‖S.G z‖⁻¹ • S.G (S.smooth z))

lemma target_modest (hz : Tiny z) (hd : Faint ‖S.G z‖) : Modest (S.target z) := by
  refine ⟨1+S.cost, add_pos zero_lt_one S.cost_pos, ?_⟩
  filter_upwards [S.sup_lip_at (S.fresh hz) hz, hd.pos] with _ h hd
  rw [target, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd]
  rarith [h, S.cost_pos*(S.step z), norm_sub_norm_le (S.G (S.smooth z)) (S.G z)]

lemma target_ok (hz : Tiny z) (hd : Faint ‖S.G z‖) : Target S.p (S.target z) := by
  refine target_of_ratios S.faint _ (S.target_modest hz hd) fun s => ?_
  have f : Ev (Future S.rate (S.smooth z) z s ‖S.G z‖) :=
    Ev.of_forall fun t ht => (Future.path S.rate_pos.le _ _ _ _ ht).trans
      (mul_le_mul_of_nonneg_right (S.step z) (Real.exp_pos _).le)
  have hw := S.faint.weighted hd s
  obtain ⟨y, h⟩ := S.works.smooth _ _ (S.slow (S.fresh hz)) (S.slow hz)
    (.of_forall fun _ => ⟨rfl, by simp [state, smooth_apply]⟩)
    _ _ hw.pos hw.tiny.strict (cost_of_future (S.future f))
  refine ⟨y, fun t ht hts => (h _ ht hts.strict).congr ?_⟩
  filter_upwards [S.smooth_eq hz] with _ e
  rw [sec, ← neg_sub _ _, ← e]
  change _ = _ • (-(‖S.G z‖⁻¹ • S.G (S.smooth z) t))
  rw [smul_neg, smul_neg, smul_smul, smul_smul, div_eq_mul_inv, mul_inv]
  congr 2
  rarith

/-- Change in normalized residual per unit scale. -/
def changeG [UIdx] (z : Path (X × Y)) (d : ℝ) (v : Path (X × Y)) : Path Y :=
  d⁻¹ • (S.G (z + d • v) - S.G z)

lemma change_apply [UIdx] (z : Path (X × Y)) (d : ℝ) (v : Path (X × Y)) (s : ℝ) :
    S.changeG z d v s = d⁻¹ • (S.G (z + d • v) s - S.G z s) := rfl

def Solvent : Prop :=
  ∀ f : Hy (Path Y), Target S.p f →
    ∃ v : Hy (Path (X × Y)), Modest v ∧ Ev (Ends S.p v) ∧
      ∀ z : Hy (Path (X × Y)), Tiny z → ∀ d : Hy ℝ, Faint d →
        Ev (‖S.changeG z d v - f‖ ≤ 1/2)

lemma solvent_improves (h : S.Solvent) : S.Improves := by
  intro z hz he hd
  obtain ⟨v, ⟨C, _, hv⟩, ve, h⟩ := h _ (S.target_ok hz hd)
  refine ⟨1+C, ?_⟩
  filter_upwards [S.fresh_end hz he, h _ (S.fresh hz) _ hd, hv, ve, hd.pos]
    with _ he h hv ve hd
  refine ⟨S.smooth z + ‖S.G z‖ • v, ?_, ?_, ?_⟩
  · intro s hs
    change S.smooth z s + ‖S.G z‖ • v s = 0
    rw [he _ hs, ve _ hs, smul_zero, add_zero]
  · rw [add_sub_right_comm]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    rarith [S.step z, hd*hv]
  · rw [changeG, target, sub_neg_eq_add, ← smul_add, sub_add_cancel, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd] at h
    rarith [h]

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Pace
