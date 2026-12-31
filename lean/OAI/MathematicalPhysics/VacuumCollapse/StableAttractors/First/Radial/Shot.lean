module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Topology
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Shooting

Construct radial trajectories by shooting ([V] C5), using the smooth
solvers of `Turn` and `Horizon`.

* Primary shot (`Turn.shots`): from the Minkowski past to very near a
  prospective first horizon. Exploits monotonicity of k on this shot.
* Near-horizon control (`Horizon.Start.near`), used at both horizons.
* Exterior shot (`Horizon.shoot`): flow through the first horizon and
  aim to reach the entry section for a second horizon with desired data.
  Exploits monotonicity of N here.
* `Shot.build`: a continuous family of trajectories through both horizons.
  We retain solver coordinates and clipped extensions; here we make sure of
  exact evolution in intended regions. Pasting and gauge changes come later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est Price

open Set Filter Real
open scoped Topology unitInterval

/-! ## Calculus tools -/

section

variable {a b : ℝ} {f : ℝ → ℝ}

lemma between {x} (h : x ∈ uIcc a b) :
    x ∈ Icc (min a b) (max a b) := h

lemma advance (ab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  choose! d hd pos using h
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => pos x (interior_subset hx))
    (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

lemma weighted (ab : a ≤ b) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d + g x*f x) :
    f a ≤ exp (∫ t in a..b, g t) * f b := by
  let w x := ∫ t in a..x, g t
  have ha : f a = exp (w a) * f a := by
    rw [show w a = 0 from intervalIntegral.integral_same, exp_zero, one_mul]
  refine ha.le.trans (advance (f := fun x => exp (w x)*f x) ab (fun x hx => ?_))
  obtain ⟨d, hd, h'⟩ := h x hx
  refine ⟨_, (hg.integral_hasStrictDerivAt a x).hasDerivAt.exp.mul hd, ?_⟩
  rw [mul_assoc, ← mul_add, add_comm]
  exact mul_nonneg (exp_pos _).le h'

lemma preserve (ab : a ≤ b) (ha : 0 ≤ f a) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d + g x*f x) :
    0 ≤ f b :=
  nonneg_of_mul_nonneg_right (ha.trans (weighted ab g hg h)) (exp_pos _)

/-- Find first zero if a barrier fails. -/
lemma first_zero (hf : Continuous f) (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ x ∈ uIcc a b, f x = 0 ∧
      ∀ y ∈ uIcc a x, 0 ≤ f y ∧ (y ≠ x → 0 < f y) := by
  obtain ⟨x, ⟨hx, he⟩, hmin⟩ :=
    (isCompact_uIcc.inter_right (isClosed_le hf continuous_const)).exists_isMinOn
      ⟨b, right_mem_uIcc, hb⟩ (show Continuous (fun z => |z-a|) by fun_prop).continuousOn
  have only y (hy : y ∈ uIcc a x) (h : f y ≤ 0) : y = x := by
    have le : |x-a| ≤ |y-a| := hmin ⟨uIcc_subset_uIcc_left hx hy, h⟩
    price only [le, between hy]
  obtain ⟨z, hz, e⟩ := isPreconnected_uIcc.intermediate_value
    right_mem_uIcc left_mem_uIcc hf.continuousOn ⟨he, ha⟩
  rw [only z hz e.le] at e
  refine ⟨x, hx, e, fun y hy => ?_⟩
  rcases le_or_gt (f y) 0 with h | h
  · rw [only y hy h]
    exact ⟨e.ge, fun n => (n rfl).elim⟩
  exact ⟨h.le, fun _ => h⟩

lemma bootstrap (hf : Continuous f) (ha : 0 ≤ f a)
    (strict : ∀ x ∈ uIcc a b, (∀ y ∈ uIcc a x, 0 ≤ f y) → 0 < f x) :
    ∀ x ∈ uIcc a b, 0 < f x := by
  intro x hx
  by_contra! h
  obtain ⟨y, hy, hy0, hpos⟩ := first_zero hf ha h
  exact (strict y (uIcc_subset_uIcc_left hx hy) (fun z hz => (hpos z hz).1)).ne' hy0

variable {d : ℝ}

lemma barrier_slope {c} (hab : a < b) (h : ∀ x ∈ Icc a b, c ≤ f x)
    (hb : f b = c) (hf : HasDerivAt f d b) : d ≤ 0 := by
  refine le_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)) ?_
  filter_upwards [Ico_mem_nhdsLT hab] with x hx
  rw [slope_def_field, hb]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h x (Ico_subset_Icc_self hx)))
    (sub_nonpos.mpr hx.2.le)

lemma outward {c} (hb : f b = c) (hf : HasDerivAt f d b) (hd : d < 0) :
    ∀ᶠ x in 𝓝[>] b, f x < c := by
  have t := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE b)
  filter_upwards [t.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with x hs hx
  rw [slope_def_field, hb] at hs
  price only [hs, hx]

end

/-! ## Clocks -/

variable {P : Type} [TopologicalSpace P]

namespace Turn

/-- Clock coordinate y, with offset for the flat past. -/
def clock (p : Param) (x : ℝ) := -3 + ∫ y in start..x, speed p y

lemma clock_start (p) : clock p start = -3 := by
  rw [clock, intervalIntegral.integral_same, add_zero]

lemma clock_reg (p x) : Joint ⊤ clock p x := by
  unfold clock
  est_core

lemma speed_cont (p) : Continuous (speed p) := continuous_slice (speed_reg p)

lemma dc (p x) : HasDerivAt (clock p) (speed p x) x :=
  ((speed_cont p).integral_hasStrictDerivAt start x).hasDerivAt.const_add _

lemma clock_inc (p) : StrictMono (clock p) :=
  strictMono_of_deriv_pos fun x => by rw [(dc p x).deriv]; exact speed_pos ..

end Turn

namespace Horizon

/-- Local clock coordinate, zero at the anchor. -/
def clock (r : Horizon) (x : ℝ) := ∫ y in r.a..x, r.speed y

variable {r : Horizon} {g : P → Horizon} {c : Flank}

lemma Start.clock (h : r.Start c) : r.clock c.sign = 0 := by
  rw [Horizon.clock, h.anchor, intervalIntegral.integral_same]

lemma Smooth.clock (hg : Smooth g ⊤) (p x) :
    Joint ⊤ (fun p => (g p).clock) p x := by
  unfold Horizon.clock
  est_core
  exact hg.a

lemma speed_nonneg (r : Horizon) (x) : 0 ≤ r.speed x := by price only [r.speed_sign x]

lemma speed_pos (r : Horizon) {x} (hx : 0 < x) : 0 < r.speed x := by
  price only [hx, r.speed_sign x]

lemma Valid.dc (hr : r.Valid) (x) : HasDerivAt r.clock (r.speed x) x :=
  (hr.speed_cont.integral_hasStrictDerivAt _ x).hasDerivAt

lemma Valid.clock_inc (hr : r.Valid) : StrictMono r.clock := by
  intro a b ab
  unfold clock
  rw [← sub_pos, intervalIntegral.integral_interval_sub_left
    (hr.speed_cont.intervalIntegrable ..) (hr.speed_cont.intervalIntegrable ..)]
  refine intervalIntegral.integral_pos ab hr.speed_cont.continuousOn
    (fun x _ => r.speed_nonneg x) ?_
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨b, right_mem_Icc.mpr ab.le, r.speed_pos ab⟩
  exact ⟨a, left_mem_Icc.mpr ab.le, by price only [h, r.speed_sign a]⟩

end Horizon

/-! ## Topological tool -/

/-- Shooting into a 10% window. -/
lemma shoot_band (f g : I × ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (pos : ∀ x, 0 < g x)
    (bot : ∀ y, 1.1*g (0, y) ≤ f (0, y))
    (top : ∀ y, f (1, y) ≤ 0.9*g (1, y)) :
    ∃ p : ℝ → I × ℝ, Continuous p ∧
      (∀ x, f (p x) ∈ Ioo (0.9*g (p x)) (1.1*g (p x))) ∧
      (∀ n : ℕ, (p n).2 = n) := by
  let r x := f x / g x
  have cr : Continuous r := cf.div cg (fun x => (pos x).ne')
  let z x := max 0 (min 1 (10*(1.05-r x)))
  obtain ⟨p, c, h, cover⟩ := separator
    (isOpen_Ioo (a := 0.9) (b := 1.1) |>.preimage cr)
    (isClosed_Icc (a := 0.95) (b := 1.05) |>.preimage cr)
    (preimage_mono (fun _ hx => by price))
    (g := z) (by unfold z; fun_prop)
    (fun t => by price! only [bot t, pos (0, t)])
    (fun t => by price! only [top t, pos (1, t)])
    (fun x hx => by
      change r x ∉ Icc 0.95 1.05 at hx
      unfold z; price only [hx])
  exact ⟨p, c, fun x => by price! only [show r (p x) ∈ Ioo 0.9 1.1 from h x, pos (p x)], cover⟩

/-! ## Spectral estimate -/

open State

namespace State

/-- Lower support bound in squared energy. -/
def Above (s : State) (m : ℝ) := ∀ v, s.B v ≠ 0 → m ≤ s.μ v

variable {s : State} {m : ℝ}

namespace Physical

lemma above (h : s.Physical) : s.Above 2 := fun v hv => (h.support v hv).1

/-- Fundamental inequality: N+qM is like c with extra weight
v² = μ+2q. -/
lemma spectral (h : s.Physical) (a : s.Above m) :
    (m+2*s.q)*s.c ≤ s.N + s.q*s.M := by
  refine h.le (s.has_c.mul _) (s.has_N.add (s.has_M.mul _)) fun v hv => ?_
  calc
    _ ≤ (s.μ v + 2*s.q)*(s.z v)^2 :=
      mul_le_mul_of_nonneg_right (by price only [a v hv]) (sq_nonneg _)
    _ = _ := by price +ideal only [h.data hv]

lemma M_below (h : s.Physical) (hq : s.q ≤ 0) (hm : 0 ≤ s.M) : s.M ≤ s.N := by
  have sp := h.spectral (m := 1 - s.q)
    (fun v hv => by price only [h.above v hv, s.μ_eq v])
  have sp0 := h.spectral (m := -2*s.q)
    (fun v _ => by price only [s.μ_eq v])
  have le : s.M ≤ s.c := by price only [h.M_eq, hq, h.D_nonneg]
  price only [sp, sp0, hm, le]

end Physical

lemma Exact.inner (h : s.Exact) (hq : s.q ≤ 0) (hk : s.k < 0) (hm : 0 ≤ s.M) :
    s.l ∈ Ioc 0 (1/2) ∧ 1 ≤ s.p := by
  have low := h.toPhysical.M_below hq hm
  have hl : 0 < s.l := by price only [low, hq, hk, hm, s.p_eq, h.k_eq, h.relation]
  price only [hl, hq, hm, low, s.p_eq, h.relation]

end State

/-- Forward propagation of M ≥ 0. -/
lemma preserve_M {s : ℝ → State} {v : ℝ → ℝ} {a b : ℝ}
    (cv : Continuous v) (cl : Continuous (fun x => (s x).l))
    (hv : ∀ x, 0 ≤ v x) (ab : a ≤ b) (ha : 0 ≤ (s a).M)
    (ev : ∀ x ∈ Icc a b, Evol s x (v x)) (k : ∀ x ∈ Icc a b, -2 ≤ (s x).k) :
    0 ≤ (s b).M := by
  refine preserve (f := fun x => (s x).M) ab ha (fun x => v x * (2*(s x).l))
    (cv.mul (continuous_const.mul cl)) (fun x hx => ?_)
  refine ⟨_, (ev x hx).M, ?_⟩
  rw [dM]
  price only [hv x, k x hx, (ev x hx).physical.D_nonneg]

/-!
## Primary shot

We shoot for a small positive value of −k very near the
prospective first horizon (stop at q=−h). Vary the amplitude at
turns. Key: as long as we're in the active range, k is
nondecreasing thanks to the slight downward shift of the energy band.
-/

namespace State

/-- Estimates on the active primary shot. -/
structure Primary (s : State) (t : Target) : Prop extends s.Exact where
  q : s.q ≤ -t.h
  k : s.k ∈ Ico (-2) 0
  M : 0 ≤ s.M
  dk : 0 ≤ s.dk
  band : s.Above (3-t.h)

variable {s : State} {t : Target}

/-- Effect of the downward shift. -/
lemma Exact.dk_nonneg (h : s.Exact) (hq : s.q ≤ 0) (hN : 0 ≤ s.N)
    (band : ∀ v, s.B v ≠ 0 → s.μ v ≤ 3) : 0 ≤ s.dk := by
  have upper : s.N ≤ 3*s.c := by
    refine h.toPhysical.le s.has_N (s.has_c.mul _) (fun v hv => ?_)
    have e : v * s.e v ≤ 3 := by price only [h.toPhysical.data hv, band v hv, hq]
    exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+s.N by price)
  rw [h.dk_key]
  have a := sub_nonneg.mpr upper
  price only [a, hq, hN, sq_nonneg (1-s.N), h.toPhysical.D_nonneg]

namespace Primary

lemma neg (h : s.Primary t) : s.q ≤ 0 := by price only [h.q, t.h_pos]

lemma inner (h : s.Primary t) : s.l ∈ Ioc 0 (1/2) ∧ 1 ≤ s.p :=
  h.toExact.inner h.neg h.k.2 h.M

lemma bound (h : s.Primary t) :
    (3-t.h + 2*s.q)*s.c ≤ 1 - s.q := by
  price only [h.toPhysical.spectral h.band, h.toExact.k_eq, h.k.2,
    s.p_eq, h.neg, h.M, h.inner]

lemma sharp (h : s.Primary t) (hq : -1/2 ≤ s.q) : 3*s.c ≤ 1 - 4*s.q := by
  price only [h.bound, h.neg, h.q, hq]

end Primary
end State

namespace Turn

def stop (p : Param) := -p.1.h

lemma start_lt (p : Param) : start < stop p := by
  unfold start stop
  price only [p.1.bounds]

lemma continuous_stop : Continuous stop :=
  (Target.continuous_h.comp continuous_fst).neg

/-- Maximum k in the turn chart; on a safe shot it occurs at stop. -/
def peak (p : Param) :=
  sSup ((fun x => (st p x).k) '' Icc start (stop p))

lemma k_cont (p : Param) : Continuous (fun x => (st p x).k) :=
  continuous_slice (fun x => (reg p x).k)

lemma l_cont (p : Param) : Continuous (fun x => (st p x).l) :=
  continuous_slice (fun x => (reg p x).l)

lemma continuous_peak : Continuous peak := by
  have repr (p : Param) : peak p =
      sSup ((fun t => (st p (start + t*(stop p-start))).k) '' Icc 0 1) := by
    rw [peak, ← segment_eq_Icc (start_lt p).le, segment_eq_image', image_image]
    rfl
  rw [funext repr]
  apply isCompact_Icc.continuous_sSup
  exact continuous_sample (f := fun (z : Param × ℝ) x => (st z.1 x).k)
    (fun p x => ((reg p.1 x).param continuous_fst).k)
    (continuous_const.add (continuous_snd.mul
      ((continuous_stop.comp continuous_fst).sub continuous_const)))

variable {p : Param} {x : ℝ}

lemma le_peak (hx : x ∈ Icc start (stop p)) :
    (st p x).k ≤ peak p :=
  le_csSup (isCompact_Icc.image (k_cont p)).bddAbove ⟨x, hx, rfl⟩

lemma peak_le {c : ℝ} (h : ∀ x ∈ Icc start (stop p), (st p x).k ≤ c) :
    peak p ≤ c := by
  refine csSup_le ((nonempty_Icc.mpr (start_lt p).le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-! ### Safety bootstrap -/

def margin (p : Param) (x : ℝ) :=
  min (-p.1.κ/2 - (st p x).k)
    (min ((st p x).k + 3) (1-|(st p x).l|))

lemma evol_of_margin (hx : x ∈ Icc start (stop p)) (hm : 0 ≤ margin p x) :
    Evol (st p) x (speed p x) := by
  unfold margin at hm
  refine evol ?_ ?_ ?_ ?_
  · unfold stop at hx
    price only [hx, p.1.h_pos]
  all_goals price only [hm, p.1.κ_pos]

private lemma primary_prefix (hx : x ∈ Icc start (stop p))
    (hm : ∀ y ∈ uIcc start x, 0 ≤ margin p y) :
    (st p x).Primary p.1 := by
  rw [uIcc_of_le hx.1] at hm
  have init : (st p start).Exact := by rw [st_start]; exact Flat.exact' (by norm_num)
  have ev y (hy : y ∈ Icc start x) :=
    evol_of_margin ⟨hy.1, hy.2.trans hx.2⟩ (hm y hy)
  have exact y (hy : y ∈ Icc start x) : (st p y).Exact := by
    refine propagate (speed := speed p) init ?_
    rw [uIcc_of_le hy.1]
    exact fun z hz => ev z ⟨hz.1, hz.2.trans hy.2⟩
  have q y (hy : y ∈ Icc start x) : (st p y).q ≤ 0 := by
    unfold stop at hx
    price only [hx, hy, p.1.h_pos, q_eq p y]
  -- First preserve N; then k increases; then preserve M.
  have n y (hy : y ∈ Icc start x) : 0 ≤ (st p y).N := by
    refine preserve (f := fun z => (st p z).N) hy.1 ?_
      (fun z => speed p z * (2*(st p z).l))
      ((speed_cont p).mul (continuous_const.mul (l_cont p))) (fun z hz => ?_)
    · rw [st_start, Flat.N]
    have hz' : z ∈ Icc start x := ⟨hz.1, hz.2.trans hy.2⟩
    have g := (ev z hz').physical
    refine ⟨_, (ev z hz').N, ?_⟩
    rw [dN]
    price only [g.c_nonneg, g.D_nonneg, q z hz', speed_pos p z]
  have dk y hy := (exact y hy).dk_nonneg (q y hy) (n y hy)
    (fun _ hv => (support hv).2.le)
  have k y (hy : y ∈ Icc start x) : -2 ≤ (st p y).k := by
    have e : (st p start).k = -2 := by rw [st_start, Flat.k]; norm_num
    rw [← e]
    refine advance (f := fun z => (st p z).k) hy.1 (fun z hz => ?_)
    have hz' : z ∈ Icc start x := ⟨hz.1, hz.2.trans hy.2⟩
    exact ⟨_, (ev z hz').dk, mul_nonneg (speed_pos p z).le (dk z hz')⟩
  have w := right_mem_Icc.mpr hx.1
  refine ⟨exact x w, hx.2, ⟨k x w, ?_⟩, ?_, dk x w, fun _ hv => (support hv).1.le⟩
  · have := hm x w
    unfold margin at this
    price only [this, p.1.κ_pos]
  · refine preserve_M (speed_cont p) (l_cont p) (fun _ => (speed_pos p _).le) hx.1 ?_ ev k
    rw [st_start, Flat.M]

/-- Either condition ensures the solver is active all the way. -/
def Safe (p : Param) := amp p = 0 ∨ peak p ≤ -0.9*p.1.κ

lemma k_empty (he : amp p = 0) (h : (st p x).Primary p.1) :
    (st p x).k ≤ -1 := by
  price only [(st p x).has_N.empty (empty he x), h.toExact.k_eq, h.inner]

namespace Safe

lemma positive (h : Safe p) :
    ∀ x ∈ uIcc start (stop p), 0 < margin p x := by
  apply bootstrap
  · exact (continuous_const.sub (k_cont p)).min
      (((k_cont p).add continuous_const).min (continuous_const.sub (l_cont p).abs))
  · rw [margin, st_start, Flat.k, Flat.l]
    price only [p.1.bounds]
  · intro x hx hm
    rw [uIcc_of_le (start_lt p).le] at hx
    have hp := primary_prefix hx hm
    have : (st p x).k ≤ -0.9*p.1.κ := by
      rcases h with he | h
      · price only [k_empty he hp, p.1.bounds]
      · exact (le_peak hx).trans h
    unfold margin
    price only [this, p.1.κ_pos, hp.k, hp.inner]

lemma evol (h : Safe p) (hx : x ∈ Icc start (stop p)) :
    Evol (st p) x (speed p x) :=
  evol_of_margin hx (h.positive _ (Icc_subset_uIcc hx)).le

lemma primary (h : Safe p) (hx : x ∈ Icc start (stop p)) :
    (st p x).Primary p.1 :=
  primary_prefix hx fun y hy =>
    (h.positive y (uIcc_subset_uIcc_left (Icc_subset_uIcc hx) hy)).le

lemma endpoint (h : Safe p) : (st p (stop p)).Primary p.1 :=
  h.primary (right_mem_Icc.mpr (start_lt p).le)

lemma peak_eq (h : Safe p) :
    peak p = (st p (stop p)).k := by
  refine le_antisymm (peak_le ?_) (le_peak (right_mem_Icc.mpr (start_lt p).le))
  intro x hx
  refine advance (f := fun y => (st p y).k) hx.2 (fun y hy => ?_)
  have hy' : y ∈ Icc start (stop p) := ⟨hx.1.trans hy.1, hy.2⟩
  exact ⟨_, (h.evol hy').dk, mul_nonneg (speed_pos p y).le (h.primary hy').dk⟩

end Safe

lemma peak_bottom (he : amp p = 0) : peak p ≤ -1 := by
  have h : Safe p := .inl he
  rw [h.peak_eq]
  exact k_empty he h.endpoint

lemma peak_top (ha : p.2 = 1) : -0.9*p.1.κ < peak p := by
  by_contra! hlo
  have h : Safe p := .inr hlo
  have hp := h.primary (x := -1.4992) (by unfold start stop; price only [p.1.bounds])
  price only [hp.bound, c_large ha, q_eq p (-1.4992), p.1.bounds]

/-- We'll shoot for this range of −peak. -/
def Hit (p : Param) :=
  -(peak p) ∈ Ioo (0.9*p.1.κ) (1.1*p.1.κ)

lemma Hit.safe (h : Hit p) : Safe p := by
  unfold Hit at h
  exact .inr (by price only [h])

lemma Hit.end_rate (h : Hit p) :
    -(st p (stop p)).k ∈ Ioo (0.9*p.1.κ) (1.1*p.1.κ) := by
  rw [← h.safe.peak_eq]
  exact h

lemma Hit.primed (h : Hit p) :
    Horizon.Primed p.1 (st p (stop p)) .left := by
  refine ⟨h.safe.endpoint.toExact, ?_, ?_, ?_⟩
  · rw [q_eq, stop, Flank.sign, neg_one_mul]
  · price only [h.end_rate, p.1.bounds]
  · price only [h.safe.endpoint.inner]

/-! ### Length

The combination k+3p has a particularly simple derivative. Over
the latter part of the turn run this yields an exponential lower
bound for a measure of the distance remaining to (q,k)=(0,0).
-/

private def rem (p : Param) (x : ℝ) :=
  -(st p x).k - 3*((st p x).p - 1 + (st p x).q)

lemma Hit.long (h : Hit p) : 1 < clock p (stop p) := by
  have a : -1/2 ∈ Icc start (stop p) := by
    unfold start stop
    price only [p.1.bounds]
  have lower : 1/2 ≤ rem p (-1/2) := by
    have s := h.safe.primary a
    unfold rem
    price only [s.inner, s.k, (st p (-1/2)).p_eq, q_eq p (-1/2)]
  have upper : rem p (stop p) ≤ 2*p.1.κ := by
    have e : (st p (stop p)).q = -p.1.h := rfl
    unfold rem
    price only [e, h.safe.endpoint.inner, h.end_rate, p.1.bounds]
  have c := speed_cont p
  let d := clock p (stop p) - clock p (-1/2)
  have dist : rem p (-1/2) ≤ exp (3*d) * rem p (stop p) := by
    unfold d
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => dc p x) (c.intervalIntegrable ..), ← intervalIntegral.integral_const_mul]
    refine weighted a.2 _ (continuous_const.mul c) (fun x hx => ?_)
    have w : x ∈ Icc start (stop p) := ⟨a.1.trans hx.1, hx.2⟩
    have e := h.safe.evol w
    have s := h.safe.primary w
    refine ⟨_, e.dk.neg.sub (((e.dp.sub_const 1).add e.dq).const_mul 3), ?_⟩
    have : 0 ≤ -(st p x).dk - 3*((st p x).dp - (st p x).k) + 3*rem p x := by
      unfold rem
      price only [s.toExact.dk_eq, s.toExact.dp_eq, s.sharp hx.1, s.inner, s.neg, (st p x).p_eq]
    price only [mul_nonneg (speed_pos p x).le this]
  by_contra! hc
  have le : exp (3*d) ≤ 3^12 := calc
    _ ≤ exp (12*1) := exp_le_exp.mpr
      (by price! only [hc, (clock_inc p).monotone a.1, clock_start p])
    _ = (exp 1)^12 := by simpa only [Nat.cast_ofNat] using exp_nat_mul 1 12
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 12
  price only [dist, lower, upper, le, p.1.bounds]

/-- A path of primary shots: uniformly small targets; they get
arbitrarily small even on the positive half-line. -/
theorem shots {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → Param, Continuous f ∧ (∀ x, Hit (f x)) ∧
      (∀ x, (f x).1.κ ≤ ε) ∧ (∀ n : ℕ, (f n).1.κ * n ≤ 1) := by
  let t (y : ℝ) : Target := ⟨min ε (10000001 + |y|)⁻¹, by price only [hε]⟩
  have ct : Continuous t :=
    (continuous_const.min ((continuous_const.add continuous_id'.abs).inv₀
      (fun y => show (10000001 : ℝ) + |y| ≠ 0 by price only))).subtype_mk _
  let f (z : I × ℝ) : Param := (t z.2, z.1)
  have cf : Continuous f := (ct.comp continuous_snd).prodMk continuous_fst
  have bot y : 1.1*(f (0, y)).1.κ ≤ -peak (f (0, y)) := by
    price only [peak_bottom (p := f (0, y)) (zero_mul _), (f (0, y)).1.bounds]
  have top y : -peak (f (1, y)) ≤ 0.9*(f (1, y)).1.κ := by
    price only [peak_top (p := f (1, y)) rfl]
  obtain ⟨p, hp, hits, cover⟩ := shoot_band _ _ ((continuous_peak.comp cf).neg)
    (Target.continuous_κ.comp cf.fst) (fun _ => Target.κ_pos _) bot top
  refine ⟨f ∘ p, cf.comp hp, hits, fun _ => min_le_left .., fun n => ?_⟩
  change min ε (10000001 + |(p n).2|)⁻¹ * n ≤ 1
  price only [cover n]

end Turn

/-!
## Through horizons

A bootstrap through the horizon, on `|x|≤1` in solver
coordinates. Used in both directions:

* Forward from −1 for first horizon (`Run`, used for
  exterior shooting). Can fail due to l tending to zero on
  the right; use `Run.near` up to exit.
* Backward from 1 for second horizon and into cap
  (`Return`, used after a successful shot).
  Here we'll keep l positive.
-/

namespace Horizon

variable {r : Horizon} {c : Flank} {x : ℝ}

lemma coords (r : Horizon) (x) :
    (r.st x).q = r.q x ∧ (r.st x).l = r.l x ∧ (r.st x).k = r.k x :=
  ⟨rfl, rfl, rfl⟩

/-- Near-horizon bootstrap bounds. They imply the solver is active. -/
structure Core (r : Horizon) (x : ℝ) : Prop where
  seg : |x| ≤ 1
  drift : |r.k x - r.k r.a| ≤ r.t.ν
  k : -r.k x ∈ Icc (10*r.t.ν) (2*r.t.κ)
  R : |r.R x| ≤ 1
  l : |r.l x| ≤ 2

structure Near (r : Horizon) (x : ℝ) : Prop extends r.Core x where
  exact : (r.st x).Exact

namespace Core

/-- Exponential decay controls q even with the singular weights in
the speed and R equations. -/
lemma scale_bound (h : r.Core x) (c : Flank) :
    r.scale c x ∈ Icc 0 (3*r.t.h) := by
  rw [scale]
  rcases le_or_gt (c.sign*x) 0 with hx | hx
  · rw [glue_zero _ hx, mul_zero, zero_mul]
    price only [r.t.h_pos]
  let a := -r.k x * r.t.ρ
  have ha : 4 ≤ a := by
    unfold a; price only [h.k, r.t.ρ_large, r.t.scales]
  have low := glue_pos a hx
  have high : glue a (c.sign*x) ≤ 1 := by
    have h1 : c.sign*x ≤ 1 := by price only [h.seg, c.signs]
    generalize c.sign*x = z at h1 hx ⊢
    have u := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at u
    apply le_of_mul_le_mul_left _ (pow_pos hx 4)
    rw [glue_eq hx (.inl (by price only [ha])), mul_one]
    rw [← exp_log (pow_pos hx 4), exp_le_exp, log_pow]
    norm_num
    price only [u, hx, h1, ha]
  have three := (exp_le_exp.mpr (abs_le.mp h.R).2).trans exp_one_lt_three.le
  change r.t.h * glue a _ * _ ∈ _
  price only [low, high, three, r.t.h_pos]

lemma power (h : r.Core x) (n : ℕ) : |x^n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) h.seg

lemma q_bound (h : r.Core x) : |r.q x| ≤ 3*r.t.h := by
  rw [q, oddScale, abs_mul]
  price only [h.power 4, h.scale_bound .right, h.scale_bound .left]

lemma speed_bound (h : r.Core x) :
    |r.speed x| ≤ 0.01*r.t.ν ∧ |r.rSpeed x| ≤ 0.01*r.t.ν := by
  have a := h.scale_bound .right
  have b := h.scale_bound .left
  rw [speed, rSpeed, oddScale, evenScale]
  have tiny : 2*r.t.ρ^2 * (6*r.t.h) ≤ 0.01*r.t.ν := by
    rw [Target.h, show 2*r.t.ρ^2 * (6*r.t.ν^4) = 12*r.t.ν^2 * (r.t.ρ*r.t.ν)^2 by price only,
      r.t.scales.1]
    price only [r.t.bounds]
  simp only [← Real.norm_eq_abs]
  constructor <;> refine le_trans (norm_mul_le_of_le (norm_mul_le_of_le ?_ ?_) ?_) tiny
  · price only [h.power 2]
  · price only [r.t.ρ_large]
  · price only [a, b]
  · price only [h.seg, h.power 4]
  · price only
  · price only [a, b]

lemma active (h : r.Core x) : r.Active x := by
  have cap := r.cap_large x
  refine ⟨.inr (by price only [h.k, r.t.bounds]), ?_, ?_, ?_, ?_⟩
  · price only [h.q_bound, r.t.bounds]
  · price only [h.l, cap]
  · price only [h.k, cap, r.t.bounds]
  · price only [h.R, cap]

lemma p (h : r.Core x) : (r.st x).p ∈ Ioo 0.9 1.1 := by
  change 1 - r.q x * r.l x ∈ _
  price only [h.l, h.q_bound, r.t.bounds]

end Core

namespace Near

lemma active (n : r.Near x) : r.Active x := n.toCore.active

lemma k_neg (n : r.Near x) : r.k x < 0 := by price only [n.k, r.t.ν_pos]

lemma bounds (n : r.Near x) (hm : 0 ≤ (r.st x).M) (hl : 0 ≤ (r.st x).l) :
    |r.l x| ≤ 1 ∧ |(r.st x).dk| ≤ 10 := by
  set s := r.st x
  have p : s.p ∈ Ioo 0.9 1.1 := n.toCore.p
  have k : -s.k ∈ Icc _ _ := n.k
  have q : |s.q| ≤ 0.1 := n.toCore.q_bound.trans (by price only [r.t.bounds])
  have e : s.Exact := n.exact
  have u : s.N ∈ Icc 0 1.2 := by price only [e.k_eq, p, k, r.t.bounds]
  have ml : s.M ≤ 1 ∧ s.l ≤ 1 := by price only [e.relation, hm, hl, u, p]
  have g := e.toPhysical
  have c : s.c ≤ 1 := by price only [g.spectral g.above, u, q, hm, ml]
  change |s.l| ≤ 1 ∧ _
  price only [ml, p, hl, c, g.c_nonneg, e.dk_eq]

end Near

private def margin (r : Horizon) (x : ℝ) :=
  min (r.t.ν - |r.k x - r.k r.a|) (min (1 - |r.R x|) (2 - |r.l x|))

namespace Start

private lemma core (h : r.Start c) (hx : |x| ≤ 1)
    (hm : 0 ≤ r.margin x) : r.Core x := by
  rw [margin] at hm
  refine ⟨hx, by price only [hm], ?_, by price only [hm], by price only [hm]⟩
  have w : -r.k c.sign ∈ Icc _ _ := h.window
  rw [h.anchor] at hm
  price only [hm, w, r.t.bounds]

private lemma exact_near (h : r.Start c) (hx : |x| ≤ 1)
    (hm : ∀ y ∈ uIcc c.sign x, 0 ≤ r.margin y) : r.Near x := by
  refine ⟨h.core hx (hm x right_mem_uIcc), propagate (speed := r.speed) h.exact ?_⟩
  intro y hy
  have hy' : |y| ≤ 1 := by price only [hx, between hy, c.signs]
  exact h.toValid.evol (h.core hy' (hm y hy)).active

/-- Tight control through a horizon. For this bootstrap we need
M ≥ 0, l ≥ 0 along exact near segments from the start. -/
lemma near (h : r.Start c) (hx : |x| ≤ 1)
    (signs : ∀ y ∈ uIcc c.sign x, (∀ z ∈ uIcc c.sign y, r.Near z) →
      0 ≤ (r.st y).M ∧ 0 ≤ r.l y) : r.Near x := by
  have cf : Continuous r.margin :=
    (continuous_const.sub (h.toValid.k_cont.sub continuous_const).abs).min
      ((continuous_const.sub h.toValid.R_cont.abs).min
        (continuous_const.sub h.toValid.l_cont.abs))
  have init : 0 ≤ r.margin c.sign := by
    rw [margin, h.initial, h.anchor]
    price only [show r.l c.sign ∈ Ioc 0 1 from h.pos, r.t.ν_pos]
  refine h.exact_near hx (fun y hy => (bootstrap cf init ?_ y hy).le)
  intro y hy hm
  have n z (hz : z ∈ uIcc c.sign y) : r.Near z :=
    h.exact_near
      (by price only [hx, between (uIcc_subset_uIcc_left hy hz), c.signs])
      (fun u hu => hm u (uIcc_subset_uIcc_left hz hu))
  have bound z (hz : z ∈ uIcc c.sign y) := by
    obtain ⟨m, l⟩ := signs z (uIcc_subset_uIcc_left hy hz)
      (fun u hu => n u (uIcc_subset_uIcc_left hz hu))
    exact (n z hz).bounds m l
  have drift {f : ℝ → ℝ} (g : ℝ → ℝ)
      (der : ∀ z, r.Active z → HasDerivAt f (g z * (r.st z).dk) z)
      (cost : ∀ z, r.Core z → |g z| ≤ 0.01*r.t.ν) :
      |f y - f c.sign| < r.t.ν := by
    have len : |y-c.sign| ≤ 2 := by price only [between hy, hx, c.signs]
    have tiny : (0.01*r.t.ν * 10) * |y-c.sign| < r.t.ν := by price only [len, r.t.ν_pos]
    refine lt_of_le_of_lt ((convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (der z (n z hz).active).hasDerivWithinAt) (fun z hz => ?_)
      left_mem_uIcc right_mem_uIcc) tiny
    exact norm_mul_le_of_le (cost z (n z hz).toCore) (bound z hz).2
  have k := drift _ (fun _ => h.toValid.dk) (fun _ u => u.speed_bound.1)
  have d := drift _ (fun _ => h.toValid.dR) (fun _ u => u.speed_bound.2)
  rw [margin, h.anchor]
  price only [k, d, h.initial, r.t.bounds, (bound y right_mem_uIcc).1]

end Start

lemma Valid.gas_nonzero (hr : r.Valid) (ha : r.Active x) (hx : 0 ≤ c.sign*x)
    {v} (hv : (r.st x).B v ≠ 0) :
    (1 < v ∧ r.gas .plus ((r.st x).μ v) ≠ 0) ∨
    r.gas (.tail c) ((r.st x).μ v) ≠ 0 := by
  have g := hr.physical ha
  have hw := (g.positive v hv).ne'
  rcases ha.wings (g.support v hv).1 with h | h
  · exact .inl ⟨h.1, fun e => hw (by rw [hr.W_plus ha h.1, packet, e, zero_mul])⟩
  · exact .inr fun e => hw (by rw [hr.W_tail ha h.1, T_side hx, packet, e, zero_mul, zero_mul])

def Empty (r : Horizon) (c : Flank) := ∀ m, r.gas (.tail c) m = 0

/-- With just the plus wing, both fluxes are nonnegative. -/
lemma Empty.moments (he : r.Empty c) (hr : r.Valid) (ha : r.Active x) (hx : 0 ≤ c.sign*x) :
    (r.st x).M ∈ Icc 0 (r.st x).N := by
  set s := r.st x
  have g : s.Physical := hr.physical ha
  have low {v} (hv : s.B v ≠ 0) : 1 < v ∧ 1 < s.e v ∧ 2 < s.z v := by
    have wing := ((hr.gas_nonzero ha hx hv).resolve_right (not_not_intro (he _))).1
    price only [wing, g.data hv]
  exact ⟨g.le (.zero _) s.has_M fun _ hv => by price only [low hv],
    g.le s.has_M s.has_N fun _ hv => by price only [low hv]⟩

/-! ### From the left (primary shot into exterior) -/

structure Run (r : Horizon) : Prop extends r.Start .left where
  M : 0 ≤ (r.st (-1)).M
  band : ∀ i m, r.gas i m ≠ 0 → 3-r.t.h ≤ m

namespace Run

lemma above (h : r.Run) (ha : r.Active x) : (r.st x).Above (3-r.t.h) := by
  obtain ⟨c, hc⟩ := Flank.split x
  exact fun _ hv => (h.toValid.gas_nonzero ha hc hv).elim (fun g => h.band _ _ g.2) (h.band _ _)

private lemma signs (h : r.Run) (hx : -1 ≤ x) (hn : ∀ y ∈ Icc (-1) x, r.Near y) :
    0 ≤ (r.st x).M ∧ (x ≤ 0 → 0 < r.l x) := by
  have hm := preserve_M (s := r.st) h.toValid.speed_cont h.toValid.l_cont r.speed_nonneg hx h.M
    (fun y hy => h.toValid.evol (hn y hy).active)
    (fun y hy => show -2 ≤ r.k y by price only [(hn y hy).k, r.t.bounds])
  have n := hn _ (right_mem_Icc.mpr hx)
  exact ⟨hm, fun nonpos => (n.exact.inner
    (show r.q x ≤ 0 by price only [r.q_sign x, nonpos]) n.k_neg hm).1.1⟩

lemma near (h : r.Run) (hx : |x| ≤ 1)
    (guard : ∀ y ∈ Ioc 0 x, 0 ≤ r.l y) : r.Near x := by
  apply h.toStart.near hx
  rw [Flank.sign, uIcc_of_le (abs_le.mp hx).1]
  intro y hy
  rw [uIcc_of_le hy.1]
  intro hn
  have s := h.signs hy.1 hn
  exact ⟨s.1, (le_or_gt y 0).elim (fun a => (s.2 a).le) (fun a => guard y ⟨a, hy.2⟩)⟩

lemma left (h : r.Run) (hx : x ∈ Icc (-1) 0) : r.Near x :=
  h.near (by price only [hx]) fun _ hy => by price only [hx, hy]

lemma l_pos (h : r.Run) (hx : x ∈ Icc (-1) 0) : 0 < r.l x :=
  (h.signs hx.1 (fun _ hy => h.left ⟨hy.1, hy.2.trans hx.2⟩)).2 hx.2

end Run

/-! ### From the right (run backwards through the second horizon) -/

structure Return (r : Horizon) : Prop extends r.Start .right where
  empty : r.Empty .left

namespace Return

private lemma M (h : r.Return) (ha : r.Active x) : 0 ≤ (r.st x).M := by
  have g := h.toValid.physical ha
  rcases le_total 0 x with hx | hx
  · rw [g.M_eq]
    have q : 0 ≤ (r.st x).q := by price only [hx, r.coords x, r.q_sign x]
    price only [q, g.c_nonneg, g.D_nonneg]
  exact (h.empty.moments h.toValid ha (by rw [Flank.sign]; price only [hx])).1

-- Positivity of l propagates backwards even before we know M ≥ 0.

private lemma pos_aux (h : r.Return) (hx : x ≤ 1) (hn : ∀ y ∈ Icc x 1, r.Near y) :
    0 < r.l x := by
  have le := weighted (f := fun y => -r.l y) hx (fun y => -r.speed y * r.l y)
    (h.toValid.speed_cont.neg.mul h.toValid.l_cont) (fun y hy =>
      ⟨_, (h.toValid.dl (hn y hy).active).neg, by
        rw [dl, (r.coords y).2.1]
        price only [r.speed_nonneg y, (hn y hy).exact.toPhysical.D_nonneg]⟩)
  price only [le, show 0 < r.l 1 from h.pos.1]

lemma near (h : r.Return) (hx : |x| ≤ 1) : r.Near x := by
  apply h.toStart.near hx
  rw [Flank.sign, uIcc_of_ge (abs_le.mp hx).2]
  intro y hy
  rw [uIcc_of_ge hy.2]
  exact fun hn => ⟨h.M (hn _ ⟨le_rfl, hy.2⟩).active, (h.pos_aux hy.2 hn).le⟩

lemma l_pos (h : r.Return) (hx : |x| ≤ 1) : 0 < r.l x :=
  h.pos_aux (abs_le.mp hx).2 fun _ hy => h.near (by price only [hx, hy])

end Return
end Horizon

/-!
## Exterior shot

Shoot into the exterior through the first horizon. We vary
the amplitude in a secondary band (tail radiation beyond
this horizon). The flux N is especially useful in the exterior:
we have monotonicity, and quantitative progress when combined
with p, throughout our shooting region (`Outer`).

We stop at the first exit, on one or more of three exit
faces: N too low, l vanishes, or q returns to a small value.
The last face is the entry section for the second horizon solver:
we'll use this when we hit our target rate.
Exits are transversal. We score the shot by k at exit.
-/

/-! ### Algebra on the shooting region -/

namespace State

/-- Conditions throughout the shooting region. -/
structure Outer (s : State) (t : Target) : Prop extends s.Exact where
  q : 0 ≤ s.q
  l : 0 ≤ s.l
  ratio : s.q ≤ 20*s.p
  flux : |s.N| ≤ 1 - 4*t.ν
  band : s.Above (3-t.h)

/-- Mass aspect. -/
def mass (s : State) := 1 - 2*s.l*s.p

lemma mass_eq (s : State) : s.mass = 1 - 2*s.l*s.p := rfl

lemma Exact.mass_eq {s : State} (h : s.Exact) : s.mass = 2*s.l*s.N + s.M := by
  price only [h.relation, s.mass_eq]

lemma Exact.dN_eq {s : State} (h : s.Exact) : s.dN = 2*s.c - s.mass := by
  unfold dN
  price only [h.mass_eq, h.toPhysical.M_eq]

namespace Outer

variable {s : State} {t : Target}

lemma p (h : s.Outer t) : s.p ∈ Ioc 0 1 := by
  price only [h.ratio, h.q, h.l, s.p_eq]

lemma q_le (h : s.Outer t) : s.q ≤ 20 := by price only [h.p, h.ratio]

lemma mass_le (h : s.Outer t) : s.mass ≤ 1 := by price only [s.mass_eq, h.l, h.p]

/-- Positive form of the constraint. -/
lemma key (h : s.Outer t) :
    (1-s.mass)*|s.N| + s.c ≤ s.mass := by
  have g := h.toPhysical
  have A : 1 - s.mass = 2*s.l*s.p := sub_sub_cancel ..
  rw [A, h.toExact.mass_eq, g.M_eq]
  rcases le_total 0 s.N with hs | hs
  · rw [abs_of_nonneg hs]
    price only [hs, h.l, h.p, h.q, g.D_nonneg]
  rw [abs_of_nonpos hs]
  have j : 0 ≤ s.j := g.le (.zero _) s.has_j fun _ _ => by positivity
  have eq : s.q*s.D + s.l*(1+s.p)*s.N =
      s.l*(1+s.p)*s.j + s.p^2*s.q*s.D := by
    price +ideal only [s.p_eq, g.N_eq]
  price only [eq, h.l, h.p, h.q, j, g.D_nonneg]

lemma basic (h : s.Outer t) :
    0 ≤ s.c ∧ s.c ≤ s.mass ∧ 0 ≤ s.mass := by
  price only [h.key, h.toPhysical.c_nonneg, h.mass_le, sub_nonneg.mpr h.mass_le]

/-- Combine with spectral bound for quantitative decrease of N. -/
lemma decrease (h : s.Outer t) : 10*s.dN ≤ -t.ν*s.mass := by
  have sp : (3-t.h+2*s.q)*s.c ≤ |s.N| + s.q*s.mass := calc
    _ ≤ _ := h.toPhysical.spectral h.band
    _ = (2*s.p-1)*s.N + s.q*s.mass := by price +ideal only [s.p_eq, h.toExact.mass_eq]
    _ ≤ _ := by price only [h.p]
  have gain : (4-t.h+2*s.q)*s.dN ≤ -6*t.ν*s.mass := by
    have u : (2-t.h-2*|s.N|)*s.mass ≥ 6*t.ν*s.mass :=
      mul_le_mul_of_nonneg_right (by price only [h.flux, t.bounds]) h.basic.2.2
    rw [h.toExact.dN_eq]
    price only [u, h.key, sp]
  have coeff : 4-t.h+2*s.q ∈ Ioc 0 60 := by price only [t.bounds, h.q, h.q_le]
  price only [gain, coeff, h.basic, t.ν_pos]

lemma dN (h : s.Outer t) : s.dN ≤ 0 := by price only [h.decrease, t.ν_pos, h.basic]

lemma dN_neg (h : s.Outer t) (hn : s.N ≠ 0) : s.dN < 0 := by
  have m : 0 < s.mass := by price only [h.key, hn, h.basic]
  price only [h.decrease, t.ν_pos, m]

lemma dp (h : s.Outer t) : s.dp ∈ Icc (-1/2) (s.mass - 1/2) := by
  price only [h.toExact.dp_eq, h.basic, s.mass_eq]

/-- Strict quantitative progress in y, even near vacuum. -/
lemma progress (h : s.Outer t) : 10*s.dN + t.ν*s.dp ≤ -t.ν/2 := by
  price only [h.decrease, h.dp, t.ν_pos]

lemma c (h : s.Outer t) : s.c ≤ 1/2 := by
  price only [h.toExact.dN_eq, h.dN, h.mass_le]

lemma repel (h : s.Outer t) (he : s.q = 20*s.p) : 0 < 20*s.dp + s.k := by
  have id : 20*s.dp + s.k = 9-10*s.c + s.N := by
    price +ideal only [h.toExact.dp_eq, h.toExact.k_eq, s.p_eq, he]
  price only [id, h.c, h.flux, t.ν_pos]

lemma dl_neg (h : s.Outer t) (hl : s.l = 0) : s.dl < 0 := by
  rw [dl]
  price only [hl, h.c, h.toExact.relation, h.toPhysical.M_eq, h.q]

lemma p_return (h : s.Outer t) (hq : s.q = t.h/16) (hk : 0 ≤ s.k) : s.p ≤ t.h/16 := by
  have pq : 2*s.p*(1-s.p) ≤ s.q := by
    price only [h.q, s.p_eq, s.mass_eq, h.basic]
  have hi : s.p ≤ 1 - 2*t.ν := by price only [hk, h.flux, h.toExact.k_eq]
  price only [hi, pq, hq, t.bounds]

end Outer
end State

/-! ### Continuation up to an exit -/

namespace Horizon

/-- Geometric proxy for N (agrees on the constraint surface). -/
def flux (r : Horizon) (x : ℝ) := r.k x + 2*(r.st x).p - 1

/-- This margin enforces positivity of p and bounds q. -/
def slack (r : Horizon) (x : ℝ) := 20*(r.st x).p - r.q x

/-- For x > 1 stop if q returns to h/16. We use half the target
parameter (so 1/16 the scale h) for the return chart. -/
def entry (r : Horizon) (x : ℝ) := max (1-x) (r.q x - r.t.h/16)

/-- Minimum of margins; exit when this vanishes. -/
def gap (r : Horizon) (x : ℝ) :=
  min (min (r.l x) (r.slack x))
    (min (1 - 4*r.t.ν - |r.flux x|) (r.entry x))

variable {r : Horizon} {x y : ℝ} {g : P → Horizon}

lemma Smooth.gap (hg : Smooth g ⊤) {f} (hf : Continuous f) :
    Continuous (fun p => (g p).gap (f p)) := by
  have s := hg.sample hf
  have j : Continuous (fun p => (g p).flux (f p)) :=
    (s.k.add (continuous_const.mul s.p)).sub continuous_const
  have k := Target.continuous_ν.comp hg.t
  exact (s.l.min ((continuous_const.mul s.p).sub s.q)).min
    (((continuous_const.sub (continuous_const.mul k)).sub j.abs).min
      ((continuous_const.sub hf).max (s.q.sub ((Target.continuous_h.comp hg.t).div_const _))))

lemma Valid.gap_cont (hr : r.Valid) : Continuous r.gap :=
  (hr.nice.comp (continuous_const (y := ()))).gap continuous_id'

lemma p_zero (r : Horizon) : (r.st 0).p = 1 := by
  rw [p_eq, (r.coords 0).1, q_zero, zero_mul, sub_zero]

lemma Run.gap_zero (h : r.Run) : 0 < r.gap 0 := by
  have w : (0 : ℝ) ∈ Icc (-1) 0 := by price only
  unfold gap slack flux entry
  price only [h.l_pos w, (h.left w).k, r.t.bounds, r.q_zero, r.p_zero]

/-- Closed pre-exit segment [0,x]. -/
structure Live (r : Horizon) (x : ℝ) : Prop extends r.Run where
  nonneg : 0 ≤ x
  stays : ∀ y ∈ Icc 0 x, 0 ≤ r.gap y

namespace Live

lemma gap (h : r.Live x) : 0 ≤ r.gap x := h.stays _ ⟨h.nonneg, le_rfl⟩

lemma cut (h : r.Live x) (hy : y ∈ Icc 0 x) : r.Live y :=
  ⟨h.toRun, hy.1, fun z hz => h.stays z ⟨hz.1, hz.2.trans hy.2⟩⟩

lemma parts (h : r.Live x) :
    (0 ≤ r.l x ∧ 0 ≤ r.slack x) ∧
    (|r.flux x| ≤ 1 - 4*r.t.ν ∧ 0 ≤ r.entry x) := by
  simpa only [Horizon.gap, le_min_iff, sub_nonneg] using h.gap

lemma near (h : r.Live x) (hx : x ≤ 1) : r.Near x :=
  h.toRun.near (by price only [hx, h.nonneg])
    fun _ hy => (h.cut (Ioc_subset_Icc_self hy)).parts.1.1

private lemma one (h : r.Live 1) : r.t.h/16 < r.q 1 := by
  have n := h.near le_rfl
  have le : 1/16 < exp (r.R 1) := calc
    _ < exp (-1) := by
      rw [exp_neg]
      price only [exp_one_lt_three]
    _ ≤ _ := exp_le_exp.mpr (abs_le.mp n.R).1
  rw [n.active.q_exp (c := .right) (by rw [Flank.sign]; norm_num), Flank.sign,
    show r.w 1 = 0 from r.w_sign .right, mul_zero, zero_add]
  price only [le, r.t.h_pos]

lemma floor (h : r.Live x) (hx : 1 ≤ x) : r.t.h/16 ≤ r.q x := by
  rcases hx.eq_or_lt with eq | lt
  · subst x; exact h.one.le
  have := h.parts.2.2
  unfold entry at this
  price only [this, lt]

private lemma R_bound (hx : 1 < x) (q : r.q x ∈ Icc (r.t.h/16) 20) (k : |r.k x| ≤ 2) :
    |r.R x| < r.cap x := by
  let u := -r.k x * r.w x + r.R x
  let v := r.t.ρ^4
  have le : r.t.ρ ≤ v := le_self_pow₀ r.t.ρ_large.le (by decide)
  have e : exp u ∈ Icc (1/16) (20*v) := by
    rw [q_exp (c := .right) (by rw [Flank.sign]; price only [hx])
      (.inl (by price only [hx])), Flank.sign, one_mul] at q
    change r.t.h * exp u ∈ _ at q
    price only [q, r.t.h_pos, show r.t.h*v = 1 from r.t.scales.2]
  have bound : u ∈ Icc (-16) (20*v) := by
    have t := add_one_le_exp (-u)
    rw [exp_neg] at t
    price only [e, t, add_one_le_exp u]
  have w' : r.w x ∈ Icc 0 (x*v) := by
    rw [w, abs_of_pos (by price only [hx])]
    price only [hx, r.t.ρ_large, le]
  unfold u at bound
  change _ < 1000 * v * (1+x^2)
  price only [bound, w', k, hx, r.t.ρ_large, le]

lemma active (h : r.Live x) : r.Active x := by
  rcases le_or_gt x 1 with hx | hx
  · exact (h.near hx).active
  obtain ⟨⟨l, s⟩, f, _⟩ := h.parts
  unfold slack at s
  unfold flux at f
  have e : (r.st x).p = 1 - r.q x * r.l x := rfl
  have lo := h.floor hx.le
  have p : (r.st x).p ∈ Icc 0 1 := by
    price only [l, s, lo, r.t.h_pos, e]
  have k : |r.k x| ≤ 2 := by price only [p, f, r.t.ν_pos]
  have hl : |r.l x| ≤ 16*r.t.ρ^4 := by
    price only [p, e, l, lo, r.t.scales, r.t.h_pos]
  refine ⟨.inl (by price only [hx]), ?_, ?_, ?_, R_bound hx ⟨lo, by price only [p, s]⟩ k⟩
  · price only [lo, s, p, r.t.h_pos]
  · unfold cap
    price only [hl, r.t.ρ_large]
  · price only [k, r.cap_large x]

lemma ev (h : r.Live x) : Evol r.st x (r.speed x) :=
  h.toValid.evol h.active

lemma constrained (h : r.Live x) : (r.st x).Exact := by
  refine propagate (speed := r.speed) (a := 0)
    (h.toRun.left (by price only)).exact ?_
  rw [uIcc_of_le h.nonneg]
  exact fun _ hy => (h.cut hy).ev

lemma flux_eq (h : r.Live x) : r.flux x = (r.st x).N := by
  unfold flux
  price only [h.constrained.k_eq, r.coords x]

lemma outer (h : r.Live x) : (r.st x).Outer r.t :=
  ⟨h.constrained, by price only [r.q_sign x, h.nonneg, r.coords x], h.parts.1.1,
    sub_nonneg.mp h.parts.1.2,
    h.flux_eq ▸ h.parts.2.1, h.toRun.above h.active⟩

lemma df (h : r.Live x) :
    HasDerivAt r.flux (r.speed x * (r.st x).dN) x := by
  refine ((h.ev.dk.add (h.ev.dp.const_mul 2)).sub_const 1).congr_deriv ?_
  rw [dk]
  price only

end Live

lemma Live.short (h : r.Live x) (hx : 1 ≤ x) :
    (x-1)*r.t.h ≤ 1000 := by
  let F y := -(10*r.flux y + r.t.ν*(r.st y).p) - (r.t.h/32)*y
  have step : F 1 ≤ F x := by
    refine advance hx fun y hy => ?_
    have g := h.cut (y := y) ⟨zero_le_one.trans hy.1, hy.2⟩
    have yp := one_pos.trans_le hy.1
    refine ⟨_, ((g.df.const_mul 10).add (g.ev.dp.const_mul r.t.ν)).neg.sub
      ((hasDerivAt_id' y).const_mul (r.t.h/32)), ?_⟩
    have lower : r.q y ≤ r.speed y * r.t.ν := by
      rw [speed_eq _ (c := .right) (by rw [Flank.sign]; price only [yp]),
        Flank.sign, one_mul, mul_assoc, wDer, mul_assoc, r.t.scales.1, mul_one]
      price only [yp, r.q_sign y]
    have gain := mul_le_mul_of_nonneg_left g.outer.progress (r.speed_nonneg y)
    price only [gain, lower, g.floor hy.1]
  have one := h.cut (y := 1) ⟨zero_le_one, hx⟩
  unfold F at step
  price only [step, one.parts.2.1, h.parts.2.1, one.outer.p, h.outer.p, r.t.bounds]

/-! ### First exit and its stability -/

lemma Run.fails (h : r.Run) : ∃ x, 0 ≤ x ∧ r.gap x < 0 := by
  by_contra! hn
  let b := 1 + 1001/r.t.h
  have hb : 1 ≤ b := by unfold b; price only [r.t.h_pos]
  have l : r.Live b := ⟨h, zero_le_one.trans hb, fun y hy => hn y hy.1⟩
  have := l.short hb
  unfold b at this
  price only [this, r.t.h_pos]

structure Exit (r : Horizon) (x : ℝ) : Prop extends r.Live x where
  valid_time : 0 < x
  before : ∀ y ∈ Ico 0 x, 0 < r.gap y
  zero : r.gap x = 0

lemma Run.exists_exit (hr : r.Run) : ∃ x, r.Exit x := by
  obtain ⟨b, hb, hg⟩ := hr.fails
  obtain ⟨x, hx, he, hp⟩ := first_zero hr.toValid.gap_cont hr.gap_zero.le hg.le
  rw [uIcc_of_le hb] at hx
  rw [uIcc_of_le hx.1] at hp
  refine ⟨x, ⟨hr, hx.1, fun y hy => (hp y hy).1⟩, lt_of_le_of_ne hx.1 ?_,
    fun y hy => (hp y (Ico_subset_Icc_self hy)).2 hy.2.ne, he⟩
  rintro rfl; exact hr.gap_zero.ne' he

/-- First exit time. -/
def stop (r : Horizon) : ℝ := by
  classical
  exact if h : r.Run then h.exists_exit.choose else 0

lemma Run.exit (hr : r.Run) : r.Exit r.stop := by
  rw [stop, dite_eq_left hr]
  exact hr.exists_exit.choose_spec

/-- Entry section. -/
structure Entry (r : Horizon) (x : ℝ) : Prop where
  late : 1 < x
  q : r.q x = r.t.h/16
  p : (r.st x).p ≤ r.t.h/16

namespace Exit

lemma slack_pos (h : r.Exit x) : 0 < r.slack x := by
  have g := h.toLive
  refine lt_of_le_of_ne g.parts.1.2 (fun e => ?_)
  have le := barrier_slope h.valid_time (fun _ hy => (g.cut hy).parts.1.2) e.symm
    ((g.ev.dp.const_mul 20).sub g.ev.dq)
  have t := g.outer.repel (sub_eq_zero.mp e.symm).symm
  price only [le, mul_pos (r.speed_pos h.valid_time) t]

lemma upper (h : r.Exit x) : r.flux x < 1 - 4*r.t.ν := by
  have a := h.toRun.gap_zero
  have le : -r.flux 0 ≤ -r.flux x := by
    refine advance (f := fun y => -r.flux y) h.nonneg (fun y hy => ?_)
    have g := h.toLive.cut hy
    exact ⟨_, g.df.neg, by price only [g.outer.dN, r.speed_nonneg y]⟩
  unfold gap at a
  price only [a, le]

lemma enter (h : r.Exit x) (e : r.entry x = 0) : r.Entry x := by
  have g := h.toLive
  unfold entry at e
  have late : 1 < x := by
    refine lt_of_le_of_ne (by price only [e]) ?_
    rintro rfl
    price only [g.one, e]
  have q : r.q x = r.t.h/16 := by price only [e, late]
  have le := barrier_slope late
    (fun y hy => (g.cut ⟨zero_le_one.trans hy.1, hy.2⟩).floor hy.1) q (h.toValid.dq g.active)
  have k : 0 ≤ r.k x := by price only [le, r.speed_pos h.valid_time]
  exact ⟨late, q, g.outer.p_return q k⟩

lemma cases (h : r.Exit x) :
    r.l x = 0 ∨ r.flux x = -(1-4*r.t.ν) ∨ r.Entry x := by
  by_cases e : r.entry x = 0
  · exact .inr (.inr (h.enter e))
  have a := h.zero
  unfold gap at a
  price only [a, h.slack_pos, h.upper, e]

/-- Transversality of every exit. -/
lemma crosses (h : r.Exit x) : ∀ᶠ y in 𝓝[>] x, r.gap y < 0 := by
  have g := h.toLive
  have s := r.speed_pos h.valid_time
  rcases h.cases with hl | hf | e
  · have d := mul_neg_of_pos_of_neg s (g.outer.dl_neg hl)
    refine (outward hl (h.toValid.dl g.active) d).mono fun y hy => ?_
    unfold gap
    price only [hy]
  · have d := mul_neg_of_pos_of_neg s (g.outer.dN_neg (by price only [hf, g.flux_eq, r.t.bounds]))
    refine (outward hf g.df d).mono fun y hy => ?_
    unfold gap
    price only [hy]
  · have d : 0 < r.k x := by
      price only [e.p, g.outer.flux, g.constrained.k_eq, r.coords x, r.t.bounds]
    filter_upwards [self_mem_nhdsWithin,
      outward e.q (h.toValid.dq g.active) (by price only [s, d])] with y hy z
    unfold gap entry
    price only [hy, z, e.late]

end Exit

lemma Smooth.stop (hg : Smooth g ⊤) (run : ∀ p, (g p).Run) :
    Continuous (fun p => (g p).stop) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have up : ∀ᶠ q in 𝓝 p, ∀ y ∈ Icc 0 a, 0 < (g q).gap y := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro y hy
      exact ((hg.comp continuous_fst).gap continuous_snd).continuousAt.eventually
        (lt_mem_nhds ((run p).exit.before y ⟨hy.1, hy.2.trans_lt ha⟩))
    filter_upwards [up] with q hq
    by_contra! h
    exact (hq _ ⟨(run q).exit.nonneg, h⟩).ne' (run q).exit.zero
  · intro b hb
    obtain ⟨y, hy, h⟩ := (Eventually.and (Ioo_mem_nhdsGT hb) (run p).exit.crosses).exists
    filter_upwards [(hg.gap (continuous_const (y := y))).continuousAt.eventually
      (gt_mem_nhds h)] with q hq
    by_contra! hle
    exact not_lt_of_ge ((run q).exit.stays y
      ⟨(run p).exit.nonneg.trans hy.1.le, hy.2.le.trans hle⟩) hq

/-! ### Outcome

* If k at exit exceeds 4ν then we are at the entry section.
* For zero secondary amplitude, k at exit is at least 1/2.
* With a sufficiently large amplitude we couldn't get that far;
  so k at exit is at most 4ν.
-/

lemma Exit.of_high (h : r.Exit x) (hk : 4*r.t.ν < r.k x) : r.Entry x := by
  have g := h.toLive
  rcases h.cases with hl | hf | e
  · price only [hl, g.constrained.k_eq, (r.st x).p_eq, hk,
      g.outer.flux, r.coords x, r.t.ν_pos]
  · price only [hf, g.flux_eq, g.constrained.k_eq, hk, r.coords x, g.outer.p]
  · exact e

lemma Run.bottom (h : r.Run) (he : r.Empty .right) :
    1/2 ≤ r.k r.stop := by
  have g := h.exit.toLive
  have n := he.moments h.toValid g.active (by rw [Flank.sign, one_mul]; exact g.nonneg)
  rcases h.exit.cases with hl | hf | e
  · price only [hl, n, g.constrained.relation, r.coords r.stop, g.outer.flux, r.t.ν_pos]
  · price only [n, hf, g.flux_eq, r.t.bounds]
  · price only [n, e.p, g.constrained.k_eq, r.coords r.stop, r.t.bounds]

/-! ### Large amplitude -/

/-- Tail chosen for the shot. -/
def second (a m : ℝ) := a * band ((m-420)*0.1)

lemma second_support {a m} (h : second a m ≠ 0) : m ∈ Icc 400 440 := by
  rw [second, ne_eq, mul_eq_zero, not_or] at h
  price only [band_support h.2]

lemma second_free {a : P → ℝ} (ha : Continuous a) (pos : ∀ p, 0 ≤ a p) :
    Free (fun p => second (a p)) where
  reg p m := by
    unfold second band
    est_core
    exact ha
  support p m hm := by price only [second_support hm]
  positive p m := mul_nonneg (pos p) (band_nonneg ..)

def huge := 100 * exp 2
lemma huge_pos : 0 < huge := mul_pos (by norm_num) (exp_pos _)

lemma Live.integral_lower (h : r.Live 1) (m) :
    -2 ≤ ∫ y in (-1 : ℝ)..1, r.rate (.tail .right) m y := by
  have rate y (hy : y ∈ Icc (-1) 1) : -1 ≤ r.rate (.tail .right) m y := by
    have n := (h.toRun.near (abs_le.mpr hy) (fun z hz =>
      (h.cut ⟨hz.1.le, hz.2.trans hy.2⟩).parts.1.1)).toCore
    have cf : r.coef y m ≤ 2 := recip_le _
    rw [Horizon.rate, Wing.sign]
    price only [cf, n.l, r.speed_nonneg y, n.speed_bound.1, r.t.bounds]
  have z := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => -1)
    (by norm_num) intervalIntegrable_const ((h.toValid.rate_cont _ _).intervalIntegrable ..) rate
  rw [intervalIntegral.integral_const, smul_eq_mul, show (1- -1 : ℝ)*-1 = -2 by norm_num] at z
  exact z

lemma Live.big_W (h : r.Live 1) (he : r.gas (.tail .right) = second huge)
    {v} (hv : v ∈ Icc (-20.6 : ℝ) (-20.4)) :
    100 ≤ (r.st 1).W v := by
  have one : r.H 0 .right 1 = 1 := r.H_sign .right
  rw [h.toValid.W_tail h.active (by price only [hv]),
    T_side (c := .right) (by rw [Flank.sign]; norm_num), one, mul_one,
    packet, he, h.anchor, Flank.sign]
  have mm : ((r.st 1).μ v - 420)*0.1 ∈ Icc (-1) 1 := by
    price only [μ_eq r 1 v, (h.near le_rfl).toCore.q_bound, hv, r.t.bounds]
  rw [second, band_one mm, mul_one, huge, mul_assoc, ← exp_add]
  exact le_mul_of_one_le_right (by norm_num)
    (one_le_exp (by price only [h.integral_lower ((r.st 1).μ v)]))

lemma Run.top (h : r.Run) (he : r.gas (.tail .right) = second huge) :
    r.k r.stop ≤ 4*r.t.ν := by
  by_contra! hk
  have l := h.exit.toLive.cut ⟨zero_le_one, (h.exit.of_high hk).late.le⟩
  have hi := l.outer.toPhysical.c_lower (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ hv => l.big_W he hv)
  price only [hi, l.outer.c]

/-! ### Shooting and stitching -/

/-- Finished exterior shot with k at exit in the target window. -/
structure Selected (r : Horizon) : Prop extends r.Exit r.stop where
  rate : r.k r.stop ∈ Ioo (0.9*(0.007*r.t.κ)) (1.1*(0.007*r.t.κ))

/-- Stitching to the primary shot. -/
structure Launch (r : Horizon) (p : Turn.Param) : Prop where
  target : r.t = p.1
  seam : r.st (-1) = Turn.st p (Turn.stop p)

private theorem startRun [WeaklyLocallyCompactSpace P] {f : P → Turn.Param}
    (hf : Continuous f) (hit : ∀ p, Turn.Hit (f p)) {a : P → ℝ}
    (ca : Continuous a) (pos : ∀ p, 0 ≤ a p) :
    ∃ g : P → Horizon, Smooth g ⊤ ∧ ∀ p, (g p).Run ∧
      (g p).Launch (f p) ∧ (g p).gas (.tail .right) = second (a p) := by
  obtain ⟨g, hg, start⟩ := solve ((Series.sample Turn.reg Turn.continuous_stop).comp hf)
    hf.fst (fun p => (hit p).primed) (second_free ca pos)
  refine ⟨g, hg, fun p => ?_⟩
  obtain ⟨hs, seam, target, gas⟩ := start p
  have w := (hit p).safe.endpoint
  refine ⟨⟨hs, ?_, ?_⟩, ⟨target, seam⟩, by rw [gas]; rfl⟩
  · exact seam.symm ▸ w.M
  rw [target, gas]
  intro i m
  have band i (hm : (Turn.st (f p) (Turn.stop (f p))).wingData i m ≠ 0) :
      3 - (f p).1.h ≤ m := by
    obtain ⟨v, hv, e⟩ := w.toPhysical.of_wingData (hit p).primed.q.1.le hm
    exact (w.band v hv).trans e.le
  cases i with
  | plus => exact band .plus
  | tail d =>
    cases d with
    | left => exact band (.tail .left)
    | right =>
      exact fun hm => le_trans (by price only [(f p).1.h_pos])
        (second_support (a := a p) hm).1

/-- Select a path of exterior shots over a reparametrized
path of primary shots (fixing naturals). -/
theorem shoot {f : ℝ → Turn.Param} (hf : Continuous f) (hit : ∀ y, Turn.Hit (f y)) :
    ∃ (p : ℝ → ℝ) (g : ℝ → Horizon), Continuous p ∧ Smooth g ⊤ ∧
      (∀ n : ℕ, p n = n) ∧
      ∀ x, (g x).Selected ∧ (g x).Launch (f (p x)) := by
  let a (z : I × ℝ) := z.1.val * huge
  obtain ⟨g, hg, spec⟩ := startRun (hf.comp continuous_snd) (fun _ => hit _) (a := a)
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    (fun z => mul_nonneg z.1.property.1 huge_pos.le)
  have run z := (spec z).1
  have low y : 1.1*(0.007*(g (0, y)).t.κ) ≤ (g (0, y)).k (g (0, y)).stop := by
    have e : (g (0, y)).Empty .right := by
      intro m
      rw [(spec _).2.2, second]
      change 0 * huge * _ = _
      rw [zero_mul, zero_mul]
    price only [(run _).bottom e, (g (0, y)).t.bounds]
  have high y : (g (1, y)).k (g (1, y)).stop ≤ 0.9*(0.007*(g (1, y)).t.κ) := by
    have e : (g (1, y)).gas (.tail .right) = second huge :=
      (spec _).2.2.trans (congrArg second (one_mul _))
    price only [(run _).top e, (g (1, y)).t.bounds]
  obtain ⟨p, hp, h, cover⟩ := shoot_band (fun z => (g z).k (g z).stop) (fun z => 0.007*(g z).t.κ)
    (hg.sample (hg.stop run)).k (continuous_const.mul (Target.continuous_κ.comp hg.t))
    (fun z => mul_pos (by norm_num) (g z).t.κ_pos) low high
  exact ⟨_, _, hp.snd, hg.comp hp, cover,
    fun x => ⟨⟨(run _).exit, h x⟩, (spec _).2.1⟩⟩

end Horizon

/-! ## Second horizon -/

namespace Target

/-- Target used in the return chart, shrinking h for its entry section. -/
def half (t : Target) : Target := ⟨t.κ/2, by price only [t.bounds]⟩

lemma continuous_half : Continuous half := (continuous_κ.div_const _).subtype_mk _

lemma halves (t : Target) :
    t.half.κ = t.κ/2 ∧ t.half.ν = t.ν/2 ∧ t.half.h = t.h/16 := by
  have eq : t.half.ν = t.ν/2 := by
    price only [show t.half.κ = t.κ/2 from rfl, t.bounds, t.half.bounds]
  refine ⟨rfl, eq, ?_⟩
  rw [h, h, eq]
  ring

lemma Thin.half {t : Target} {n} (h : t.Thin n) : t.half.Thin n := by
  unfold Thin at *
  price only [h, t.halves]

end Target

namespace Horizon

variable {r : Horizon} {g : P → Horizon}

namespace Selected

lemma enter (h : r.Selected) : r.Entry r.stop :=
  h.toExit.of_high (by price only [h.rate, r.t.bounds])

lemma endq (h : r.Selected) : (r.st r.stop).q = r.t.h/16 := h.enter.q

lemma endpos (h : r.Selected) : 0 < (r.st r.stop).q :=
  h.endq.symm ▸ by price only [r.t.h_pos]

lemma primed (h : r.Selected) : Primed r.t.half (r.st r.stop).rev .right := by
  refine ⟨h.toLive.constrained.rev_exact h.endpos, ?_, ?_, ?_⟩
  · rw [rev_q, Flank.sign, one_mul, r.t.halves.2.2, h.endq]
  · rw [rev_k, (r.coords _).2.2]
    price only [h.rate, r.t.halves, r.t.bounds]
  · rw [rev_l, h.endq]
    price only [h.enter.p, h.toLive.outer.p, r.t.h_pos]

lemma right_pos (h : r.Selected) {x} (hx : x ∈ Icc 0 r.stop) : 0 < r.l x := by
  rcases hx.2.eq_or_lt with e | e
  · subst x
    price only [h.enter.p, h.endq, r.coords r.stop, (r.st r.stop).p_eq, r.t.bounds]
  · exact lt_of_lt_of_le (h.before x ⟨hx.1, e⟩) ((min_le_left ..).trans (min_le_left ..))

/-- Length from first horizon to entry. -/
lemma long (h : r.Selected) : r.clock 0 + 1.5 < r.clock r.stop := by
  have le : r.clock 0 + 2*(r.st 0).p ≤ r.clock r.stop + 2*(r.st r.stop).p := by
    refine advance (f := fun y => r.clock y + 2*(r.st y).p) h.nonneg (fun y hy => ?_)
    have g := h.toLive.cut hy
    refine ⟨_, (h.toValid.dc y).add (g.ev.dp.const_mul 2), ?_⟩
    price only [g.outer.dp, r.speed_nonneg y]
  price only [le, r.p_zero, h.enter.p, r.t.bounds]

end Selected

/-- Stitching the second horizon solution. -/
structure Link (r m : Horizon) : Prop where
  target : r.t = m.t.half
  seam : r.st 1 = (m.st m.stop).rev

/-- Use the second horizon solver in the reversed gauge,
with anchor where we stopped the exterior shot. -/
theorem return_chart [WeaklyLocallyCompactSpace P] (hg : Smooth g ⊤)
    (sel : ∀ p, (g p).Selected) :
    ∃ r : P → Horizon, Smooth r ⊤ ∧ ∀ p, (r p).Return ∧ (r p).Link (g p) := by
  have s := (hg.sample (hg.stop (fun p => (sel p).toRun))).rev (fun p => (sel p).endpos)
  have zero : Free (fun _ : P => fun _ => 0) :=
    ⟨fun _ _ => joint_const, fun _ _ h => (h rfl).elim, fun _ _ => le_rfl⟩
  obtain ⟨r, hr, start⟩ := solve s (Target.continuous_half.comp hg.t)
    (fun p => (sel p).primed) zero
  refine ⟨r, hr, fun p => ?_⟩
  obtain ⟨h, seam, t, gas⟩ := start p
  exact ⟨⟨h, fun m => by rw [gas]; rfl⟩, ⟨t, seam⟩⟩

end Horizon

/-! ## Finished shot -/

/-- Three solver pieces, in order. -/
structure Shot where
  turn : Turn.Param
  middle : Horizon
  back : Horizon

namespace Shot

structure Good (s : Shot) : Prop where
  hit : Turn.Hit s.turn
  middle : s.middle.Selected
  back : s.back.Return
  launch : s.middle.Launch s.turn
  link : s.back.Link s.middle

structure Family (f : P → Shot) : Prop where
  good (p) : (f p).Good
  turn : Continuous (fun p => (f p).turn)
  middle : Horizon.Smooth (fun p => (f p).middle) ⊤
  back : Horizon.Smooth (fun p => (f p).back) ⊤

abbrev t (s : Shot) := s.turn.1

/-- y coordinate at turn joint. -/
def joint (s : Shot) := Turn.clock s.turn (Turn.stop s.turn)
/-- First horizon location. -/
def c (s : Shot) := s.joint + s.middle.clock 0
/-- Entry section location. -/
def entry (s : Shot) := s.joint + s.middle.clock s.middle.stop
/-- Second horizon location. -/
def d (s : Shot) := s.entry - s.back.clock 0

/-- Rate at first horizon. -/
def κ (s : Shot) := -s.middle.k 0
/-- Rate at second horizon. -/
def χ (s : Shot) := -s.back.k 0

variable {s : Shot}

namespace Good

lemma c (h : s.Good) : 1 < s.c := by
  refine h.hit.long.trans (lt_add_of_pos_right _ ?_)
  exact h.middle.toStart.clock.ge.trans_lt
    (h.middle.toValid.clock_inc (by rw [Flank.sign]; norm_num))

lemma d (h : s.Good) : s.c + 1.5 < s.d := by
  have neg : s.back.clock 0 < 0 :=
    (h.back.toValid.clock_inc (by show (0 : ℝ) < 1; norm_num)).trans_le h.back.toStart.clock.le
  unfold Shot.c Shot.d entry
  price only [neg, h.middle.long]

lemma rate (h : s.Good) : s.κ ∈ Ioo (0.89*s.t.κ) (1.11*s.t.κ) := by
  have d := (h.middle.toRun.left (x := 0) (by price only)).drift
  rw [h.middle.anchor, Flank.sign, ← (s.middle.coords (-1)).2.2,
    h.launch.seam, h.launch.target] at d
  unfold Shot.κ t
  price only [d, h.hit.end_rate, s.turn.1.bounds]

lemma diagonal (h : s.Good) : s.χ ∈ Ioo (0.005*s.κ) (0.009*s.κ) := by
  have d := (h.back.near (x := 0) (by price only)).drift
  rw [h.back.anchor, Flank.sign, ← (s.back.coords 1).2.2, h.link.seam, rev_k,
    (s.middle.coords s.middle.stop).2.2, h.link.target] at d
  have r := h.rate
  rw [t, ← h.launch.target] at r
  unfold χ
  price only [r, d, h.middle.rate, s.middle.t.halves, s.middle.t.bounds]

end Good

namespace Family

variable {f : P → Shot}

lemma joint (h : Family f) : Continuous (fun p => (f p).joint) :=
  (continuous_sample Turn.clock_reg Turn.continuous_stop).comp h.turn

lemma c (h : Family f) : Continuous (fun p => (f p).c) :=
  h.joint.add (continuous_sample h.middle.clock continuous_const)

lemma stop (h : Family f) : Continuous (fun p => (f p).middle.stop) :=
  h.middle.stop fun p => (h.good p).middle.toRun

lemma entry (h : Family f) : Continuous (fun p => (f p).entry) :=
  h.joint.add (continuous_sample h.middle.clock h.stop)

lemma d (h : Family f) : Continuous (fun p => (f p).d) :=
  h.entry.sub (continuous_sample h.back.clock continuous_const)

end Family

/-- Family of finished shots. The targets are uniformly small,
and the rates get arbitrarily small. -/
theorem build {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → Shot, Family f ∧ (∀ x, (f x).t.κ ≤ ε) ∧ ∀ δ > 0, ∃ x, (f x).κ < δ := by
  obtain ⟨a, ha, hits, small, tiny⟩ := Turn.shots hε
  obtain ⟨p, m, hp, hm, cover, sel⟩ := Horizon.shoot ha hits
  obtain ⟨r, hr, back⟩ := Horizon.return_chart hm (fun x => (sel x).1)
  let f (x) : Shot := ⟨a (p x), m x, r x⟩
  have good x : (f x).Good :=
    ⟨hits _, (sel x).1, (back x).1, (sel x).2, (back x).2⟩
  refine ⟨f, ⟨good, ha.comp hp, hm, hr⟩, fun _ => small _, fun δ hδ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2/δ)
  have e : (f n).t.κ * n ≤ 1 := by
    change (a (p n)).1.κ * n ≤ 1
    rw [cover n]
    exact tiny n
  exact ⟨n, by price only [(good n).rate, e, hδ, hn]⟩

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
