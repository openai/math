module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop.RigNPolygonStock
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# One block of the scaffold

The short loops allow shipping the paths while keeping every vertex bend
on scale b and pointed horizontally, for arbitrarily long durations. This
file treats a pair of knots and a loop between them; the ends may have
nearby prescribed headings. We use a quartic Hermite arc confined at
leading order to the prescribed plane, and a transverse zigzag determining
the turns at scale b. We time the trip by shooting the loop amplitude.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Moderately tilted primary heading. -/
structure Poised (x : V 3) : Prop where
  first : x 0 = 1
  second : |x 1| ≤ 0.4
  third : |x 2| ≤ 0.4

def crossBar (m : ℝ) : V 3 := ![0, 1, m]

@[fun_prop] lemma cd_crossBar {n : WithTop ℕ∞} : ContDiff ℝ n crossBar := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_id

/-- Suitable plane and a direction in it. -/
structure Flat (m : ℝ) (v : V 3) : Prop where
  slope : |m| ≤ 0.1
  plane : ∃ c, |c| ≤ 0.5 ∧ v 2 = m * v 1 + c * v 0
  wide : Wide v

lemma Flat.pitch {m v} (h : Flat m v) : |dir v 2| ≤ 0.6 := by
  obtain ⟨c, hc, he⟩ := h.plane
  have r (i) : |v i| ≤ rad v := (norm_le_pi_norm v i).trans (norm_le_rad _)
  have rp := rad_pos_iff.mpr h.wide.ne
  rw [dir, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos rp, inv_mul_le_iff₀ rp, he]
  apply le_trans (abs_add_le ..)
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h.slope (r 1) (abs_nonneg _) (by norm_num))
    (mul_le_mul hc (r 0) (abs_nonneg _) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

lemma Poised.span {x m} (h : Poised x) (hm : |m| ≤ 0.1)
    {a b : ℝ} (hab : a = 0 → b ≠ 0) : Flat m (a • x + b • crossBar m) := by
  refine ⟨hm, ⟨x 2 - m * x 1, ?_, ?_⟩, ?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add h.third (mul_le_mul hm h.second (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · change a * x 2 + b * m = m * (a * x 1 + b * 1) + (x 2 - m * x 1) * (a * x 0 + b * 0)
    rw [h.first]; ring
  · by_cases ha : a = 0
    · right; change a * x 1 + b * 1 ≠ 0
      rw [ha, zero_mul, zero_add, mul_one]; exact hab ha
    · left; change a * x 0 + b * 0 ≠ 0
      rwa [h.first, mul_zero, add_zero, mul_one]

lemma Poised.flat {x m} (h : Poised x) (hm : |m| ≤ 0.1) : Flat m x := by
  simpa only [zero_smul, one_smul, add_zero] using h.span hm (a := 1) (b := 0) (by simp)

/-! ## Hermite arc -/

/-- Coefficients (excluding the constant). -/
abbrev Coeff := V 3 × V 3 × V 3 × V 3

def divide (x : Coeff) (t u : ℝ) :=
  x.1 + (t + u) • x.2.1 + (t^2 + t * u + u^2) • x.2.2.1 + ((t + u) * (t^2 + u^2)) • x.2.2.2

def arc (x : Coeff) (t : ℝ) := t • divide x 0 t

def hermite (m : ℝ) (x y v : V 3) : Coeff :=
  let Y := crossBar m
  (x, (3 : ℝ) • v - (2 : ℝ) • x - y + Y, x + y - (2 : ℝ) • (v + Y), Y)

lemma chord_arc (x : Coeff) (t u : ℝ) :
    arc x u - arc x t = (u - t) • divide x t u := by
  unfold arc divide
  module

@[simp] lemma arc_zero (x : Coeff) : arc x 0 = 0 := zero_smul ..

@[simp] lemma arc_one (m x y v) : arc (hermite m x y v) 1 = v := by
  dsimp only [arc, hermite, divide]
  module

@[simp] lemma slope_zero (m x y v) : divide (hermite m x y v) 0 0 = x := by
  simp [divide, hermite]

@[simp] lemma slope_one (m x y v) : divide (hermite m x y v) 1 1 = y := by
  dsimp only [divide, hermite]
  module

def orbit (m : ℝ) (x : V 3) (t : ℝ) := divide (hermite m x x 0) t t

lemma Poised.orbit_flat {m x} (hx : Poised x) (hm : |m| ≤ 0.1) (t) : Flat m (orbit m x t) := by
  rw [show orbit m x t = (1 - 6 * t + 6 * t^2) • x + (2 * (t * (1 - t) * (1 - 2 * t))) • crossBar m from by
    dsimp only [orbit, divide, hermite]; module]
  apply hx.span hm
  intro h
  refine mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · rintro rfl; norm_num at h
  · intro he; rw [← sub_eq_zero.mp he] at h; norm_num at h
  · intro he; rw [show t = 1 / 2 by linarith only [he]] at h; norm_num at h

lemma cd_divide : ContDiff ℝ 1 (fun p : Coeff × ℝ × ℝ => divide p.1 p.2.1 p.2.2) := by
  unfold divide
  fun_prop

lemma c_arc : Continuous (fun p : Coeff × ℝ => arc p.1 p.2) :=
  continuous_snd.smul (cd_divide.continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

lemma c_hermite : Continuous (fun p : ℝ × V 3 × V 3 × V 3 => hermite p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have := (cd_crossBar (n := 1)).continuous
  unfold hermite
  fun_prop

/-! ## Loop -/

/-- Input data for one loop: start, finish, headings, plane slope. -/
structure Loop where
  start : V 4
  finish : V 4
  x : V 3
  y : V 3
  m : ℝ
  deriving Inhabited

def parity (i : ℤ) : ℝ := if Even i then 1 else -1

lemma parity_next (i) : parity (i + 1) = -parity i := by
  simp only [parity, Int.even_add_one]
  by_cases h : Even i <;> simp [h]

lemma abs_parity (i) : |parity i| = 1 := by unfold parity; split <;> simp

lemma parity_translate {i j : ℤ} (h : Even j) : parity (i + j) = parity i := by
  simp only [parity, Int.even_add, h, iff_true]

section
variable [Stock]

section
variable [UIdx]

def beat (i : ℤ) : ℝ := i / (block : ℝ)

/-- Nominal tooth at event z, heading x. -/
def saw (z : V 4) (x : V 3) : V 3 :=
  tooth (M 0 z) (erect (M 0 z)) x

def range : Set ℝ := Icc s.a s.a⁻¹

namespace Loop

variable (k : Loop) (r : ℝ)

def echo (t : ℝ) : Loop := ⟨post t k.start, post t k.finish, k.x, k.y, k.m⟩

def gap := sp k.finish - sp k.start

def drift := (r * s.d)⁻¹ • k.gap

def coeff := hermite k.m k.x k.y (k.drift r)

def jet (i) := divide (k.coeff r) (beat i) (beat i)

def twig (i) := saw k.start (orbit k.m k.x (beat i))

def fuzz (i) := ((1 - parity i) / 4) • k.twig i

def slot (i) :=
  sp k.start + (r * s.d) • arc (k.coeff r) (beat i) + (r * unit) • s.b • k.fuzz i

def bank (i) := divide (k.coeff r) (beat i) (beat (i + 1))

def kick (i) := k.bank r i + s.b • (k.fuzz (i + 1) - k.fuzz i)

def climb (i) (t) :=
  let z := tx t (k.slot r i)
  t + r * unit * (sail (M 0) z (r * unit) (k.kick r i)).r

def datetime (i : ℤ) :=
  @Nat.rec (fun _ => ℝ) (k.start 0) (fun i => k.climb r i) i.toNat

def mark (i) := tx (k.datetime r i) (k.slot r i)

def duration := k.datetime r block - k.start 0

def Success : Prop := r ∈ range ∧ k.duration r = lag k.start k.finish

/-- Loop amplitude found by shooting. -/
def amp := Classical.epsilon k.Success

def node := k.mark k.amp

def head := k.jet k.amp

end Loop
end

section
variable [UIdx]

@[simp] lemma beat_zero : beat 0 = 0 := by simp [beat]

lemma SetUp.beat_block (h : SetUp) : beat block = 1 :=
  div_self h.block_pos.ne'

lemma beat_step (i) : beat (i + 1) - beat i = (block : ℝ)⁻¹ := by
  simp [beat, ←sub_div]

lemma SetUp.beat_mem (h : SetUp) {i} (hi : i ∈ Icc 0 block) :
    beat i ∈ Icc 0 1 :=
  ⟨div_nonneg (Int.cast_nonneg hi.1) h.block_pos.le,
   (div_le_one h.block_pos).mpr (Int.cast_le.mpr hi.2)⟩

lemma SetUp.blocked (h : SetUp) : 0 < block := lt_of_lt_of_le (by decide) h.block_lo

namespace Loop
open SmoothBranching.Extensions

variable (k : Loop) (r : ℝ)

@[simp] lemma fuzz_even {i} (hi : Even i) : k.fuzz i = 0 := by simp [fuzz, parity, hi]

lemma jet_zero : k.jet r 0 = k.x := by simp [jet, coeff]

lemma head_zero : k.head 0 = k.x := k.jet_zero _

lemma jet_block (h : SetUp) : k.jet r block = k.y := by simp [jet, coeff, h.beat_block]

lemma head_block (h : SetUp) : k.head block = k.y := k.jet_block _ h

@[simp] lemma sp_mark (i) : sp (k.mark r i) = k.slot r i := sp_tx ..
@[simp] lemma mark_time (i) : k.mark r i 0 = k.datetime r i := tx_zero ..

@[simp] lemma datetime_zero : k.datetime r 0 = k.start 0 := rfl

lemma datetime_step {i} (hi : 0 ≤ i) :
    k.datetime r (i + 1) = k.climb r i (k.datetime r i) := by
  lift i to ℕ using hi
  rw [← Int.natCast_succ]
  rfl

@[simp] lemma slot_zero : k.slot r 0 = sp k.start := by simp [slot]
lemma mark_zero : k.mark r 0 = k.start := by simp [mark]

lemma node_zero : k.node 0 = k.start := k.mark_zero _

lemma slot_step (i) :
    k.slot r (i + 1) - k.slot r i = (r * unit) • k.kick r i := by
  rw [slot, slot, add_sub_add_comm, add_sub_add_left_eq_sub,
    ← smul_sub, chord_arc, beat_step, kick, smul_add, smul_smul]
  rw [show r * s.d * (block : ℝ)⁻¹ = r * unit by rw [unit, div_eq_mul_inv, mul_assoc]]
  rw [smul_sub, smul_sub]
  rfl

lemma throw_mark {i} (hr : r * unit ≠ 0) :
    throwV (r * unit) (k.mark r i) (k.mark r (i + 1)) = k.kick r i := by
  rw [throwV, sp_sub, sp_mark, sp_mark, slot_step, inv_smul_smul₀ hr]

lemma lag_mark {i} (hi : 0 ≤ i) :
    lag (k.mark r i) (k.mark r (i + 1)) =
      r * unit * (sail (M 0) (k.mark r i) (r * unit) (k.kick r i)).r := by
  simp only [lag, tx_zero, datetime_step _ _ hi, climb, add_sub_cancel_left, mark]

lemma slot_block (h : SetUp) (hr : 0 < r) : k.slot r block = sp k.finish := by
  rw [slot, h.beat_block, fuzz_even k h.even_block, smul_zero, smul_zero, add_zero,
    coeff, arc_one, drift, smul_inv_smul₀ (mul_pos hr h.d_pos).ne', gap, add_sub_cancel]

lemma mark_block (h : SetUp) (hr : k.Success r) :
    k.mark r block = k.finish := by
  rw [mark, sub_left_inj.mp hr.2, k.slot_block _ h (h.a_pos.trans_le hr.1.1), tx_sp]

lemma c_coeff (hr : r * s.d ≠ 0) : ContinuousAt k.coeff r :=
  c_hermite.continuousAt.comp (continuousAt_const.prodMk (continuousAt_const.prodMk
    (continuousAt_const.prodMk (((continuousAt_id.mul continuousAt_const).inv₀ hr).smul continuousAt_const))))

lemma c_slot (hr : r * s.d ≠ 0) (i) : ContinuousAt (k.slot · i) r :=
  (continuousAt_const.add ((continuousAt_id.mul continuousAt_const).smul
    (c_arc.continuousAt.comp ((k.c_coeff r hr).prodMk continuousAt_const)))).add
    ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)

lemma c_kick (hr : r * s.d ≠ 0) (i) : ContinuousAt (k.kick · i) r :=
  (cd_divide.continuous.continuousAt.comp ((k.c_coeff r hr).prodMk
    (continuousAt_const (y := (beat i, beat (i + 1)))))).add
    continuousAt_const

lemma c_duration (h : SetUp) (hr : r ∈ range)
    (hg : ∀ i ∈ Ico 0 block, Green (M 0) (k.mark r i) (r * unit) (k.kick r i)) :
    ContinuousAt k.duration r := by
  have nz := (mul_pos (h.a_pos.trans_le hr.1) h.d_pos).ne'
  have hc (i) (hi : 0 ≤ i) (hb : i ≤ block) : ContinuousAt (k.datetime · i) r := by
    induction i, hi using Int.leInduction with
    | base => exact continuousAt_const
    | succ i hi ih =>
      have hi' := ih (by omega)
      have hz : ContinuousAt (k.mark · i) r := hi'.tx (k.c_slot r nz i)
      have hu : ContinuousAt (· * unit) r := continuousAt_id.mul continuousAt_const
      have he : ContinuousAt (fun r => sail (M 0) (k.mark r i) (r * unit) (k.kick r i)) r :=
        (hg i ⟨hi, by omega⟩).cd.continuousAt.comp (f := fun x => (k.mark x i, x * unit, k.kick x i))
          (hz.prodMk (hu.prodMk (k.c_kick r nz i)))
      simp only [datetime_step k _ hi]
      exact hi'.add (hu.mul he.fst)
  exact (hc block h.blocked.le le_rfl).sub continuousAt_const

end Loop
end

/-! ## Translations -/

section
variable (k : Loop) (t : ℝ) (h : Bichar.shift t (M 0) = M 0)

lemma saw_post (z x) (h : Bichar.shift t (M 0) = M 0) :
    saw (post t z) x = saw z x := by
  have g : M 0 (post t z) = M 0 z := congrFun h z
  rw [saw, g, saw]

namespace Loop

variable [UIdx]

lemma coeff_echo (r) : (k.echo t).coeff r = k.coeff r := by
  simp only [coeff, drift, gap, echo, post_sp]

lemma jet_echo (r i) : (k.echo t).jet r i = k.jet r i := by rw [jet, coeff_echo, jet]

include h

lemma fuzz_echo (i) : (k.echo t).fuzz i = k.fuzz i := by simp only [fuzz, twig, echo, saw_post _ _ _ h]

lemma slot_echo (r i) : (k.echo t).slot r i = k.slot r i := by
  rw [slot, slot, coeff_echo, fuzz_echo k t h]
  simp only [echo, post_sp]

lemma kick_echo (r i) : (k.echo t).kick r i = k.kick r i := by
  simp only [kick, bank, coeff_echo, fuzz_echo k t h]

lemma datetime_echo (r) {i} (hi : 0 ≤ i) :
    (k.echo t).datetime r i = k.datetime r i + t := by
  induction i, hi using Int.leInduction with
  | base => exact post_time ..
  | succ i hi ih =>
    rw [datetime_step _ _ hi, datetime_step k _ hi, ih]
    dsimp only [climb]
    rw [slot_echo k t h, kick_echo k t h, ←post_tx, ←sail_shift, h, add_right_comm]

lemma amp_echo (hs : SetUp) : (k.echo t).amp = k.amp := by
  unfold amp
  congr 1
  funext r
  rw [Success, duration, datetime_echo k t h r hs.blocked.le]
  simp only [echo, lag, post_time, add_sub_add_right_eq_sub, Success, duration]

lemma node_echo (hs : SetUp) {i} (hi : 0 ≤ i) :
    (k.echo t).node i = post t (k.node i) := by
  simp only [node, mark, amp_echo k t h hs, datetime_echo k t h _ hi, slot_echo k t h, post_tx]

lemma head_echo (hs : SetUp) (i) : (k.echo t).head i = k.head i := by
  simp only [head, amp_echo k t h hs, jet_echo]

end Loop
end

/-! ## Adding delays -/

omit [Stock] in
lemma upper_ray (f : ℤ → ℝ) {i j : ℤ} (h : i < j) :
    ∃ n ∈ Ico i j, f j - f i ≤ (j - i : ℝ) * (f (n + 1) - f n) := by
  obtain ⟨n, hn, e⟩ := Finset.exists_max_image (Finset.Ico i j) (fun n => f (n + 1) - f n)
    ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩
  refine ⟨n, Finset.mem_Ico.mp hn, ?_⟩
  suffices ∀ k, i ≤ k → k ≤ j → f k - f i ≤ (k - i : ℝ) * (f (n + 1) - f n) by exact this j h.le le_rfl
  intro k hk hk'
  induction k, hk using Int.leInduction with
  | base => simp
  | succ k hk ih =>
    push_cast
    rw [add_sub_right_comm, add_mul, one_mul, add_comm (_*_)]
    simpa only [sub_add_sub_cancel] using
      add_le_add (e k (Finset.mem_Ico.mpr ⟨hk, by omega⟩)) (ih (by omega))

omit [Stock] in
lemma lower_ray (f : ℤ → ℝ) {i j : ℤ} (h : i < j) :
    ∃ n ∈ Ico i j, (j - i : ℝ) * (f (n + 1) - f n) ≤ f j - f i := by
  obtain ⟨n, hn, e⟩ := upper_ray (fun n => -f n) h
  refine ⟨n, hn, ?_⟩
  rwa [← neg_sub', ← neg_sub', mul_neg, neg_le_neg_iff] at e

omit [Stock] in
lemma accrue {f : Hy (ℤ → ℝ)} {i j : Hy ℤ} {d : Hy ℝ}
    (h : Ev (i < j))
    (step : ∀ n : Hy ℤ, Ev (n ∈ Ico i j) →
      Ev (0 < f (n + 1) - f n) ∧ f (n + 1) - f n ≐ d) :
    Ev (0 < f j - f i) ∧ f j - f i ≐ (j - i : ℝ) * d := by
  obtain ⟨n, hn⟩ := ev_exists.mp (h.mono (upper_ray f))
  obtain ⟨m, hm⟩ := ev_exists.mp (h.mono (lower_ray f))
  have p := step n hn.left
  have q := step m hm.left
  have g : Ev (0 < (j - i : ℝ)) := h.mono fun e => sub_pos.mpr (Int.cast_lt.mpr e)
  constructor
  · ugrow [g, q, hm.right]
  ugrow [g, p, q, hn.right, hm.right]

/-! ## Uniform estimates -/

/-- Tooth computed with limiting metric at phase t. -/
def tine (t : ℝ) := tooth (hub t) (erect (hub t))

/-- Hypotheses for a successful loop. -/
structure Rehearsal (k : Hy Loop) where
  t : ℝ
  X : V 3
  m : ℝ
  here : Here k.start t
  pos : Ev (0 < lag k.start k.finish)
  span : lag k.start k.finish ≐ s.d
  gap : ‖k.gap‖ ≺ s.a * s.d
  lhs : k.x ↝ₛ X
  rhs : k.y ↝ₛ X
  plane : k.m ↝ₛ m
  slope : |m| ≤ 0.1
  poised : Poised X

variable [SiteCore] [Deal]

lemma Here.saw {z : Hy (V 4)} {t} (h : Here z t)
    {x : Hy (V 3)} {v} (hx : x ↝ₛ v) (hv : Wide v) :
    saw z x ↝ₛ tine t v :=
  let g := h.m_look (.const 0)
  (hub_scoped t).tooth_near g (g.map_nhds (plumb t).ce) hx hv

lemma beat_size {i : Hy ℤ} (h : Ev (i ∈ Icc 0 block)) : beat i ≲ 1 := by
  have e := (ready.and h).mono fun p => p.1.beat_mem p.2
  ugrow [e.left, e.right]

lemma beat_lim {i : Hy ℤ} (h : Ev (i ∈ Icc 0 block)) : ∃ a, beat i ↝ₛ a :=
  near_num (beat_size h)

omit [SiteCore] [Deal] in
lemma beat_close (i : Hy ℤ) : beat (i + 1) ≋[(block : ℝ)⁻¹] beat i := by
  simp only [Close.real, beat_step]
  exact .rfl

lemma beat_next {i : Hy ℤ} {a} (hi : beat i ↝ₛ a) : beat (i + 1) ↝ₛ a :=
  (beat_close i).symm.near hi (by drum [])

omit [Stock] [SiteCore] [Deal] in
lemma parity_lim (i : Hy ℤ) : ∃ e, parity i ↝ₛ e ∧ |e| = 1 := by
  have he : Ev (|parity i|=1) := .of_forall (abs_parity i)
  obtain ⟨e, h⟩ := near_num (x := parity i) (by ugrow [he])
  exact ⟨e, h, ((h.map_nhds continuous_abs.continuousAt).congr he).unique (.const 1)⟩

lemma ready_range : Ev (s.a ≤ s.a⁻¹) := by drum []

lemma shots {r : Hy ℝ} (hr : Ev (r ∈ range)) :
    Ev (0 < r) ∧ s.a ≲ r ∧ r ≲ s.a⁻¹ :=
  ⟨by drum [hr.left], by drum [hr.left], by drum [hr.left, hr.right]⟩

namespace Rehearsal

variable {k : Hy Loop} (h : Rehearsal k)
  {r : Hy ℝ} {i : Hy ℤ} {a : ℝ}

omit [SiteCore] [Deal] in
def v (a : ℝ) := orbit h.m h.X a

omit [SiteCore] [Deal] in
lemma flat (a) : Flat h.m (h.v a) := h.poised.orbit_flat h.slope a

include h

lemma drift (hr : Ev (r ∈ range)) : k.drift r ↝ₛ 0 :=
  near0.mpr (by unfold Loop.drift; vdrum [shots hr, h.gap])

lemma coeff (hr : Ev (r ∈ range)) : k.coeff r ↝ₛ hermite h.m h.X h.X 0 :=
  (h.plane.prodMk (h.lhs.prodMk (h.rhs.prodMk (h.drift hr)))).map_nhds c_hermite.continuousAt

lemma jet (hr : Ev (r ∈ range)) (hi : beat i ↝ₛ a) : k.jet r i ↝ₛ h.v a :=
  ((h.coeff hr).prodMk (hi.prodMk hi)).map_nhds cd_divide.continuous.continuousAt

lemma twig (hi : beat i ↝ₛ a) : k.twig i ↝ₛ tine h.t (h.v a) := by
  have c := (h.plane.prodMk (h.lhs.prodMk (h.lhs.prodMk (.const (0 : V 3))))).map_nhds
    c_hermite.continuousAt
  exact h.here.saw ((c.prodMk (hi.prodMk hi)).map_nhds cd_divide.continuous.continuousAt)
    (h.flat a).wide

lemma fuzz (hi : beat i ↝ₛ a) {e} (he : parity i ↝ₛ e) :
    k.fuzz i ↝ₛ ((1 - e) / 4) • tine h.t (h.v a) :=
  (((Near.const 1).sub he).div (.const 4) (by norm_num)).smul (h.twig hi)

lemma bank (hr : Ev (r ∈ range)) (hi : beat i ↝ₛ a) :
    k.jet r i ≋[(block : ℝ)⁻¹] k.bank r i :=
  (Close.rfl.pair (Close.rfl.pair (beat_close i).symm)).cd
    ((h.coeff hr).prodMk (hi.prodMk hi))
    ((h.coeff hr).prodMk (hi.prodMk (beat_next hi)))
    cd_divide.contDiffAt

lemma jet_step (hr : Ev (r ∈ range)) (hi : beat i ↝ₛ a) :
    k.jet r (i + 1) ≋[(block : ℝ)⁻¹] k.jet r i :=
  (Close.rfl.pair ((beat_close i).pair (beat_close i))).cd
    ((h.coeff hr).prodMk ((beat_next hi).prodMk (beat_next hi)))
    ((h.coeff hr).prodMk (hi.prodMk hi))
    cd_divide.contDiffAt

lemma zig (hr : Ev (r ∈ range)) (hi : beat i ↝ₛ a) {e} (he : parity i ↝ₛ e) :
    Sec s.b (k.kick r i) (k.jet r i) ((e / 2) • tine h.t (h.v a)) := by
  have he' : parity (i + 1) ↝ₛ -e := by simpa only [parity_next] using he.neg
  have g := (h.fuzz (beat_next hi) he').sub (h.fuzz hi he)
  rw [←sub_smul, show (1- -e) / 4 - (1 - e) / 4 = e / 2 by ring] at g
  exact (Sec.nudge (by drum []) g).right (.small (h.bank hr hi) chop)

lemma kick (hr : Ev (r ∈ range)) (hi : beat i ↝ₛ a) : k.kick r i ↝ₛ h.v a :=
  (h.zig hr hi (parity_lim i).choose_spec.1).shadow (by drum []) (by drum []) (h.jet hr hi)

lemma slot (hr : Ev (r ∈ range)) (hi : Ev (i ∈ Icc 0 block)) :
    sp (k.mark r i) ≋[r * s.d] sp k.start := by
  obtain ⟨u, hu⟩ := beat_lim hi
  obtain ⟨e, he, -⟩ := parity_lim i
  have j := ((h.coeff hr).prodMk hu).map_nhds c_arc.continuousAt
  simp only [Loop.sp_mark, Loop.slot, add_assoc, Close, add_sub_cancel_left]
  vdrum [j.shB, (h.fuzz hu he).shB]

lemma ticket (hr : Ev (r ∈ range)) (hi : Ev (i ∈ Icc 0 block)) :
    Ticket 0 (k.mark r i) (r * unit) (k.kick r i) := by
  obtain ⟨u, hu⟩ := beat_lim hi
  exact ⟨.const 0, (h.slot hr hi).symm.near h.here.center (by drum [shots hr]),
    near_zero_iff.mpr (by drum [shots hr]), (h.kick hr hu).shS (h.flat u).wide.ne⟩

lemma c_duration : Ev (ContinuousOn k.duration range) := by
  have g : Ev (∀ r ∈ range, ∀ i ∈ Ico 0 block,
      Green (M 0) (k.mark r i) (r * unit) (k.kick r i)) := by
    ship (r hr i hi)
    exact (h.ticket hr (hi.mono (fun e => Ico_subset_Icc_self e))).green
  filter_upwards [g, ready] with _ hg hs
  exact fun r hr => (k.c_duration r hs hr (hg r hr)).continuousWithinAt

lemma delay (hr : Ev (r ∈ range)) (hi : Ev (i ∈ Icc 0 block)) :
    Ev (0 < lag (k.mark r i) (k.mark r (i + 1))) ∧
    lag (k.mark r i) (k.mark r (i + 1)) ≐ r * unit := by
  have g := (h.ticket hr hi).bright
  have e := hi.mono fun hi => k.lag_mark r hi.1
  exact ⟨by drum [e, g.pos, shots hr], by drum [e, g.r]⟩

lemma elapsed {j : Hy ℤ} (hr : Ev (r ∈ range))
    (hi : Ev (0 ≤ i)) (hj : Ev (j ≤ block)) (hij : Ev (i < j)) :
    Ev (0 < k.datetime r j - k.datetime r i) ∧
    k.datetime r j - k.datetime r i ≐ (j - i : ℝ) * (r * unit) := by
  refine accrue (f := k.datetime r) hij ?_
  intro n hn
  have hm : Ev (n ∈ Icc 0 block) := by
    filter_upwards [hi, hj, hn] with _ u v w using ⟨u.trans w.1, w.2.le.trans v⟩
  exact h.delay hr hm

lemma duration (hr : Ev (r ∈ range)) : Ev (0 < k.duration r) ∧ k.duration r ≐ r * s.d := by
  have u := h.elapsed hr (.of_forall le_rfl) (.of_forall le_rfl) (ready.mono (·.blocked))
  simp only [Loop.datetime_zero, Int.cast_zero, sub_zero] at u
  unfold Loop.duration
  exact ⟨u.1, by drum [u]⟩

lemma success : Ev (k.Success k.amp) := by
  have u := h.duration (ready_range.mono left_mem_Icc.mpr)
  have v := h.duration (ready_range.mono right_mem_Icc.mpr)
  have l : Ev (k.duration s.a ≤ lag k.start k.finish) := by drum [u, h.span, h.pos]
  have r : Ev (lag k.start k.finish ≤ k.duration s.a⁻¹) := by drum [v, h.span]
  filter_upwards [ready_range, h.c_duration, l, r] with _ hs hc hl hr
  exact Classical.epsilon_spec (p := k.Success) (intermediate_value_Icc hs hc ⟨hl, hr⟩)

lemma shot : Ev (k.amp ∈ range) := h.success.left

lemma node_block : Ev (k.node block = k.finish) := by
  filter_upwards [ready, h.success] with _ hs g using k.mark_block _ hs g

lemma amp_size : Ev (0 < k.amp) ∧ k.amp ≐ 1 :=
  ⟨(shots h.shot).1, by drum [h.duration h.shot, h.success.right, h.span]⟩

lemma mark_close (hi : Ev (i ∈ Icc 0 block)) :
    k.node i ≋[s.d] k.start := by
  have u := (h.slot h.shot hi).mono (e := s.d) (by drum [h.amp_size])
  change sp (k.node i) ≋[s.d] sp k.start at u
  have v : k.node i 0 ≋[s.d] k.start 0 := by
    rcases ev_or.mp (hi.mono (fun p => p.1.eq_or_lt)) with eq|lt
    · apply Close.of_eq
      filter_upwards [eq] with _ e; rw [←e, k.node_zero]
    have b := h.elapsed h.shot (.of_forall le_rfl) hi.right lt
    simp only [Loop.datetime_zero, Int.cast_zero, sub_zero] at b
    rw [Close.real]
    have g : Ev ((i : ℝ) ≤ block) := hi.right.mono Int.cast_le.mpr
    have g' : Ev (0 < (i : ℝ)) := lt.mono Int.cast_pos.mpr
    simp only [Loop.node, Loop.mark_time]
    drum [b.2, h.amp_size, g, g']
  simpa only [tx_sp] using v.txV u

lemma node_here (hi : Ev (i ∈ Icc 0 block)) : Here (k.node i) h.t :=
  h.here.close (h.mark_close hi).symm (by drum [])

lemma heading (hi : Ev (i ∈ Icc 0 block)) :
    ∃ v, k.head i ↝ₛ v ∧ Flat h.m v := by
  obtain ⟨u, hu⟩ := beat_lim hi
  exact ⟨_, h.jet h.shot hu, h.flat _⟩

end Rehearsal

/-! ## Heading comparison -/

/-- Bending by an indicated coefficient at event z, on the scale b. -/
def Feather (z : Hy (V 4)) (w W : Hy (V 3)) (c : Hy ℝ) : Prop :=
  ∃ t v e, Here z t ∧ W ↝ₛ v ∧ Wide v ∧ c ↝ₛ e ∧ Sec s.b w W (e • tine t v)

def nudge [UIdx] (z : V 4) (w : V 3) (c : ℝ) :=
  w + s.b • c • saw z w

namespace Feather

variable {z z' : Hy (V 4)} {w W u : Hy (V 3)} {c d : Hy ℝ}
  {t : ℝ} {v : V 3} {e : ℝ}

lemma get (h : Feather z w W c) (hz : Here z t) (hW : W ↝ₛ v) (hc : c ↝ₛ e) :
    Sec s.b w W (e • tine t v) := by
  obtain ⟨t', _, _, ht, hv, g, he, k⟩ := h
  obtain rfl := hW.unique hv
  obtain rfl := hc.unique he
  rwa [(hz.saw hW g).unique (ht.saw hW g)]

lemma near (h : Feather z w W c) (hW : W ↝ₛ v) : w ↝ₛ v := by
  obtain ⟨_, _, _, _, _, _, _, k⟩ := h
  exact k.shadow (by drum []) (by drum []) hW

lemma nudged (hz : Here z t) (hW : W ↝ₛ v) (hv : Wide v) (hc : c ↝ₛ e) :
    Feather z (nudge z W c) W c :=
  ⟨_, _, _, hz, hW, hv, hc, .nudge (by drum []) (hc.smul (hz.saw hW hv))⟩

lemma symm (h : Feather z w W c) : Feather z W w (-c) := by
  obtain ⟨t, v, e, hz, hW, g, hc, k⟩ := h
  exact ⟨_, _, _, hz, k.shadow (by drum []) (by drum []) hW, g, hc.neg, by rw [neg_smul]; exact k.symm⟩

lemma trans (h : Feather z w u c) (j : Feather z u W d) : Feather z w W (c + d) := by
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := id h
  obtain ⟨t, v, e, hz, hW, g, hd, k⟩ := id j
  refine ⟨_, _, _, hz, hW, g, hc.add hd, ?_⟩
  rw [add_smul]
  exact (h.get hz (j.near hW) hc).trans k

omit [SiteCore] [Deal] in
lemma echo (h : Feather z w W c) (hz : ‖z' - z‖ ≺ 1) : Feather z' w W c := by
  obtain ⟨t, v, e, ht, g⟩ := h
  exact ⟨t, v, e, ht.echo hz, g⟩

omit [SiteCore] [Deal] in
lemma paste (h : Feather z w W c) (hu : Sec s.b u w 0) : Feather z u W c := by
  obtain ⟨_, _, _, hz, hW, g, hc, k⟩ := h
  exact ⟨_, _, _, hz, hW, g, hc, k.paste hu⟩

end Feather

/-! ## Steps -/

structure Tap (x y : Hy (V 4)) (r : Hy ℝ) : Prop extends fleeting : Fleeting 0 x y where
  scale : Ev (0 < r) ∧ r ≐ 1
  length : Ev (0 < lag x y) ∧ lag x y ≐ unit

def flipcar [UIdx] (x y : V 4) (r : ℝ) := throwV (r * unit) x y

namespace Tap

variable {x y : Hy (V 4)} {r : Hy ℝ} (h : Tap x y r)
include h

lemma hop : Hop 0 unit x y :=
  ⟨h.tune, h.center, near_zero_iff.mpr (by drum []), by drum [], h.fleeting.speed.trans h.length.2⟩

lemma close : x ≋[unit] y := by
  have ht : y 0 ≋[unit] x 0 := Close.real.mpr h.length.2.1
  have hs : sp y ≋[unit] sp x := by simpa only [Close, sp_sub] using h.hop.size.1
  simpa only [tx_sp] using (ht.txV hs).symm

lemma exact_step : Ev (late (M 0) unit x y = 0) := by
  filter_upwards [h.fleeting.caught h.hop.pos h.length.2] with _ e
  rw [late, ←e, lag, add_sub_cancel, sub_self]

end Tap

omit [SiteCore] [Deal] in
lemma tips {i : Hy ℤ} (hi : Ev (i ∈ Ico 0 block)) :
    Ev (i ∈ Icc 0 block) ∧ Ev (i + 1 ∈ Icc 0 block) :=
  ⟨hi.mono fun e => Ico_subset_Icc_self e, hi.mono fun e =>
    ⟨add_nonneg e.1 zero_le_one, Int.add_one_le_iff.mpr e.2⟩⟩

namespace Rehearsal

variable {k : Hy Loop} (h : Rehearsal k)
  {i : Hy ℤ} (hi : Ev (i ∈ Ico 0 block))
include h hi

lemma tap : Tap (k.node i) (k.node (i + 1)) k.amp := by
  unfold Loop.node
  have u := h.ticket h.shot (tips hi).1
  have d := h.delay h.shot (tips hi).1
  refine ⟨⟨.const 0, u.center, near_zero_iff.mpr (by drum [d, h.amp_size]), ?_⟩,
    h.amp_size, d.1, by drum [d, h.amp_size]⟩
  filter_upwards [u.green, hi, d.1, h.amp_size.1, ready.mono (·.unit_pos)] with _ hg e p g v
  have nz := (mul_pos g v).ne'
  have eq := k.throw_mark (i := i) _ nz
  rw [←eq] at hg
  have w := green_exact hg nz (by
    rw [late, serve, eq, ← k.lag_mark _ e.1, lag, add_sub_cancel, sub_self])
  exact ⟨(sub_pos.mp p).le, _, w.lives, congrArg Prod.fst w.exit⟩

lemma feather :
    let w : Hy (V 3) := flipcar (k.node i) (k.node (i + 1)) k.amp
    Feather (k.node i) w (k.head i) (parity i / 2) ∧
    Feather (k.node (i + 1)) w (k.head (i + 1)) (parity i / 2) := by
  intro w
  have eq : Ev (w = k.kick k.amp i) := by
    filter_upwards [h.amp_size.1, ready] with _ g hs
    exact k.throw_mark _ (mul_pos g hs.unit_pos).ne'
  obtain ⟨a, ha⟩ := beat_lim (tips hi).1
  obtain ⟨e, he, -⟩ := parity_lim i
  have hb := (h.zig h.shot ha he).paste (.of_eq eq)
  have he' := he.div (.const 2) (by norm_num)
  exact ⟨⟨_, _, _, h.node_here (tips hi).1, h.jet h.shot ha, (h.flat _).wide, he', hb⟩,
    ⟨_, _, _, h.node_here (tips hi).2, h.jet h.shot (beat_next ha), (h.flat _).wide,
      he', hb.right (.small (h.jet_step h.shot ha) chop)⟩⟩

end Rehearsal

end

lemma Here.congr [Radio] {x y : Hy (V 4)} {t} (h : Here x t) (e : Ev (x = y)) : Here y t := by
  obtain ⟨n, hx⟩ := h
  exact ⟨n, hx.congr (e.mono (congrArg (post _)))⟩

lemma Feather.congr [Stock]
    {z z' : Hy (V 4)} {w w' v v' : Hy (V 3)} {c c' : Hy ℝ}
    (h : Feather z w v c)
    (e : Ev (z = z' ∧ w = w' ∧ v = v' ∧ c = c')) :
    Feather z' w' v' c' := by
  obtain ⟨_, _, _, hz, hv, g, hc, hw⟩ := h
  exact ⟨_, _, _, hz.congr e.left, hv.congr e.right.right.left, g, hc.congr e.right.right.right,
    hw.like (e.mono fun a => congrArg₂ (·-·) a.2.1 a.2.2.1)⟩

lemma Tap.congr [Stock] {x y x' y' : Hy (V 4)} {r r' : Hy ℝ}
    (h : Tap x y r) (e : Ev (x = x' ∧ y = y' ∧ r = r')) :
    Tap x' y' r' := by
  have l := e.mono fun p => congrArg₂ lag p.1 p.2.1
  exact ⟨⟨h.tune, Near.congr h.center (e.left.mono (congrArg sp)), h.short.congr l,
    (e.and h.link).mono fun p => by rw [←p.1.1, ←p.1.2.1]; exact p.2⟩,
    ⟨by ugrow [e.right.right, h.scale], by ugrow [e.right.right, h.scale]⟩,
    by ugrow [l, h.length], by ugrow [l, h.length]⟩

/-! ## Stringing the loops

A row travels between two colors over n ticks (or stays at one color).
-/

structure Dye where
  tint : ℝ
  early : ℝ
  z : V 3
  x : V 3
  deriving Inhabited

def prism (a : ℝ) : V 3 := ![0, a, a^2]

structure Thread where
  lo : Option ℤ
  left : Dye
  right : Dye
  deriving Inhabited

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def blend (t : ℝ) (a b : E) := (1 - t) • a + t • b

@[simp] lemma blend_left (a b : E) : blend 0 a b = a := by simp [blend]
@[simp] lemma blend_right (a b : E) : blend 1 a b = b := by simp [blend]

lemma blend_sub (t u) (a b : E) :
    blend t a b - blend u a b = (t - u) • (b - a) := by unfold blend; module

end

lemma Poised.blendP {a b} (ha : Poised a) (hb : Poised b) {t} (ht : t ∈ Icc 0 1) :
    Poised (blend t a b) := by
  have low := sub_nonneg.mpr ht.2
  have c (i) (x : |a i| ≤ 0.4) (y : |b i| ≤ 0.4) : |blend t a b i| ≤ 0.4 := by
    apply (abs_add_le ((1 - t) * a i) (t * b i)).trans
    rw [abs_mul, abs_mul, abs_of_nonneg low, abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left x low) (mul_le_mul_of_nonneg_left y ht.1)).trans
      (le_of_eq (by ring))
  refine ⟨?_, c _ ha.second hb.second, c _ ha.third hb.third⟩
  change (1 - t) * a 0 + t * b 0 = 1
  rw [ha.first, hb.first, mul_one, mul_one, sub_add_cancel]

variable [Stock]

section
variable [UIdx]

def Dye.mark (d : Dye) (i) := tx (s.tap i + d.early) d.z

/-- Block remainder. -/
def toothNo (i : ℤ) := i % block

/-- Block start. -/
def beginAt (i : ℤ) := i - toothNo i

namespace Thread

variable (p : Thread)

def fraction : ℤ → ℝ :=
  match p.lo with
  | none => fun _ => 0
  | some j => fun i => projIcc 0 1 zero_le_one ((i - j : ℝ) / s.n)

def early (i) := blend (p.fraction i) p.left.early p.right.early

def knot (i) := tx (s.tap i + p.early i) (blend (p.fraction i) p.left.z p.right.z)
def heading (i) := blend (p.fraction i) p.left.x p.right.x

def blockAt (j : ℤ) : Loop := ⟨p.knot j, p.knot (j + block), p.heading j, p.heading (j + block),
  p.left.tint + p.right.tint⟩

def line (i) := p.blockAt (beginAt i)

def node (i) := (p.line i).node (toothNo i)
def head (i) := (p.line i).head (toothNo i)
def amp (i) := (p.line i).amp

def echo (j : ℤ) : Thread := ⟨p.lo.map (·+j), p.left, p.right⟩

lemma fraction_mem (i) : p.fraction i ∈ Icc 0 1 := by
  unfold fraction
  cases p.lo
  · exact left_mem_Icc.mpr zero_le_one
  · exact (projIcc ..).property

lemma fraction_lip (i j) : |p.fraction i - p.fraction j| ≤ |(i - j : ℝ) / s.n| := by
  unfold fraction
  cases p.lo with
  | none => simp
  | some k =>
    have h := (LipschitzWith.projIcc zero_le_one).dist_le_mul ((i - k : ℝ) / s.n) ((j - k : ℝ) / s.n)
    rw [Real.dist_eq, ←sub_div, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] at h
    exact h

lemma fraction_echo (i j) : (p.echo j).fraction (i + j) = p.fraction i := by
  simp only [fraction, echo]
  cases p.lo <;> simp

lemma fraction_left {j} (h : p.lo = some j) : p.fraction j = 0 := by
  simp [fraction, h]

lemma fraction_right (hs : SetUp) {j} (h : p.lo = some j) :
    p.fraction (j + s.n) = 1 := by
  simp [fraction, h, hs.n_pos.ne']

lemma seam {i} (hi : block ∣ i) : p.node i = p.knot i ∧ p.head i = p.heading i := by
  have e := Int.emod_eq_zero_of_dvd hi
  simp only [node, head, line, beginAt, toothNo, e, sub_zero, Loop.node_zero, Loop.head_zero]
  exact ⟨rfl, rfl⟩

lemma meet_left {i} (hi : block ∣ i) (h : p.fraction i = 0) :
    p.node i = p.left.mark i ∧ p.head i = p.left.x := by
  simpa only [Dye.mark, knot, heading, early, h, blend_left] using p.seam hi

lemma meet_right {i} (hi : block ∣ i) (h : p.fraction i = 1) :
    p.node i = p.right.mark i ∧ p.head i = p.right.x := by
  simpa only [Dye.mark, knot, heading, early, h, blend_right] using p.seam hi

end Thread

lemma tap_stride (i) : s.tap i = i * stride := mul_div_assoc ..

lemma tap_diff (i j : ℤ) : s.tap i - s.tap j = (i - j : ℝ) * stride := by
  rw [tap_stride, tap_stride, sub_mul]

lemma tap_add (i j : ℤ) : s.tap (i + j) = s.tap i + s.tap j := by
  simp only [tap_stride, Int.cast_add, add_mul]

lemma SetUp.tap_bar (h : SetUp) (j : ℤ) : s.tap (j * s.n) = j * s.H := by
  rw [Tune.tap, div_eq_iff h.n_pos.ne', Int.cast_mul, mul_right_comm]

lemma SetUp.tap_shift (h : SetUp) (d : ℤ) : s.tap (d * s.N) = d * s.P := by
  rw [Score.N, ← mul_assoc, h.tap_bar, Int.cast_mul, Tune.H, mul_assoc, mul_div_cancel₀ _ h.K_pos.ne']

lemma SetUp.period_blocks (h : SetUp) : block ∣ s.N := dvd_mul_of_dvd_right h.div _

lemma begin_dvd (i) : block ∣ beginAt i := by
  unfold beginAt toothNo
  rw [Int.emod_def]
  simp

lemma tooth_shift (i) {j} (h : block ∣ j) :
    toothNo (i + j) = toothNo i := by
  rw [toothNo, Int.add_emod, Int.emod_eq_zero_of_dvd h, add_zero, Int.emod_emod, toothNo]

lemma SetUp.tooth_mem (h : SetUp) (i) : toothNo i ∈ Ico 0 block :=
  ⟨Int.emod_nonneg _ h.blocked.ne', Int.emod_lt_of_pos _ h.blocked⟩

lemma SetUp.parity_tooth (h : SetUp) (i) : parity (toothNo i) = parity i := by
  obtain ⟨k, hk⟩ := begin_dvd i
  exact ((parity_translate (i := toothNo i) (h.even_block.mul_right k)).symm.trans
    (congrArg _ (by rw [←hk, beginAt, add_sub_cancel])))

namespace Thread

variable (p : Thread)

lemma meet (hs : SetUp) (i)
    (he : (p.line i).node block = (p.line i).finish) :
    (p.line i).node (toothNo i + 1) = p.node (i + 1) ∧
    (p.line i).head (toothNo i + 1) = p.head (i + 1) := by
  have eq : i + 1 = (toothNo i + 1) + beginAt i := by unfold beginAt; omega
  obtain ⟨lo, hi⟩ := hs.tooth_mem i
  rcases (Int.add_one_le_iff.mpr hi).eq_or_lt with e | e
  · rw [e, he, Loop.head_block _ hs]
    have j : i + 1 = beginAt i + block := by omega
    rw [j]
    obtain ⟨a, b⟩ := p.seam (dvd_add (begin_dvd i) dvd_rfl)
    exact ⟨a.symm, b.symm⟩
  · have a : toothNo (i + 1) = toothNo i + 1 := by
      rw [eq, tooth_shift _ (begin_dvd i)]
      exact Int.emod_eq_of_lt (by omega) e
    have b : beginAt (i + 1) = beginAt i := by rw [beginAt, a, add_sub_add_right_eq_sub, beginAt]
    rw [node, head, a, line, line, b]
    exact ⟨rfl, rfl⟩

lemma knot_echo (i j) : (p.echo j).knot (i + j) = post (s.tap j) (p.knot i) := by
  simp only [knot, early, fraction_echo, tap_add, post_tx]
  rw [add_right_comm]
  rfl

lemma heading_echo (i j) : (p.echo j).heading (i + j) = p.heading i := by
  rw [heading, fraction_echo]; rfl

lemma repeats (hs : SetUp) {j : ℤ} (hj : block ∣ j)
    (he : Bichar.shift (s.tap j) (M 0) = M 0) (i) :
    (p.echo j).node (i + j) = post (s.tap j) (p.node i) ∧
    (p.echo j).head (i + j) = p.head i ∧
    (p.echo j).amp (i + j) = p.amp i := by
  have g : (p.echo j).line (i + j) = (p.line i).echo (s.tap j) := by
    rw [line, beginAt, tooth_shift _ hj, add_sub_right_comm, blockAt, add_right_comm _ j block,
      knot_echo, knot_echo, heading_echo, heading_echo]
    rfl
  rw [node, head, amp, g, tooth_shift _ hj]
  exact ⟨Loop.node_echo _ _ he hs (hs.tooth_mem i).1, Loop.head_echo _ _ he hs _,
    Loop.amp_echo _ _ he hs⟩

end Thread
end

/-- In cavity units. -/
def dyed [UIdx] (z : V 3) : V 3 := s.ρ⁻¹ • z

structure Lasting (d : Hy Dye) (a : ℝ) : Prop where
  tint : d.tint ↝ₛ a
  low : a ∈ Icc 0 0.05
  z : dyed d.z ↝ₛ prism a
  early : d.early ≲ s.e
  x : ∃ x, d.x ↝ₛ x ∧ Poised x

structure Woven (p : Hy Thread) (a b : ℝ) : Prop where
  left : Lasting p.left a
  right : Lasting p.right b

omit [Stock] in
lemma blend_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy ℝ} {x y : Hy E} {u a b}
    (ht : t ↝ₛ u) (hx : x ↝ₛ a) (hy : y ↝ₛ b) :
    blend t x y ↝ₛ blend u a b :=
  (((Near.const 1).sub ht).smul hx).add (ht.smul hy)

omit [Stock] in
lemma blend_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t u d e : Hy ℝ} {x y : Hy E}
    (ht : t - u ≲ d) (hx : ‖x‖ ≲ e) (hy : ‖y‖ ≲ e) :
    blend t x y ≋[d * e] blend u x y := by
  simp only [Close, blend_sub]
  vgrow [ht, hx, hy]

lemma fraction_limit (p : Hy Thread) (i : Hy ℤ) :
    ∃ u ∈ Icc 0 1, p.fraction i ↝ₛ u :=
  isCompact_Icc.exists_near (.of_forall (p.fraction_mem i))

lemma fraction_lip (p : Hy Thread) (i j : Hy ℤ) :
    p.fraction i - p.fraction j ≲ (i - j : ℝ) / s.n := by
  have h : Ev (|p.fraction i - p.fraction j| ≤ |(i - j : ℝ) / s.n|) :=
    .of_forall (p.fraction_lip i j)
  ugrow [h]

lemma tap_gap (i j : Hy ℤ) :
    Ev (s.tap i - s.tap j = (i - j : ℝ) * stride) :=
  .of_forall (tap_diff i j)

lemma dyed_blend [UIdx] (t a b) :
    dyed (blend t a b) = blend t (dyed a) (dyed b) := by
  unfold dyed blend
  rw [smul_add, smul_comm s.ρ⁻¹, smul_comm s.ρ⁻¹]

namespace Woven

variable {p : Hy Thread} {a b : ℝ} (h : Woven p a b)
include h

lemma slope : |a + b| ≤ 0.1 := by
  rw [abs_of_nonneg (add_nonneg h.left.low.1 h.right.low.1)]
  exact (add_le_add h.left.low.2 h.right.low.2).trans (by norm_num)

lemma pigment (i : Hy ℤ) {t} (ht : p.fraction i ↝ₛ t) :
    dyed (sp (p.knot i)) ↝ₛ blend t (prism a) (prism b) := by
  simp only [Thread.knot, sp_tx, dyed_blend]
  exact blend_near ht h.left.z h.right.z

lemma x (i : Hy ℤ) : ∃ v, p.heading i ↝ₛ v ∧ Poised v := by
  obtain ⟨u, g, t⟩ := fraction_limit p i
  obtain ⟨x, hx, xp⟩ := h.left.x
  obtain ⟨y, hy, yp⟩ := h.right.x
  exact ⟨_, blend_near t hx hy, xp.blendP yp g⟩

lemma early (i : Hy ℤ) : p.early i ≲ s.e := by
  obtain ⟨u, -, g⟩ := fraction_limit p i
  simp only [Thread.early, blend, smul_eq_mul]
  ugrow [g.shR, h.left.early, h.right.early]

end Woven

variable [SiteCore] [Deal]

lemma dyed_size {z : Hy (V 3)} (hz : ‖dyed z‖ ≲ 1) : ‖z‖ ≲ s.ρ := by
  simp only [dyed, norm_smul, Real.norm_eq_abs] at hz
  drum [hz]

lemma dyed_echo {z z' : Hy (V 3)} {v} (hz : dyed z ↝ₛ v) (h : z ≋[s.d] z') :
    dyed z' ↝ₛ v :=
  (h.scale (Bound.refl s.ρ⁻¹)).near hz (by drum [])

lemma tooth_member (i : Hy ℤ) : Ev (toothNo i ∈ Ico 0 block) :=
  ready.mono (·.tooth_mem i)

lemma floor_gap (i : Hy ℤ) : (i : ℝ) - beginAt i ≲ ↑block := by
  have lo := (tooth_member i).left.mono (Int.cast_nonneg (R := ℝ) ·)
  have hi : Ev ((toothNo i : ℝ) < block) := (tooth_member i).right.mono Int.cast_lt.mpr
  simp only [beginAt, Int.cast_sub, sub_sub_cancel]
  ugrow [lo, hi]

namespace Woven

variable {p : Hy Thread} {a b : ℝ} (h : Woven p a b)
include h

lemma color (i : Hy ℤ) : ‖sp (p.knot i)‖ ≲ s.ρ := by
  obtain ⟨u, -, g⟩ := fraction_limit p i
  exact dyed_size (h.pigment i g).shB

lemma spatial (i j : Hy ℤ) :
    sp (p.knot i) ≋[(i - j : ℝ) / s.n * s.ρ] sp (p.knot j) := by
  simp only [Thread.knot, sp_tx]
  exact blend_close (fraction_lip p i j) (dyed_size h.left.z.shB) (dyed_size h.right.z.shB)

omit [SiteCore] [Deal] in
lemma sway (i j : Hy ℤ) :
    p.early i ≋[(i - j : ℝ) / s.n * s.e] p.early j :=
  blend_close (fraction_lip p i j) (by vgrow [h.left.early]) (by vgrow [h.right.early])

lemma floor_close (i : Hy ℤ) :
    p.knot i ≋[s.d] p.knot (beginAt i) := by
  have v : s.tap i ≋[s.d] s.tap (beginAt i) :=
    Close.real.mpr (by drum [tap_gap i (beginAt i), floor_gap i])
  have vt := v.add ((h.sway i (beginAt i)).mono (by drum [floor_gap i]))
  have spclose := h.spatial i (beginAt i)
  simp only [Thread.knot, sp_tx] at spclose
  exact vt.txV (spclose.mono (by drum [floor_gap i]))

lemma rehearsal (j : Hy ℤ) :
    ∃ r : Rehearsal (p.blockAt j), r.m = a + b := by
  obtain ⟨v, hv, po⟩ := h.x j
  have k : Central (p.knot j) := near0.mpr (by drum [h.color j])
  obtain ⟨t, ht⟩ := k.here
  have z : lag (p.knot j) (p.knot (j + block)) - block * stride ≲ block / s.n * s.e := by
    have w := (h.sway (j + block) j).val
    simpa only [lag, Thread.knot, tx_zero, add_mul, tap_stride, add_sub_add_comm,
      Int.cast_add, add_sub_cancel_left] using w
  have pos : Ev (0 < lag (p.knot j) (p.knot (j + block))) := by drum [z]
  have span : lag (p.knot j) (p.knot (j + block)) ≐ s.d := by drum [z]
  refine ⟨⟨t, v, a + b, ht, pos, span, ?_, hv, ?_, h.left.tint.add h.right.tint, h.slope, po⟩, rfl⟩
  · have spclose := h.spatial (j + block) j
    simp only [Int.cast_add, add_sub_cancel_left] at spclose
    exact spclose.est.trans_strict (by drum [])
  · obtain ⟨x, hx, -⟩ := h.left.x
    obtain ⟨y, hy, -⟩ := h.right.x
    have hc := blend_close (fraction_lip p (j + block) j) hx.shB hy.shB
    simp only [Int.cast_add, add_sub_cancel_left] at hc
    exact hc.symm.near hv (by drum [])

lemma line (i : Hy ℤ) : ∃ r : Rehearsal (p.line i), r.m = a + b := h.rehearsal _

lemma head (i : Hy ℤ) : ∃ v, p.head i ↝ₛ v ∧ Flat (a + b) v := by
  obtain ⟨r, e⟩ := h.line i
  rw [← e]; exact r.heading (tips (tooth_member i)).1

lemma knot (i : Hy ℤ) : p.knot i ≋[s.d] p.node i := by
  obtain ⟨r, -⟩ := h.line i
  exact (h.floor_close i).trans (r.mark_close (tips (tooth_member i)).1).symm

lemma stamp (i : Hy ℤ) : p.node i 0 - s.tap i ≲ s.e := by
  have u := ((h.knot i).symm.compV 0).val
  simp only [Thread.knot, tx_zero, ← sub_sub] at u
  drum [u, h.early i]

lemma tone (i : Hy ℤ) :
    ∃ t ∈ Icc 0 1, dyed (sp (p.node i)) ↝ₛ blend t (prism a) (prism b) := by
  obtain ⟨u, m, g⟩ := fraction_limit p i
  exact ⟨u, m, dyed_echo (h.pigment i g) (h.knot i).spV⟩

lemma meet (i : Hy ℤ) :
    Ev ((p.line i).node (toothNo i + 1) = p.node (i + 1) ∧
      (p.line i).head (toothNo i + 1) = p.head (i + 1)) := by
  obtain ⟨r, -⟩ := h.line i
  filter_upwards [ready, r.node_block] with _ hs g using p.meet hs i g

lemma tap (i : Hy ℤ) : Tap (p.node i) (p.node (i + 1)) (p.amp i) := by
  obtain ⟨r, -⟩ := h.line i
  exact (r.tap (tooth_member i)).congr ((h.meet i).mono fun g => ⟨rfl, g.1, rfl⟩)

lemma feather (i : Hy ℤ) :
    Feather (p.node i) (flipcar (p.node i) (p.node (i + 1)) (p.amp i)) (p.head i) (parity i / 2) ∧
    Feather (p.node (i + 1)) (flipcar (p.node i) (p.node (i + 1)) (p.amp i))
      (p.head (i + 1)) (parity i / 2) := by
  obtain ⟨r, -⟩ := h.line i
  obtain ⟨l, t⟩ := r.feather (tooth_member i)
  constructor
  · apply l.congr
    filter_upwards [ready, h.meet i] with _ hs g
    rw [g.1, hs.parity_tooth]; exact ⟨rfl, rfl, rfl, rfl⟩
  · apply t.congr
    filter_upwards [ready, h.meet i] with _ hs g
    rw [g.1, g.2, hs.parity_tooth]; exact ⟨rfl, rfl, rfl, rfl⟩

end Woven

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
