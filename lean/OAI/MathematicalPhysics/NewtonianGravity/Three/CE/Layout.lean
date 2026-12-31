module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
public import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsR.LongSum
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.ResetSpec
public import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tune
open Filter NC
open scoped Real

@[expose] public section

/-- Number of calls, given scale bit width `m` and number of stages `s`.
The first four are not toggled. -/
def count (m s : ℕ) := 4 + s * 2 ^ m

/-- Total to tune to (nearly) zero modulo 4π.
`bias` includes subtraction of the target angle. -/
def total (m s : ℕ) (bias : ℝ) (yaw : ℕ → Bool → ℝ) (f : ℕ → Bool) : ℝ :=
  bias + ∑ i ∈ Finset.range (count m s), yaw i (f i)

/-- Spacing and step hypotheses. `step s` is included: its size times 2^m
is the desired final accuracy. Conditions use absolute values so the steps
can be signed. -/
structure Ready (m s : ℕ) (yaw : ℕ → Bool → ℝ) (step : ℕ → ℝ) : Prop where
  many : 4 ≤ m
  start : 100 ≤ 2 ^ m * |step 0|
  ne (t) : t < s → step t ≠ 0
  shrinks (t) : t < s → 8 * |step (t + 1)| ≤ |step t|
  close (t) : t < s → 8 * |step t| ≤ 2 ^ m * |step (t + 1)|
  gap (t) : t < s → ∀ i, count m t ≤ i → i < count m (t + 1) →
    |yaw i true - yaw i false - step t| ≤ |step (t + 1)| / 8

theorem count_mono (m) : Monotone (count m) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem count_succ (m t) : count m (t + 1) = count m t + 2 ^ m := by
  rw [count, count, add_mul, one_mul, add_assoc]

theorem four_le_count (m s) : 4 ≤ count m s := Nat.le_add_right ..

end

/-! ### Binary masks -/

/-- In this stage, beyond its first call. -/
abbrev usable (m t i : ℕ) : Prop :=
  count m t < i ∧ i < count m (t + 1)

abbrev binNo (m t i : ℕ) := Nat.log2 (i - count m t)

abbrev selected (m t h i : ℕ) : Prop :=
  usable m t i ∧ h.testBit (binNo m t i)

def gain (m s t h : ℕ) (δ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (count m s), if selected m t h i then δ i else 0

def bin (m s t : ℕ) (δ : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (count m s), if usable m t i ∧ binNo m t i = b then δ i else 0

variable {m s t i h : ℕ}

theorem binNo_lt (hu : usable m t i) : binNo m t i < m := by
  have h := hu.2
  rw [count_succ] at h
  exact (Nat.log2_lt (Nat.sub_pos_of_lt hu.1).ne').mpr (by omega)

theorem gain_eq (δ : ℕ → ℝ) :
    gain m s t h δ = ∑ b ∈ Finset.range m, if h.testBit b then bin m s t δ b else 0 := by
  let D i b := if (usable m t i ∧ binNo m t i = b) ∧ h.testBit b then δ i else 0
  have rows (i) : ∑ b ∈ Finset.range m, D i b =
      if selected m t h i then δ i else 0 := by
    rw [Finset.sum_eq_single (binNo m t i)]
    · simp only [D, and_true]
    · intro b _ hb
      exact ite_eq_right (fun e => hb e.1.2.symm)
    · intro hb
      exact ite_eq_right (fun e => hb (Finset.mem_range.mpr (binNo_lt e.1.1)))
  unfold gain
  simp only [← rows]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : h.testBit b = true
  · simp only [D, hb, and_true, ↓reduceIte]
    rfl
  · simp only [D, hb, Bool.false_eq_true, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- Each binary block has the requisite number of calls. -/
theorem bin_size (ht : t < s) {b} (hb : b < m) :
    bin m s t (fun _ => 1) b = 2 ^ b := by
  have e : {i ∈ Finset.range (count m s) | usable m t i ∧ binNo m t i = b} =
      Finset.Ico (count m t + 2 ^ b) (count m t + 2 ^ (b + 1)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hu, he⟩
      have h := hu.1
      have := (Nat.log2_eq_iff (Nat.sub_pos_of_lt h).ne').mp he
      omega
    · rintro ⟨hl, hr⟩
      have h : count m t < i := (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_le hl
      have h' : i < count m (t + 1) := by
        rw [count_succ]
        exact hr.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hb) _)
      exact ⟨h'.trans_le (count_mono _ ht), ⟨h, h'⟩,
        (Nat.log2_eq_iff (Nat.sub_pos_of_lt h).ne').mpr (by omega)⟩
  unfold bin
  rw [Finset.sum_boole, e, Nat.card_Ico, pow_succ, mul_two, ← add_assoc, Nat.add_sub_cancel_left,
    Nat.cast_pow, Nat.cast_ofNat]

theorem gain_size (ht : t < s) (hh : h < 2 ^ m) : gain m s t h (fun _ => 1) = h := by
  rw [gain_eq]
  have e := congrArg (Nat.cast : ℕ → ℝ) ((sum_testBit h m).trans (Nat.mod_eq_of_lt hh))
  rw [Nat.cast_sum] at e
  refine (Finset.sum_congr rfl ?_).trans e
  intro b hb
  rw [bin_size ht (Finset.mem_range.mp hb)]
  simp only [apply_ite Nat.cast, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]

theorem gain_bound (ht : t < s) (hh : h < 2 ^ m) {d e : ℝ} (δ : ℕ → ℝ)
    (hδ : ∀ i, usable m t i → |δ i - d| ≤ e) :
    |gain m s t h δ - h * d| ≤ h * e := by
  rw [← gain_size ht hh, gain, gain, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  split
  · rename_i hu
    rw [one_mul, one_mul]
    exact hδ i hu.1
  · rw [zero_mul, sub_self, abs_zero, zero_mul]

/-! ### Steering the residual -/

/-- Residual slack **before** a stage. Aim not at zero residual but
at `-M*d/2`: we can only move one way with this step. Use also at
a sentinel after the last stage. -/
def Slack (r M d : ℝ) : Prop :=
  |r + M * d / 2| ≤ M * |d| / 4

theorem Slack.endgame {r M d : ℝ} (h : Slack r M d) (hM : 0 ≤ M) : |r| ≤ M * |d| := by
  unfold Slack at h
  est [h, hM]

theorem near {x d h : ℝ} (hd : d ≠ 0) (hh : |h - x * d⁻¹| ≤ 0.51) :
    |h * d - x| ≤ |d| := by
  have h1 : |h - x * d⁻¹| ≤ 1 := hh.trans (by norm_num)
  have := mul_le_mul_of_nonneg_right h1 (abs_nonneg d)
  rwa [← abs_mul, sub_mul, mul_assoc x, inv_mul_cancel₀ hd, mul_one, one_mul] at this

theorem initial {u M d x : ℝ} (h : 100 ≤ M * |d|)
    (hx : |x - (u + M * d / 2) * (4 * π)⁻¹| ≤ 0.51) :
    Slack (u - 4 * π * x) M d := by
  have h0 : 0 < 4 * π := by positivity
  unfold Slack
  est [h, h0, Real.pi_le_four, near h0.ne' hx]

/-- From slack at step `d`, aiming to make slack at step `e`
with `h` toggles at step `d`, the idealized and rounded `h` fits. -/
theorem room {r M d e h : ℝ} (sl : Slack r M d)
    (m : 16 ≤ M) (hd : d ≠ 0) (shrinks : 8 * |e| ≤ |d|)
    (hh : |h * d - -(r + M * e / 2)| ≤ |d|) :
    0 ≤ h ∧ h < M := by
  unfold Slack at sl
  have p : 0 < |d| := abs_pos.mpr hd
  have h2 : |h * d - M * d / 2| < M * |d| / 2 := by est [sl, m, shrinks, hh, p]
  have h3 : |h - M / 2| < M / 2 := by
    apply (mul_lt_mul_iff_left₀ p).mp
    rwa [← abs_mul, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  constructor <;> est [h3]

theorem Slack.next {r M d e h g : ℝ}
    (close : 8 * |d| ≤ M * |e|) (hh : |h * d - -(r + M * e / 2)| ≤ |d|)
    (hm : h < M) (hg : |g - h * d| ≤ h * (|e| / 8)) :
    Slack (r + g) M e := by
  unfold Slack
  est [close, hh, hm, hg]

/-- State invariant given lap choice and number of stages done.
`f` lists toggles, `r` the current residual. -/
structure State (m s t : ℕ) (bias : ℝ) (yaw : ℕ → Bool → ℝ)
    (step : ℕ → ℝ) (lap : ℤ) (f : ℕ → Bool) (r : ℝ) : Prop where
  eq : r = total m s bias yaw f - 4 * π * lap
  off (i : ℕ) : i < 4 ∨ count m t ≤ i → f i = false
  slack : Slack r (2 ^ m) (step t)

def more (m t h : ℕ) (f : ℕ → Bool) (i : ℕ) : Bool :=
  if selected m t h i then true else f i

theorem State.advance {bias r : ℝ} {yaw : ℕ → Bool → ℝ} {step : ℕ → ℝ}
    {lap z : ℤ} {f : ℕ → Bool}
    (st : State m s t bias yaw step lap f r) (ready : Ready m s yaw step)
    (ht : t < s)
    (hz : |(z : ℝ) - -(r + 2 ^ m * step (t + 1) / 2) * (step t)⁻¹| ≤ 0.51) :
    State m s (t + 1) bias yaw step lap (more m t z.toNat f)
      (r + gain m s t z.toNat (fun i => yaw i true - yaw i false)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [st.eq, total, total, gain, sub_add_eq_add_sub, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (fun x => bias + x - 4 * π * lap) (Finset.sum_congr rfl (fun i _ => ?_))
    unfold more
    split
    · rename_i hi
      rw [st.off _ (.inr hi.1.1.le), add_sub_cancel]
    · rw [add_zero]
  · intro i hi
    unfold more
    split
    · rename_i h
      exfalso
      exact hi.elim (fun he => ((four_le_count ..).trans h.1.1.le).not_gt he)
        (fun he => he.not_gt h.1.2)
    · exact st.off _ (hi.imp_right (fun he => (count_mono _ t.le_succ).trans he))
  · have hd := ready.ne t ht
    have hh := near hd hz
    have big : (16 : ℝ) ≤ 2 ^ m :=
      (show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_right₀ one_le_two ready.many)
    obtain ⟨z0, zm⟩ := room st.slack big hd (ready.shrinks t ht) hh
    have cast : (z.toNat : ℝ) = z := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast z0)]
    rw [← cast] at zm hh
    apply Slack.next (ready.close t ht) hh zm
    exact gain_bound ht (by exact_mod_cast zm) _ (fun _ hu => ready.gap t ht _ hu.1.le hu.2)

/-! ### Computation -/

variable {α : Type} {C : Ctx α} {v : ℝ} {width : α → ℕ}

public theorem runs_count (s : ℕ) (rw : Runs .nc C width) (pw : C.Poly width) :
    Runs .nc C (fun a => count (width a) s) := by unfold count; nc

theorem runs_more (t : ℕ) (rw : Runs .nc C width) (pw : C.Poly width)
    {f : α → ℕ → Bool} {n k : α → ℕ} {r : NC.Mode}
    (rk : Runs r C k) (rf : Each r C n f) :
    Each r C n (fun a => more (width a) t (k a) (f a)) := by
  intro β D p e i ri hi
  have r₁ := (runs_count t rw pw).lift e
  have r₂ := (runs_count (t + 1) rw pw).lift e
  have rk' := rk.lift e
  have rf' := rf e ri hi
  unfold more selected binNo usable
  nc

theorem runs_sum {n : α → ℕ} (rn : Runs .nc C n)
    (bn : RateBound C.l C.n v (fun a => (n a).size))
    {x : α → ℕ → ℝ} (hx : EachR .nc C n x) :
    RunsR (.rate (16 * v)) C (fun a => ∑ i ∈ Finset.range (n a), x a i) :=
  zero_add (16 * v) ▸ RunsR.rate_sum_range rn.up bn hx.up (le_refl 0)

theorem runs_gain {δ : α → ℕ → ℝ} {k : α → ℕ} (t : ℕ)
    (rw : Runs .nc C width) (pw : C.Poly width)
    (bw : RateBound C.l C.n v (fun a => (count (width a) s).size))
    (rd : EachR .nc C (fun a => count (width a) s) δ)
    (rk : Runs (.rate (16 * v)) C k) :
    RunsR (.rate (16 * v)) C (fun a => gain (width a) s t (k a) (δ a)) := by
  simp only [gain_eq]
  refine RunsR.real_sum_range rw.up pw ?_
  intro β D p e b rb _
  refine RunsR.ite ?_ ?_ .zero
  · have := rk.lift e
    nc
  unfold bin
  have be := e.rate bw
  refine runs_sum ((runs_count s rw pw).lift e) be ?_
  intro γ E q e' i ri hi
  refine RunsR.ite ?_ (rd (e.trans e') ri hi) .zero
  have r₁ := (runs_count t rw pw).lift (e.trans e')
  have r₂ := (runs_count (t + 1) rw pw).lift (e.trans e')
  have := rb.lift e'
  unfold binNo usable
  nc

theorem runs_two_pow {r : NC.Mode}
    (rw : Runs .nc C width) (pw : C.Poly width) :
    RunsR r C (fun a => (2 : ℝ) ^ (width a)) := by nc

theorem runs_lap_inv {r : NC.Mode} : RunsR r C (fun _ => (4 * π)⁻¹) :=
  RunsR.real_inv (by nc) (.const (by positivity))

/-- Numerical yaw calibration. Given candidate angles, desired steps and
their reciprocals (all NC), compute settings bits along the list of calls
and a number of laps. The approximation error is at most the number of
repetitions times the absolute value of the final step. The rate overhead
is proportional to the rate `v` for indexing calls. -/
public theorem tune (s : ℕ)
    {yaw : α → ℕ → Bool → ℝ} {step : α → ℕ → ℝ} {bias : α → ℝ}
    (rw : Runs .nc C width) (pw : C.Poly width)
    (bw : RateBound C.l C.n v (fun a => (count (width a) s).size))
    (rb : RunsR .nc C bias)
    (ry : ∀ b, EachR .nc C (fun a => count (width a) s) (fun a i => yaw a i b))
    (rs : ∀ t, RunsR .nc C (fun a => step a t))
    (ri : ∀ t, RunsR .nc C (fun a => (step a t)⁻¹))
    (ready : ∀ᶠ a in C.l, Ready (width a) s (yaw a) (step a)) :
    ∃ (lap : α → ℤ) (f : α → ℕ → Bool),
      Runs (.rate (16 * v)) C lap ∧
      Each (.rate (16 * v)) C (fun a => count (width a) s) f ∧
      ∀ᶠ a in C.l, (∀ i < 4, f a i = false) ∧
        |total (width a) s (bias a) (yaw a) (f a) - 4 * π * lap a| ≤
          2 ^ width a * |step a s| := by
  -- Lap choice.
  let u a := total (width a) s (bias a) (yaw a) (fun _ => false)
  have ru : RunsR (.rate (16 * v)) C u :=
    rb.up.add (runs_sum (runs_count s rw pw) bw (ry false))
  have rc (t : ℕ) : RunsR (.rate (16 * v)) C (fun a => 2 ^ width a * step a t / 2) := by
    have := runs_two_pow (r := .rate (16 * v)) rw pw
    nc
  obtain ⟨lap, rl, hl⟩ := ((ru.add (rc 0)).real_mul runs_lap_inv).intNear
  -- Angle changes available before any decisions.
  let δ a i := yaw a i true - yaw a i false
  have rd : EachR .nc C (fun a => count (width a) s) δ := by
    intro β D p e i ri hi
    exact (ry true e ri hi).sub (ry false e ri hi)
  have invariant (t : ℕ) (ht : t ≤ s) :
      ∃ (r : α → ℝ) (f : α → ℕ → Bool), RunsR (.rate (16 * v)) C r ∧
        Each (.rate (16 * v)) C (fun a => count (width a) s) f ∧
        ∀ᶠ a in C.l, State (width a) s t (bias a) (yaw a) (step a) (lap a) (f a) (r a) := by
    induction t with
    | zero =>
      refine ⟨fun a => u a - 4 * π * lap a, fun _ _ => false, ru.sub ?_, ?_, ?_⟩
      · nc
      · intro β D p e i ri hi
        exact Runs.const _
      exact (ready.and hl).mono fun a ha => ⟨rfl, fun _ _ => rfl, initial ha.1.start ha.2⟩
    | succ t ih =>
      obtain ⟨r, f, rr, rf, st⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨z, rz, hz⟩ := ((rr.add (rc (t + 1))).neg.real_mul (ri t).up).intNear
      have rk : Runs (.rate (16 * v)) C (fun a => (z a).toNat) := by nc
      refine ⟨_, fun a => more (width a) t (z a).toNat (f a),
        rr.add (runs_gain t rw pw bw (δ := δ) rd rk),
        runs_more t rw pw (n := fun a => count (width a) s) (f := f) rk rf, ?_⟩
      exact ((st.and ready).and hz).mono fun a ha => ha.1.1.advance ha.1.2 ht ha.2
  obtain ⟨r, f, _, rf, st⟩ := invariant s le_rfl
  refine ⟨lap, f, rl, rf, st.mono fun a ha => ⟨fun _ hi => ha.off _ (.inl hi), ?_⟩⟩
  rw [← ha.eq]
  exact ha.slack.endgame (pow_nonneg zero_le_two _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tune

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Layout
open Filter NC

/-! ### Pitch stages -/

variable (k : Knobs) (n : ℕ)

/-- Count 2^m calls at each pitch stage. -/
def m : ℕ := ⌈2 * k.ey * n⌉₊

/-- Exponent of pitch. -/
def v (t : ℕ) := k.ey + t * (k.ey / 10)

def bitsAt (t : ℕ) := ⌈v k t * n⌉₊

abbrev quantum (t : ℕ) := pitch (bitsAt k n t)

/-- Number of stages of refinement; also the index of a final dummy stage. -/
def stages := ⌈(1.015 * k.A) / (k.ey / 10)⌉₊

def count := Tune.count (m k n) (stages k)

/-- Pitch stage (default zero for non-sliders). -/
def stage (i : ℕ) := (i - 4) / 2 ^ (m k n)

theorem count_ge : 4 ≤ count k n := Tune.four_le_count ..

variable {k n}

theorem stage_le {i} (hi : i < count k n) : stage k n i ≤ stages k := by
  apply Nat.div_le_of_le_mul
  rw [mul_comm]
  rw [count, Tune.count] at hi
  omega

theorem stage_eq {i t} (hl : Tune.count (m k n) t ≤ i) (hr : i < Tune.count (m k n) t.succ) :
    stage k n i = t := by
  have h : 0 < 2 ^ (m k n) := Nat.two_pow_pos _
  unfold Tune.count at hl hr
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h).mpr (by omega)))
    ((Nat.le_div_iff_mul_le h).mpr (by omega))

variable (k n)

/-- Which call in a row (tracing order). Three probes, then a long call
(replaced by an extra slider in a compact reset), then sliders. The first
four calls are not toggled. -/
def who (u : Use) (i : ℕ) : Lab.Call :=
  if u = .tick ∧ i = 3 then Lab.long else ⟨min i 3, by omega⟩

theorem who_probe (u : Use) (i : Fin 3) : who u i = Lab.probe i := by
  rw [who, ite_eq_right (fun h => i.isLt.ne h.2)]
  exact Fin.ext (min_eq_left i.isLt.le)

theorem who_slider {u i} (h : 4 ≤ i) : who u i = Lab.slider := by
  have hi : 3 < i := h
  rw [who, ite_eq_right (fun h => hi.ne' h.2)]
  exact Fin.ext (min_eq_right hi.le)

theorem who_long (u i) : who u i = Lab.long ↔ u = .tick ∧ i = 3 := by
  rw [who]
  split
  · exact iff_of_true rfl ‹_›
  · have h : min i 3 ≠ 4 := by omega
    exact iff_of_false (fun e => h (congrArg Fin.val e)) ‹_›

/-! ### Addresses -/

/-- Number of tokens taken in a row. -/
def block := 4 * k.stripLen n

/-- Total number of tokens taken. -/
def amount := count k n * block k n

variable (u : Use)

/-- Reindex rows tracing ↔ physical. -/
def flip (i : ℕ) := bif u.fwd then i else count k n - 1 - i

/-- Initial PC of row (physical left edge). -/
def base (i : ℕ) := u.off k n + flip k n u i * block k n

/-- PC at row boundary. -/
def cut (i : ℕ) := u.off k n + (bif u.fwd then i else count k n - i) * block k n

variable {k n}

theorem flip_lt {i} (hi : i < count k n) : flip k n u i < count k n := by
  unfold flip
  cases u.fwd
  · rw [Bool.cond_false]; omega
  · exact hi

theorem flip_flip {i} (hi : i < count k n) : flip k n u (flip k n u i) = i := by
  unfold flip
  cases u.fwd
  · rw [Bool.cond_false, Bool.cond_false]; omega
  · rfl

theorem cut_eq {i} (hi : i < count k n) :
    cut k n u i = (bif u.fwd then base k n u i else base k n u i + block k n) ∧
    cut k n u (i + 1) = (bif u.fwd then base k n u i + block k n else base k n u i) := by
  unfold cut base flip
  cases u.fwd
  · simp only [Bool.cond_false]
    rw [show count k n - i = count k n - 1 - i + 1 by omega, Nat.succ_mul, ← add_assoc,
      show count k n - (i + 1) = count k n - 1 - i by omega]
    exact ⟨rfl, rfl⟩
  · simp [Nat.succ_mul, add_assoc]

theorem room (h : amount k n ≤ span k n / 16) :
    amount k n ≤ u.total k n ∧
    u.total k n ≤ span k n ∧
    u.off k n + amount k n ≤ span k n := by
  match u with
  | .tick | .terminal true | .terminal false =>
    simp only [Use.off, Use.total]
    omega

theorem base_room (h : amount k n ≤ span k n / 16) {i} (hi : i < count k n) :
    base k n u i + block k n ≤ span k n := by
  rw [base, add_assoc, ← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (flip_lt u hi)) _).trans (room u h).2.2

variable (k n) {D : Dim}

/-- PC for the final linear strip (the initial strip starts at `base`). -/
def tailPC (i : ℕ) := base k n u i + k.stripLen n + 2 * k.stripLen n

def requests : Requests D where
  lane := u.lane
  off x := base k x.1.n u x.2 + k.stripLen x.1.n
  who x := who u x.2
  step x := bitsAt k x.1.n (stage k x.1.n x.2)

/-! ### Pitch estimates for tuning -/

theorem v_base (t : ℕ) : k.ey ≤ v k t :=
  le_add_of_nonneg_right (by positivity)

theorem v_nonneg (t) : 0 ≤ v k t := le_trans (by positivity) (v_base k t)

theorem v_zero : v k 0 = k.ey := by rw [v, Nat.cast_zero, zero_mul, add_zero]

theorem v_succ (t) : v k (t + 1) = v k t + k.ey / 10 := by
  rw [v, Nat.cast_add, Nat.cast_one, add_mul, one_mul, v, add_assoc]

theorem v_stages : 1.015 * k.A ≤ v k (stages k) := by
  refine le_trans ?_ (le_add_of_nonneg_left (k.lo_pos _).le)
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

theorem v_top [k.Strong] {t} (ht : t ≤ stages k) : v k t ≤ 1.018 * k.A := by
  have h : (t : ℝ) - 1 ≤ (1.015 * k.A) / (k.ey / 10) := by
    rw [sub_le_iff_le_add]
    exact (Nat.cast_le.mpr ht).trans (Nat.ceil_lt_add_one (by positivity)).le
  unfold v
  cost [(le_div_iff₀ (by positivity)).mp h]

theorem abs_quantum (t) : |quantum k n t| = quantum k n t := by
  unfold quantum pitch; exact abs_of_pos (by positivity)

theorem q_hi (t) : quantum k n t ≤ scaleL n ^ (-v k t) :=
  grain_le _ _

theorem q_hi' (t) : |quantum k n t| ≤ scaleL n ^ (-v k t) :=
  (abs_quantum k n t).le.trans (q_hi k n t)

theorem q_lo (t) : scaleL n ^ (-v k t) / 2 ≤ quantum k n t :=
  le_grain (v_nonneg k t) n

theorem m_lo : scaleL n ^ (2 * k.ey) ≤ (2 : ℝ) ^ m k n := le_pow_ceil _ n

section
variable [k.Strong] (hb : PowBase (scaleL n) (k.lo 60000))
include hb

theorem many : 4 ≤ m k n := by
  by_contra! h
  have lt : (2 : ℝ) ^ m k n < 2 ^ 4 := pow_lt_pow_right₀ one_lt_two h
  refine lt.not_ge (le_trans ?_ (m_lo k n))
  power_bound hb
  cost

theorem quantum_range {t} (ht : t ≤ stages k) :
    quantum k n t ∈ Set.Icc (scaleL n ^ (-1.02 * k.A)) (scaleL n ^ (-k.ey)) := by
  refine ⟨?_, (q_hi ..).trans
    (Real.rpow_le_rpow_of_exponent_le hb.one_lt.le (neg_le_neg (v_base k t)))⟩
  power_bound hb [] [q_lo k n t]
  · positivity
  · cost [v_top k ht]

theorem ready {yaw : ℕ → Bool → ℝ} {slope : ℝ}
    (lo : scaleL n ^ (-k.ey / 100) ≤ |slope|)
    (hi : |slope| ≤ scaleL n ^ (k.ey / 100))
    (gap : ∀ i, 4 ≤ i → i < count k n →
      |yaw i true - yaw i false - slope * quantum k n (stage k n i)| ≤
        scaleL n ^ (-k.ey / 2) * quantum k n (stage k n i)) :
    Tune.Ready (m k n) (stages k) yaw (fun t => slope * quantum k n t) := by
  refine ⟨many k n hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_quantum]
    power_bound hb [] [lo, q_lo k n 0, m_lo k n]
    · positivity
    · cost [v_zero k]
  · intro t _
    unfold quantum pitch
    exact mul_ne_zero (abs_pos.mp ((hb.rpow_pos _).trans_le lo)) (by positivity)
  · intro t _
    rw [abs_mul, abs_mul, abs_quantum, abs_quantum]
    power_bound hb [hi, q_hi' k n (t + 1)] [lo, q_lo k n t]
    · positivity
    · cost [v_succ k t]
  · intro t _
    rw [abs_mul, abs_mul, abs_quantum, abs_quantum]
    power_bound hb [hi, q_hi' k n t] [m_lo k n, lo, q_lo k n (t + 1)]
    · positivity
    · cost [v_succ k t]
  · intro t ht i hl hr
    have g := gap i ((Tune.four_le_count ..).trans hl) (hr.trans_le (Tune.count_mono _ ht))
    rw [stage_eq hl hr] at g
    refine g.trans ?_
    rw [abs_mul, abs_quantum]
    power_bound hb [q_hi' k n t] [lo, q_lo k n (t + 1)]
    · positivity
    · positivity
    · cost [v_succ k t]

theorem accurate {slope : ℝ} (hi : |slope| ≤ scaleL n ^ (k.ey / 100)) :
    2 ^ m k n * |slope * quantum k n (stages k)| ≤ scaleL n ^ (-1.004 * k.A) := by
  have h : (2 : ℝ) ^ m k n ≤ scaleL n ^ (2 * k.ey) * 2 := pow_ceil_le (by positivity) n
  power_bound hb [h, hi, q_hi' k n (stages k)]
  · positivity
  · cost [v_stages k]

end

/-! ### Sizes -/

variable {α : Type} {l : Filter α} {N : α → ℕ}

theorem count_rate :
    RateBound l N (2 * k.ey) (fun a => (count k (N a)).size) := by
  have h : 0 ≤ 2 * k.ey := by positivity
  have c : RateBound l N 0 (fun _ => (stages k).size) := RateBound.const _
  refine RateBound.size_add (f := fun _ => 4) ((RateBound.const _).of_le h) ?_
  simpa only [zero_add, m] using c.size_mul (RateBound.ceil_mul h).size_two_pow

def loop : Loop := ⟨count k, (count_rate k).poly⟩

theorem eventually_scale (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, x ≤ scaleL n ^ a :=
  ((tendsto_rpow_atTop ha).comp scaleL.tendsto).eventually (eventually_ge_atTop x)

theorem eventually_base :
    ∀ᶠ n in atTop, PowBase (scaleL n) (k.lo 60000) := by
  filter_upwards [scaleL.tendsto.eventually (eventually_gt_atTop 1),
    eventually_scale 2 (k.lo_pos 60000)] with n h h'
  exact ⟨h, h'⟩

theorem eventually_count :
    ∀ᶠ n in atTop, (count k n : ℝ) ≤ scaleL n ^ (3 * k.ey) :=
  ((count_rate k).eventually_lt_exp tendsto_id
    (show 2 * k.ey < 3 * k.ey by unfold Knobs.ey; est [k.lo_pos 35000])).mono (fun _ h => h.le)

theorem span_hi : (span k n : ℝ) ≤ scaleL n ^ k.ν * 2 := by
  rw [span, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ceil_le (by positivity) n

theorem eventually_room [k.Strong] :
    ∀ᶠ n in atTop, amount k n ≤ span k n / 16 := by
  filter_upwards [eventually_base k, eventually_count k] with n hb hc
  unfold amount block Knobs.stripLen span Knobs.width
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  power_bound hb [hc, pow_ceil_le (k.lo_pos 32400).le n] [le_pow_ceil k.ν n]
  · positivity
  · positivity
  · cost

/-! ### Computing the layout -/

variable {C : Ctx α} {r : NC.Mode} {i : α → ℕ}

@[nc] theorem runs_m (h : Runs r C N) :
    Runs r C (fun a => m k (N a)) := by unfold m; nc

@[nc] theorem poly_m (h : C.Poly N) :
    C.Poly (fun a => m k (N a)) := by unfold m; nc

@[nc] theorem runs_count (h : Runs r C N) (b : C.Poly N) :
    Runs r C (fun a => count k (N a)) := by unfold count Tune.count; nc

@[nc] theorem runs_bitsAt (h : Runs r C N) (e : Runs r C i) :
    Runs r C (fun a => bitsAt k (N a) (i a)) := by unfold bitsAt v; nc

@[nc] theorem poly_bitsAt (t : ℕ) (h : C.Poly N) :
    C.Poly (fun a => bitsAt k (N a) t) := by unfold bitsAt; nc

@[nc] theorem runs_stage (h : Runs r C N) (e : Runs r C i) :
    Runs r C (fun a => stage k (N a) (i a)) := by unfold stage; nc

@[nc] theorem runs_who (e : Runs r C i) :
    Runs r C (fun a => who u (i a)) := by unfold who; nc

@[nc] theorem runs_span (h : Runs r C N) (b : C.Poly N) :
    Runs r C (fun a => span k (N a)) := by unfold span; nc

@[nc] theorem runs_block (h : Runs r C N) (b : C.Poly N) :
    Runs r C (fun a => block k (N a)) := by unfold block; nc

@[nc] theorem runs_off (h : Runs r C N) (b : C.Poly N) :
    Runs r C (fun a => u.off k (N a)) := by
  match u with
  | .tick | .terminal true | .terminal false => simp only [Use.off]; nc

@[nc] theorem runs_total (h : Runs r C N) (b : C.Poly N) :
    Runs r C (fun a => u.total k (N a)) := by
  cases u <;> simp only [Use.total] <;> nc

@[nc] theorem runs_flip (h : Runs r C N) (b : C.Poly N) (e : Runs r C i) :
    Runs r C (fun a => flip k (N a) u (i a)) := by unfold flip; nc

@[nc] theorem runs_base (h : Runs r C N) (b : C.Poly N) (e : Runs r C i) :
    Runs r C (fun a => base k (N a) u (i a)) := by unfold base; nc

@[nc] theorem runs_tailPC (h : Runs r C N) (b : C.Poly N) (e : Runs r C i) :
    Runs r C (fun a => tailPC k (N a) u (i a)) := by unfold tailPC; nc

theorem easy [k.Strong] : Requests.Easy (D := D) (requests k u) k (loop k) := by
  let C := (loop k).pub D
  have i : Runs .nc C Prod.snd := ((loop k).runs_pub D).snd
  have h : Runs .nc C C.n := by nc
  have b : C.Poly C.n := by nc
  constructor
  · exact (runs_base k u h b i).add (k.runs_stripLen h b)
  · exact runs_who u i
  · exact runs_bitsAt k h (runs_stage k h i)
  · refine ((((loop k).tends_pub D).eventually (eventually_room k)).and
      ((loop k).lt_pub D)).mono ?_
    rintro ⟨j, i⟩ ⟨ha, hi⟩
    refine le_trans ?_ (base_room (n := j.n) u ha hi)
    simp only [requests, block]
    omega
  · refine ((((loop k).tends_pub D).eventually (eventually_base k)).and
      ((loop k).lt_pub D)).mono ?_
    rintro ⟨j, i⟩ ⟨hb, hi⟩
    exact quantum_range k j.n hb (stage_le hi)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Layout
