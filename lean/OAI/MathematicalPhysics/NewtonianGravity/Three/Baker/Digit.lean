module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Trace
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto.Automation

/-!
# Baker map: reading a digit with both pairs occupied

Component corresponding to "One gate on the grid" (§CJ).

To control a gate by a chosen digit on another pair we run the
Baker map on that pair until the digit is leading, apply the gate by
a threshold test, and undo. We implement the Baker shift into
the companion axis by affine symplectic maps on branches, lifted
consistently including central terms. Threshold tests let us
synthesize the Baker map with temporary use of a workspace pair.

We follow the manuscript. Some details: we use a centered box
and signed digits; we use two opposite shifts when storing
a temporary tag; and, in uncomputing it, recover the bit on
the companion axis before the squeeze.

First we prepare some tools:

* an adapter around the threshold test family from `Trace` (we
  specify the *updated* axis and absorb the orientation sign);
* choosing uniform scales for tests;
* representing a coordinate interval by signed digits. The Baker
  map will zip such a tape, a bit at a time, between the two axes
  of a pair.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

open NC

variable {d : ℕ}

/-! ## Orientation and elementary gates -/

def val (t : RawQ) : ℝ := t.toRat

@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_one : val 1 = 1 := by simp [val]
@[simp] theorem val_nat (i : ℕ) : val (i : RawQ) = i := by simp [val]
@[simp] theorem val_ofNat (i : ℕ) [i.AtLeastTwo] :
    val ofNat(i) = ofNat(i) := val_nat _
@[simp] theorem val_neg (t) : val (-t) = -val t := by simp [val]
@[simp] theorem val_sub (s t) : val (s - t) = val s - val t := by simp [val]
@[simp] theorem val_mul (s t) : val (s * t) = val s * val t := by simp [val]
@[simp] theorem val_div (s t) : val (s / t) = val s / val t := by simp [val]
@[simp] theorem val_pow (s) (i : ℕ) : val (s ^ i) = val s ^ i := by simp [val]

/-- Sign when updating axis `a` from its mate. -/
def orientation (a : Axis d) : ℂ := (mate a).sign

theorem or_self (a : Axis d) : orientation a * orientation a = 1 :=
  sign_mul_self _

def oQ (a : Axis d) : RawQ :=
  match mate a with
  | .inl _ => -1
  | .inr _ => 1

theorem oQ_val (a : Axis d) : (val (oQ a) : ℂ) = orientation a := by
  unfold oQ orientation
  cases mate a <;> simp [Axis.sign]

theorem oQ_abs (a : Axis d) : |val (oQ a)| = 1 := by
  unfold oQ
  cases mate a <;> simp

@[nc]
theorem oQ_nc {α : Type*} {C : Ctx α} {a : α → Axis d} (ha : Runs .nc C a) :
    Runs .nc C (fun x => oQ (a x)) :=
  ha.finite _

/-- Displacement along an axis. -/
def along (a : Axis d) (t : ℝ) : Phase d := Pi.single a (t : ℂ)

section Gates
variable (a : Axis d) (f : Flavor) (s t : ℝ)

theorem along_eq : along a t = (orientation a * ↑t) • (mate a).vec := by
  funext b
  simp only [along, Pi.single_apply, Pi.smul_apply, Axis.vec, mate,
    Sum.swap_swap, smul_eq_mul]
  split
  · change _ = (orientation a * ↑t) * orientation a
    rw [mul_comm, ← mul_assoc, or_self, one_mul]
  · rw [mul_zero]

/-- Gate driven from `mate a`. All three flavors use the same orientation
adjustment (this will also give the right sign in a phase correction). -/
def act (a : Axis d) (f : Flavor) (t : ℝ) : Lift d ℂ :=
  (f.shape (mate a)).lift (orientation a * t)

theorem act_lin : act a .lin t = Lift.translate (along a t) := by
  rw [act, Flavor.shape, Shape.lift_lin, along_eq]

theorem act_ct : act a .ct t = Lift.central (orientation a * t) := by
  rw [act, Flavor.shape, Shape.lift_ct]

@[simp] theorem act_zero : act a f 0 = 1 := by simp [act]

theorem act_add : act a f (s + t) = act a f s * act a f t := by
  rw [act, Complex.ofReal_add, mul_add, Shape.lift_add]
  rfl

variable (z : Phase d)

theorem ct_f : (act a .ct t).f = 1 := by rw [act_ct, Lift.f_central]

theorem lin_at : (act a .lin t).f z a = z a + t := by
  rw [act_lin, Lift.f_translate, Pi.add_apply, along, Pi.single_eq_same]

theorem quad_at : (act a .quad t).f z a = z a + ↑t * z (mate a) := by
  simp only [act, Flavor.shape, Shape.f_lift, Shape.step, Shape.X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he : (mate a).vec a = orientation a :=
    by simpa only [orientation, mate_mate] using vec_mate (mate a)
  rw [he]
  linear_combination (t : ℂ) * z (mate a) * or_self a

variable {a} {b : Axis d}

theorem act_off (e : a ≠ b) : (act a f t).f z b = z b := by
  have he : (mate a).vec b = (0 : ℂ) := by
    rw [Axis.vec, Pi.single_eq_of_ne]
    simpa [mate] using e.symm
  cases f <;>
    simp [act, Flavor.shape, Shape.step, Shape.X, he]

theorem act_mate (a : Axis d) : (act a f t).f z (mate a) = z (mate a) :=
  act_off _ _ _ a.swap_ne_self.symm

theorem act_off_pair (e : a.pair ≠ b.pair) : (act a f t).f z b = z b :=
  act_off _ _ _ (ne_of_apply_ne Axis.pair e)

private theorem twist (e : a.pair ≠ b.pair) (g : Flavor) :
    let A := act a f s
    let B := act b g t
    A.f (B.f z) = B.f z + (A.f z - z) ∧ A.k (B.f z) = A.k z := by
  intro A B
  have h : ∀ c ∈ (f.shape (mate a)).drivers, B.f z c = z c := by
    intro c hc
    have : c = mate a := by cases f <;> simp [Flavor.shape, Shape.drivers] at hc <;> exact hc
    subst c
    exact act_off_pair _ _ _ (other e.symm)
  unfold A act
  simp only [Shape.f_lift, Shape.step, Shape.k_lift, Shape.X_congr _ h, Shape.contact_congr _ h]
  simp

variable {f s t}

theorem act_comm (e : a.pair ≠ b.pair) {g} : Commute (act a f s) (act b g t) := by
  refine Lift.ext (fun z => ?_) (fun z => ?_)
  · simp only [Lift.f_mul, Equiv.Perm.mul_apply]
    rw [(twist f s t z e g).1, (twist g t s z e.symm f).1, ← add_sub_assoc, ← add_sub_assoc, add_comm]
  · rw [Lift.k_mul, Lift.k_mul, (twist f s t z e g).2, (twist g t s z e.symm f).2, add_comm]

end Gates

namespace Window

variable {a b : Axis d} {z z' : Phase d} {Q η Q' η' : ℝ}

theorem mono (w : Window a z Q η) (h : Q ≤ Q') (h' : η ≤ η') :
    Window a z Q' η' :=
  ⟨w.first.trans h, w.second.trans h, w.im_first.trans h', w.im_second.trans h'⟩

theorem swap (w : Window a z Q η) : Window (mate a) z Q η := by
  refine ⟨w.second, ?_, w.im_second, ?_⟩
  · simpa only [mate, Sum.swap_swap] using w.first
  · simpa only [mate, Sum.swap_swap] using w.im_first

theorem via (w : Window a z Q η) (hx : z' a = z a)
    (hy : z' (mate a) = z (mate a)) : Window a z' Q η := by
  unfold mate at hy
  constructor
  · exact hx ▸ w.first
  · exact hy ▸ w.second
  · exact hx ▸ w.im_first
  · exact hy ▸ w.im_second

theorem off (w : Window a z Q η) (e : b.pair ≠ a.pair) {f t} :
    Window a ((act b f t).f z) Q η :=
  w.via (act_off_pair _ _ _ e) (act_off_pair _ _ _ (other e))

theorem budget (w : Window a z Q η) : 0 ≤ Q :=
  (norm_nonneg _).trans w.first

theorem thickness (w : Window a z Q η) : 0 ≤ η :=
  (abs_nonneg _).trans w.im_first

variable {f : Flavor} {t : ℝ}

private theorem changed (w : Window a z Q η) (h : Q ≤ Q') (h' : η ≤ η')
    (hx : ‖(act a f t).f z a‖ ≤ Q')
    (hi : |((act a f t).f z a).im| ≤ η') :
    Window a ((act a f t).f z) Q' η' := by
  have he : (act a f t).f z a.swap = z a.swap := act_mate ..
  exact ⟨hx, he ▸ w.second.trans h, hi, he ▸ w.im_second.trans h'⟩

theorem shift (w : Window a z Q η) (h : Q + |t| ≤ Q') :
    Window a ((act a .lin t).f z) Q' η := by
  refine w.changed ((le_add_of_nonneg_right (abs_nonneg t)).trans h) le_rfl ?_ ?_
  · rw [lin_at]
    est [w.first, h, Complex.norm_real t]
  · rw [lin_at, Complex.add_im, Complex.ofReal_im, add_zero]
    exact w.im_first

theorem shear (w : Window a z Q η) {u} (ht : |t| ≤ u) :
    Window a ((act a .quad t).f z) ((1 + u) * Q) ((1 + u) * η) := by
  have hu := (abs_nonneg _).trans ht
  refine w.changed (by est [hu, w.budget]) (by est [hu, w.thickness]) ?_ ?_
  · rw [quad_at]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    est [ht, hu, w.first, w.swap.first]
  · rw [quad_at, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    est [ht, hu, w.im_first, w.swap.im_first]

theorem after (w : Window a z Q η) (ht : |t| ≤ f.limit Q) :
    Window a ((act a f t).f z) (2 * Q) (2 * η) := by
  have he : η ≤ 2 * η := by est [w.thickness]
  cases f with
  | ct =>
    rw [ct_f]
    exact w.mono (by est [w.budget]) he
  | lin =>
    apply (w.shift (Q' := 2 * Q) _).mono le_rfl he
    change |t| ≤ Q at ht
    est [ht]
  | quad =>
    rw [← one_add_one_eq_two]
    exact w.shear ht

end Window

/-! ## Jobs and scales -/

def level (k : ℕ) := 2 * k + 3

/-- Fixed, including constants in the grid geometry. -/
structure Device (d : ℕ) where
  pairs : 2 ≤ d
  side : ℕ
  positive : 0 < side
  k : ℕ
  T : Threshold d
  ok : T.Correct (level k)

/-- Varying problem sizes. -/
structure Job (M : Device d) where
  n : ℕ
  b : ℕ

namespace Device

variable (M : Device d)

def S : ℝ := 2 ^ M.side

def scale : RawQ := 2 ^ M.side

@[simp] theorem val_scale : val M.scale = M.S := by
  simp [scale, S]

theorem one_le : 1 ≤ M.S := one_le_pow₀ (by norm_num)

/-- Exponent large enough for output traces; also ensures narrow
tubes for the application to real inputs. -/
def K : ℕ := M.T.K + level M.k

end Device

namespace Job

variable {M : Device d} (j : Job M)

def width := j.b + M.side

theorem wide : 0 < j.width := Nat.add_pos_right _ M.positive

/-- Workspace budget. -/
def Q : ℝ := qp (M.k + 2) j.n

/-- Threshold allowance. -/
def A : ℝ := qp (level M.k) j.n

/-- Margin required in tests. -/
def g := gap (level M.k) j.n

/-- Imaginary tolerance in tests. -/
def η := gap M.T.K j.n

/-- Output budget. -/
def B : ℝ := qp M.K j.n

abbrev Has := Trace (d := d) j.n j.B

theorem A_le : j.A ≤ j.B :=
  Nat.cast_le.mpr (qp_mono (Nat.le_add_left ..) _)

theorem g_pos : 0 < j.g := gap_pos _ _
theorem η_pos : 0 < j.η := gap_pos _ _
theorem g_le : j.g ≤ 1 := gap_le_one _ _
theorem η_le : j.η ≤ 1 := gap_le_one _ _

/-- Margin at tape width `v`. -/
def clear (v : ℕ) := 2 ^ v * j.g

/-- Imaginary tolerance at tape width `v`. -/
def thin (v : ℕ) := j.η / 2 ^ v

theorem clear_next (v) : j.clear (v + 1) = 2 * j.clear v := by
  rw [clear, clear, pow_succ', mul_assoc]

theorem thin_next (v) : j.thin (v + 1) = j.thin v / 2 := by
  rw [thin, thin, pow_succ, div_div]

theorem g_clear (v) : j.g ≤ j.clear v :=
  le_mul_of_one_le_left j.g_pos.le (one_le_pow₀ (by norm_num))

theorem thin_le (v) : j.thin v ≤ j.η :=
  div_le_self j.η_pos.le (one_le_pow₀ (by norm_num))

theorem thin_width : j.thin j.width ≤ j.η / 2 :=
  div_le_div_of_nonneg_left j.η_pos.le (by norm_num)
    ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) j.wide))

structure Ready : Prop where
  room : 100 * M.S ^ 2 ≤ j.Q
  input : qp M.k j.n + (1 : ℝ) ≤ j.Q
  capacity : 1000 * j.Q ≤ j.A
  start_clear : 2 * j.clear j.width ≤ gap M.k j.n
  start_thin : gap M.K j.n ≤ j.thin j.width
  test : M.T.Spec (level M.k) j.n

open Filter

private theorem ready_start (h : j.b ≤ M.k * j.n) (hs : M.side ≤ j.n) :
    2 * j.clear j.width ≤ gap M.k j.n ∧ gap M.K j.n ≤ j.thin j.width := by
  have hw : M.k * j.n + (j.width + 1) ≤ level M.k * j.n := by
    rw [width, level, add_mul, mul_assoc]
    have := M.positive
    omega
  constructor
  · rw [clear, ← mul_assoc, ← pow_succ', g, gap, gap, mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, mul_comm, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hw
  · rw [Device.K, gap_add, thin, η, gap, gap, div_mul_div_comm, one_mul, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)

private theorem bigger (k n : ℕ) : qp k n ^ 2 ≤ qp (k + 1) n := by
  rw [qp, qp, ← pow_mul, pow_succ (n.size + 2)]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem eventual_ready (M : Device d) :
    ∀ᶠ n in atTop, ∀ b ≤ M.k * n, Ready (M := M) ⟨n, b⟩ := by
  filter_upwards [M.ok.eventual, eventually_ge_atTop M.side, eventually_ge_atTop 1000,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100 * M.S ^ 2))]
    with n ht hs hn hsiz b hb
  have hw := ready_start (M := M) ⟨n, b⟩ hb hs
  have hu : n ≤ qp (M.k + 2) n :=
    le_trans ((Nat.le_add_right _ 2).trans (qp_ge_self n))
      (qp_mono (by omega) n)
  refine ⟨hsiz.trans (Nat.cast_le.mpr hu), ?_, ?_, hw.1, hw.2, ht⟩
  · unfold Q
    have hp : 2 ≤ qp (M.k + 1) n :=
      (Nat.le_add_left ..).trans ((qp_ge_self n).trans (qp_mono (by omega) n))
    have h : qp M.k n + 1 ≤ qp (M.k + 2) n := by
      refine le_trans ?_ (bigger (M.k + 1) n)
      have : qp M.k n ≤ qp (M.k + 1) n := qp_mono (Nat.le_succ M.k) n
      rw [sq]
      have := Nat.mul_le_mul_left (qp (M.k + 1) n) hp
      omega
    exact_mod_cast h
  · unfold Q A
    have h : 1000 * qp (M.k + 2) n ≤ qp (level M.k) n := by
      refine le_trans ?_ ((bigger (M.k + 2) n).trans (qp_mono (by unfold level; omega) n))
      rw [sq]
      exact Nat.mul_le_mul_right _ (hn.trans hu)
    exact_mod_cast h

theorem Ready.span {j : Job M} (h : j.Ready) : 100 * M.S ≤ j.Q := by
  est [M.one_le, h.room]

theorem Ready.one {j : Job M} (h : j.Ready) : 1 ≤ j.Q := by
  est [M.one_le, h.span]

theorem Ready.QA {j : Job M} (h : j.Ready) : j.Q ≤ j.A := by
  est [h.one, h.capacity]

/-- Our convention for threshold tests (see `act`). -/
def test (a c : Axis d) (f : Flavor) (θ lo hi : RawQ) : Word d :=
  M.T.test j.n a (mate c) f θ (oQ c * lo) (oQ c * hi)

@[nc]
theorem test_nc {α : Type} {C : Ctx α} {j : α → Job M}
    {a c : α → Axis d} {f θ lo hi}
    (hj : Runs .nc C (fun x => (j x).n)) (pn : C.Poly (fun x => (j x).n))
    (ha : Runs .nc C a) (hc : Runs .nc C c) (hf : Runs .nc C f)
    (ht : Runs .nc C θ) (hl : Runs .nc C lo) (hh : Runs .nc C hi) :
    Runs .nc C (fun x => (j x).test (a x) (c x) (f x) (θ x) (lo x) (hi x)) :=
  M.ok.runs hj pn ha (by nc) hf ht (by nc) (by nc)

theorem test_length (a c θ l k l' k') :
    (j.test a c .quad θ l k).length = (j.test a c .quad θ l' k').length :=
  (M.ok.quad_length ..).trans (M.ok.quad_length ..).symm

theorem test_trace {j : Job M} (h : j.Ready) {a c : Axis d} (e : a.pair ≠ c.pair)
    {f : Flavor} {θ l k} (ht : |val θ| ≤ j.A)
    (hl : |val l| ≤ f.limit j.A) (hk : |val k| ≤ f.limit j.A) (s : Bool)
    {D : Set (Phase d)}
    (hd : ∀ z ∈ D, Window a z j.A j.η ∧ Window c z j.A j.η ∧
      Side ((z a).re - val θ) j.g s) :
    j.Has D (j.test a c f θ l k) (act c f (val (if s then k else l))) := by
  have hp {t} (hx : |val t| ≤ f.limit j.A) : |val (oQ c * t)| ≤ f.limit j.A := by
    rw [val_mul, abs_mul, oQ_abs, one_mul]
    exact hx
  have h0 := h.test (other e) ht (hp hl) (hp hk) s (D := D) (fun z hz =>
    let ⟨w, w', hs⟩ := hd z hz
    ⟨w, w'.swap, hs⟩)
  rw [← mul_ite, ← Complex.ofReal_ratCast, ← val, val_mul, Complex.ofReal_mul, oQ_val] at h0
  exact h0.mono (Set.Subset.refl _)
    (Nat.cast_le.mpr (qp_mono (Nat.le_add_right ..) _))

@[nc]
theorem width_nc {α : Type} {C : Ctx α} {j : α → Job M}
    (hb : Runs .nc C (fun x => (j x).b)) :
    Runs .nc C (fun x => (j x).width) := by
  unfold width
  nc

@[nc]
theorem width_poly {α : Type} {C : Ctx α} {j : α → Job M}
    (pb : C.Poly (fun x => (j x).b)) :
    C.Poly (fun x => (j x).width) :=
  pb.add (.const _)

end Job

/-! ## Binary geometry -/

def polarity (b : Bool) : ℝ := if b then 1 else -1

theorem abs_polarity (b : Bool) : |polarity b| = 1 := by
  cases b <;> simp [polarity]

def digits (v : ℕ) (r : ℕ → Bool) : ℝ :=
  ∑ i ∈ Finset.range v, polarity (r i) * (2 ^ i / 2)

theorem digits_next (v r) : digits (v + 1) r = digits v r + polarity (r v) * (2 ^ v / 2) :=
  Finset.sum_range_succ ..

/-- Tape convention: complement the sign bit. -/
def showBit (v i : ℕ) (b : Bool) : Bool := b ^^ decide (i + 1 = v)

def tape {v} (x : BitVec v) (i : ℕ) := showBit v i (x.getLsbD i)

theorem digits_tape {v} (hv : 0 < v) (x : BitVec v) :
    digits v (tape x) = (x.toInt : ℝ) + 1 / 2 := by
  induction x using BitVec.concat_induction with
  | nil => omega
  | @concat v x b ih =>
    rw [digits, Finset.sum_range_succ', BitVec.toInt_concat]
    split
    next hx =>
      subst v
      cases b <;> norm_num [tape, showBit, BitVec.getLsbD_concat_zero, polarity]
    next hx =>
      have ht (i) : tape (x.concat b) (i + 1) = tape x i := by simp [tape, showBit]
      have he (i : ℕ) :
          polarity (tape (x.concat b) (i + 1)) * (2 ^ (i + 1) / 2)
          = polarity (tape x i) * (2 ^ i / 2) * 2 := by rw [ht, pow_succ]; ring
      have hz : tape (x.concat b) 0 = b := by
        unfold tape showBit
        rw [BitVec.getLsbD_concat_zero, decide_eq_false (by omega), Bool.xor_false]
      simp only [he, hz]
      rw [← Finset.sum_mul, ← digits, ih (by omega)]
      cases b <;> simp [polarity] <;> ring

namespace Device

variable (M : Device d)

/-- Width of an interval specified by a tape of length `v`. -/
def unit (v : ℕ) := M.S / 2 ^ v

/-- Center of such an interval. -/
def point (v : ℕ) (r : ℕ → Bool) := digits v r * M.unit v

theorem unit_next (v) : M.unit (v + 1) = M.unit v / 2 := by
  rw [unit, unit, pow_succ, div_div]

theorem unit_mul (v) : M.unit v * 2 ^ v = M.S :=
  div_mul_cancel₀ _ (by positivity)

theorem point_next (v r) :
    M.point (v + 1) r = M.point v r / 2 + polarity (r v) * (M.S / 4) := by
  rw [point, point, unit_next, digits_next, ← M.unit_mul v]
  ring

theorem point_abs (v r) : |M.point v r| ≤ M.S / 2 - M.unit v / 2 := by
  induction v with
  | zero => simp [point, digits, unit]
  | succ v ih =>
    rw [point_next, unit_next]
    est [ih, abs_polarity (r v), M.one_le]

end Device

namespace Job

variable {M : Device d} (j : Job M)

theorem unit_width : M.unit j.width = mesh j.b := by
  rw [Device.unit, width, pow_add, Device.S, mesh]
  field_simp

theorem point_width (x : BitVec j.width) :
    M.point j.width (tape x) = mid j.b x := by
  rw [Device.point, digits_tape j.wide, unit_width, mid]

theorem mid_abs (x : BitVec j.width) : |mid j.b x| ≤ M.S / 2 - mesh j.b / 2 := by
  rw [← j.point_width, ← j.unit_width]
  exact M.point_abs ..

/-- Geometry needed for a tape, read from `x` with companion `y`. -/
structure Cell (v : ℕ) (r : ℕ → Bool) (x y : ℂ) : Prop where
  rx : |x.re - M.point v r| ≤ M.unit v / 2 - j.clear v
  ry : |y.re| ≤ M.S / 2 - j.clear v
  ix : |x.im| ≤ j.thin v
  iy : |y.im| ≤ j.thin v

namespace Cell

variable {j} {v : ℕ} {r : ℕ → Bool} {x y : ℂ}

theorem re (c : j.Cell v r x y) : |x.re| ≤ M.S / 2 - j.clear v := by
  est [c.rx, M.point_abs v r]

theorem side (c : j.Cell (v + 1) r x y) : Side x.re j.g (r v) := by
  have h := c.rx
  rw [M.point_next, M.unit_next, polarity] at h
  rw [Side]
  generalize r v = b at *
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    est [h, M.point_abs v r, j.g_clear (v + 1)]

/-- After depositing the leading bit on the companion axis, its value can
be used to uncompute a temporary tag. -/
theorem recover (c : j.Cell (v + 1) r x y) :
    Side (y + ((polarity (r v) * (M.S / 2) : ℝ) : ℂ)).re j.g (r v) := by
  rw [Complex.add_re, Complex.ofReal_re, Side, polarity]
  split <;> est [c.ry, j.g_clear (v + 1)]

/-- Baker map: deposit a bit and advance to the next. -/
theorem next (c : j.Cell (v + 1) r x y) :
    j.Cell v r (2 * (x + ((polarity (r v) * (-M.S / 4) : ℝ) : ℂ)))
      ((y + ((polarity (r v) * (M.S / 2) : ℝ) : ℂ)) / 2) := by
  have h := c.rx
  rw [M.point_next, M.unit_next] at h
  have hp := j.clear_next v
  have hu := j.thin_next v
  constructor
  · rw [two_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re]
    est [h, hp, j.g_clear v, j.g_pos]
  · rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
    est [c.ry, hp, M.one_le, abs_polarity (r v)]
  · rw [two_mul, Complex.add_im, Complex.add_im, Complex.ofReal_im]
    est [c.ix, hu]
  · rw [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im]
    est [c.iy, hu]

variable {z : Phase d} {a : Axis d}

theorem window (c : j.Cell v r (z a) (z (mate a))) (h : j.Ready) :
    Window a z j.Q j.η := by
  have aux (w : ℂ) (hw : |w.re| ≤ M.S / 2 - j.clear v) (hw' : |w.im| ≤ j.η) : ‖w‖ ≤ j.Q := by
    est [hw, hw', j.η_le, j.g_clear v, j.g_pos, h.span, M.one_le, w.norm_le_abs_re_add_abs_im]
  have h1 := c.ix.trans (j.thin_le v)
  have h2 := c.iy.trans (j.thin_le v)
  exact ⟨aux _ c.re h1, aux _ c.ry h2, h1, h2⟩

theorem off (c : j.Cell v r (z a) (z (mate a))) {b : Axis d}
    (e : b.pair ≠ a.pair) {f t} :
    j.Cell v r ((act b f t).f z a) ((act b f t).f z (mate a)) := by
  rw [act_off_pair _ _ _ e, act_off_pair _ _ _ (other e)]
  exact c

end Cell
end Job
end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Job

open NC

variable {d : ℕ} {M : Device d} {j : Job M} {a c : Axis d} {D : Set (Phase d)}

/-! ## Squeeze by four shears -/

def quad (a : Axis d) (t : RawQ) : Word d :=
  [(.quad (mate a), oQ a * t)]

def stretch (a : Axis d) : Word d :=
  quad (mate a) (-2) ++ quad a (-1 / 2) ++ quad (mate a) 1 ++ quad a 1

def squeeze (a : Axis d) : Lift d ℂ :=
  act a .quad 1 * (act (mate a) .quad 1 * (act a .quad (-1 / 2) * act (mate a) .quad (-2)))

theorem act_mate_self (a : Axis d) (f : Flavor) (t : ℝ) (z : Phase d) :
    (act (mate a) f t).f z a = z a :=
  act_off _ _ _ a.swap_ne_self

theorem squeeze_xy (a : Axis d) (z : Phase d) :
    (squeeze a).f z a = 2 * z a ∧ (squeeze a).f z (mate a) = z (mate a) / 2 := by
  simp only [squeeze, Lift.f_mul, Equiv.Perm.mul_apply, act_mate, act_mate_self,
    quad_at, mate_mate]
  push_cast
  constructor <;> ring

theorem across (e : a.pair ≠ c.pair) : (mate a).pair ≠ c.pair :=
  (other e.symm).symm

theorem squeeze_comm (e : a.pair ≠ c.pair) {f t} : Commute (squeeze a) (act c f t) :=
  (act_comm e).mul_left ((act_comm (across e)).mul_left
    ((act_comm e).mul_left (act_comm (across e))))

theorem squeeze_off (e : a.pair ≠ c.pair) (z : Phase d) :
    (squeeze a).f z c = z c := by
  simp only [squeeze, Lift.f_mul, Equiv.Perm.mul_apply, act_off_pair _ _ _ e,
    act_off_pair _ _ _ (across e)]

private theorem quad_more {q η} {w L}
    (h : j.Ready) (hw : j.Has D w L ∧
      ∀ z ∈ D, Window a (L.f z) q η)
    (t : RawQ) (ht : |val t| ≤ 2) (hq : q ≤ 1000 * j.Q) :
    j.Has D (w ++ quad a t) (act a .quad (val t) * L) ∧
      ∀ z ∈ D, Window (mate a) ((act a .quad (val t) * L).f z) (3 * q) (3 * η) := by
  refine ⟨hw.1.append ?_, ?_⟩
  · have he : orientation a * (val t : ℂ) = (oQ a * t).toRat := by
      rw [← Complex.ofReal_ratCast, ← val, val_mul, Complex.ofReal_mul, oQ_val]
    rw [act, he]
    apply Trace.step
    · rw [← val, val_mul, abs_mul, oQ_abs, one_mul]
      est [ht, h.capacity, h.one, j.A_le]
    · rintro _ ⟨z, hz, rfl⟩ i hi
      have : i = mate a := by simpa [Shape.drivers] using hi
      subst i
      exact (hw.2 z hz).second.trans (hq.trans (h.capacity.trans j.A_le))
  · intro z hz
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact ((hw.2 z hz).shear ht).swap

theorem squeeze_trace (h : j.Ready)
    (hd : ∀ z ∈ D, Window a z (3 * j.Q) j.η) :
    j.Has D (stretch a) (squeeze a) := by
  have h0 : j.Has D [] 1 := Trace.nil
  have h1 := quad_more h ⟨h0, fun z hz => (hd z hz).swap⟩
    (-2) (by norm_num) (by est [h.one])
  rw [mate_mate, mul_one] at h1
  have h2 := quad_more h h1 (-1 / 2) (by norm_num) (by est [h.one])
  have h3 := quad_more h h2 1 (by norm_num) (by est [h.one])
  rw [mate_mate] at h3
  have h4 := (quad_more h h3 1 (by norm_num) (by est [h.one])).1
  simp only [val_neg, val_ofNat, val_div, val_one] at h4
  exact h4

/-! ## The conditional translations and one Baker step -/

def tagSize (j : Job M) : RawQ := 4 * (qp (M.k + 2) j.n : RawQ)

@[simp]
theorem val_tagSize (j : Job M) : val j.tagSize = 4 * j.Q := by simp [tagSize, Q]

/-- Binary shift: positive coefficient on `true` side (if input
coefficient is positive), negative on `false` side. -/
def binary (j : Job M) (a c : Axis d) (t : RawQ) : Word d :=
  j.test a c .lin 0 (-t) t

theorem binary_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    {q q'} (t : RawQ) (s : Bool) (ht : |val t| ≤ 1000 * j.Q)
    (hd : ∀ z ∈ D, Window a z q j.η ∧ Window c z q' j.η ∧ Side (z a).re j.g s)
    (hq : q ≤ 1000 * j.Q) (hq' : q' ≤ 1000 * j.Q) :
    j.Has D (j.binary a c t) (act c .lin (polarity s * val t)) := by
  rw [show polarity s * val t = val (if s then t else -t) by cases s <;> simp [polarity]]
  have hh := ht.trans h.capacity
  refine test_trace h e ?_ ?_ hh s ?_
  · simpa only [val_zero, abs_zero] using
      (zero_le_one.trans (h.one.trans h.QA))
  · rwa [val_neg, abs_neg]
  · intro z hz
    obtain ⟨wa, wc, hs⟩ := hd z hz
    rw [val_zero, sub_zero]
    exact ⟨wa.mono (hq.trans h.capacity) le_rfl, wc.mono (hq'.trans h.capacity) le_rfl, hs⟩

def deposit (j : Job M) (a c : Axis d) : Word d :=
  j.binary c a (-M.scale / 4) ++ j.binary c (mate a) (M.scale / 2)

def push (M : Device d) (a : Axis d) (s : Bool) : Lift d ℂ :=
  act (mate a) .lin (polarity s * (M.S / 2)) *
    act a .lin (polarity s * (-M.S / 4))

theorem push_comm (e : a.pair ≠ c.pair) {s f t} :
    Commute (push M a s) (act c f t) :=
  (act_comm (across e)).mul_left (act_comm e)

theorem push_off (e : a.pair ≠ c.pair) (z : Phase d) {s} :
    (push M a s).f z c = z c := by
  simp only [push, Lift.f_mul, Equiv.Perm.mul_apply, act_off_pair _ _ _ (across e),
    act_off_pair _ _ _ e]

private theorem through_first (h : j.Ready) {z}
    (w : Window a z j.Q j.η) (s) :
    Window (mate a) ((act a .lin (polarity s * (-M.S / 4))).f z) (2 * j.Q) j.η :=
  (w.shift (by est [h.span, M.one_le, abs_polarity s])).swap

theorem through_push (h : j.Ready) {z} (w : Window a z j.Q j.η) (s) :
    Window a ((push M a s).f z) (3 * j.Q) j.η := by
  have w' : Window (mate a) ((push M a s).f z) (3 * j.Q) j.η :=
    (through_first h w s).shift (by est [h.span, M.one_le, abs_polarity s])
  simpa only [mate_mate] using w'.swap

theorem push_trace (h : j.Ready) (e : a.pair ≠ c.pair) (s : Bool)
    (hd : ∀ z ∈ D, Window c z (6 * j.Q) j.η ∧ Window a z j.Q j.η ∧ Side (z c).re j.g s) :
    j.Has D (j.deposit a c) (push M a s) := by
  have x := binary_trace h e.symm (-M.scale / 4) s
    (by simp only [val_div, val_neg, val_ofNat, Device.val_scale]
        est [h.span, M.one_le])
    hd (by est [h.one]) (by est [h.one])
  rw [val_div, val_neg, val_ofNat, Device.val_scale] at x
  apply x.append
  have ht : val (M.scale / 2) = M.S / 2 := by simp
  rw [← ht]
  refine binary_trace h (other e.symm) (q := 6 * j.Q) (q' := 2 * j.Q) _ s
    (by rw [ht]; est [h.span, M.one_le]) ?_ (by est [h.one]) (by est [h.one])
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨wc, wa, hs⟩ := hd z hz
  rw [act_off_pair _ _ _ e]
  exact ⟨wc.off e, through_first h wa s, hs⟩

/-- Deposit using a temporary tag. Its inverse tag is guarded on the
companion axis. -/
def depositWithTag (j : Job M) (a c : Axis d) : Word d :=
  j.binary a c j.tagSize ++ j.deposit a c ++ undo (j.binary (mate a) c j.tagSize)

variable {v : ℕ} {r : ℕ → Bool}

theorem tagged_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    (hd : ∀ z ∈ D, j.Cell (v + 1) r (z a) (z (mate a)) ∧ Window c z (2 * j.Q) j.η) :
    j.Has D (j.depositWithTag a c) (push M a (r v)) := by
  let s := r v
  let U := act c .lin (polarity s * val j.tagSize)
  let H := push M a s
  have ht : |val j.tagSize| ≤ 1000 * j.Q := by rw [val_tagSize]; est [h.one]
  have h1 : j.Has D (j.binary a c j.tagSize) U :=
    binary_trace h e _ s ht
      (fun z hz => let ⟨b, w⟩ := hd z hz; ⟨b.window h, w, b.side⟩)
      (by est [h.one]) (by est [h.one])
  have h2 : j.Has (U.f '' D) (j.deposit a c) H := by
    apply push_trace h e
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨b, w⟩ := hd z hz
    refine ⟨w.shift ?_, (b.window h).off e.symm, ?_⟩
    · rw [val_tagSize]; est [h.one, abs_polarity s]
    rw [lin_at, Complex.add_re, Complex.ofReal_re, val_tagSize, Side, polarity]
    split <;> est [h.one, j.g_le, (z c).abs_re_le_norm.trans w.first]
  refine h1.around h2 ?_ (push_comm e).symm
  refine binary_trace h (across e) (q := 3 * j.Q) (q' := 2 * j.Q)
    _ s ht ?_ (by est [h.one]) (by est [h.one])
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨b, w⟩ := hd z hz
  refine ⟨(through_push h (b.window h) s).swap,
    w.via (push_off e _) (push_off (other e) _), ?_⟩
  rw [push, Lift.f_mul,
    Equiv.Perm.mul_apply, lin_at, act_mate]
  exact b.recover

/-- Baker step word. -/
def advance (j : Job M) (a c : Axis d) : Word d :=
  j.depositWithTag a c ++ stretch a

/-- Branch lift. -/
def baker (M : Device d) (a : Axis d) (s : Bool) : Lift d ℂ :=
  squeeze a * push M a s

theorem advance_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    (hd : ∀ z ∈ D, j.Cell (v + 1) r (z a) (z (mate a)) ∧ Window c z (2 * j.Q) j.η) :
    j.Has D (j.advance a c) (baker M a (r v)) := by
  refine (tagged_trace h e hd).append (squeeze_trace h ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact through_push h ((hd z hz).1.window h) _

theorem baker_comm (e : a.pair ≠ c.pair) {s f t} :
    Commute (baker M a s) (act c f t) :=
  (squeeze_comm e).mul_left (push_comm e)

theorem baker_off (e : a.pair ≠ c.pair) (z : Phase d) {s} :
    (baker M a s).f z c = z c := by
  rw [baker, Lift.f_mul, Equiv.Perm.mul_apply, squeeze_off e, push_off e]

theorem baker_cell {z : Phase d} (hz : j.Cell (v + 1) r (z a) (z (mate a))) :
    j.Cell v r ((baker M a (r v)).f z a) ((baker M a (r v)).f z (mate a)) := by
  rw [baker, Lift.f_mul, Equiv.Perm.mul_apply, (squeeze_xy ..).1, (squeeze_xy ..).2,
    push, Lift.f_mul, Equiv.Perm.mul_apply, act_mate_self, lin_at, lin_at, act_mate]
  exact hz.next

@[local nc]
theorem stretch_nc {α : Type} {C : Ctx α} {a : α → Axis d}
    (ha : Runs .nc C a) : Runs .nc C (fun x => stretch (a x)) :=
  ha.finite _

@[nc]
theorem advance_nc {α : Type} {C : Ctx α} {j : α → Job M}
    {a c : α → Axis d}
    (hj : Runs .nc C (fun x => (j x).n)) (pn : C.Poly (fun x => (j x).n))
    (ha : Runs .nc C a) (hc : Runs .nc C c) :
    Runs .nc C (fun x => (j x).advance (a x) (c x)) := by
  unfold advance depositWithTag deposit binary tagSize
  nc

/-! ## Reading a digit -/

def scan (j : Job M) (a c : Axis d) (f : Flavor) (lo hi : RawQ) (skip : ℕ) : Word d :=
  let w := (List.replicate skip (j.advance a c)).flatten
  w ++ j.test a c f 0 lo hi ++ undo w

/-- Read a digit, in signed convention. -/
def read (j : Job M) (t : Wire d) (c : Axis d) (f : Flavor) (lo hi : RawQ) : Word d :=
  j.scan t.1 c f (if t.2 + 1 = j.width then hi else lo)
    (if t.2 + 1 = j.width then lo else hi) (j.width - (t.2 + 1))

theorem scan_more (j : Job M) (a c : Axis d) (f : Flavor) (lo hi : RawQ) (skip : ℕ) :
    j.scan a c f lo hi (skip + 1) =
      j.advance a c ++ j.scan a c f lo hi skip ++ undo (j.advance a c) := by
  simp only [scan, List.replicate_succ, List.flatten_cons, undo_append, List.append_assoc]

theorem read_length (j : Job M) (t c lo hi lo' hi') :
    (j.read t c .quad lo hi).length = (j.read t c .quad lo' hi').length := by
  simp only [read, scan, List.length_append]
  exact congrArg (fun k => _ + k + _) (j.test_length ..)

@[nc]
theorem read_nc {α : Type} {C : Ctx α} {j : α → Job M}
    {t : α → Wire d} {c : α → Axis d} {f lo hi}
    (hj : Runs .nc C (fun x => (j x).n)) (pn : C.Poly (fun x => (j x).n))
    (hb : Runs .nc C (fun x => (j x).b)) (pb : C.Poly (fun x => (j x).b))
    (ht : Runs .nc C t) (hc : Runs .nc C c) (hf : Runs .nc C f)
    (hl : Runs .nc C lo) (hh : Runs .nc C hi) :
    Runs .nc C (fun x => (j x).read (t x) (c x) (f x) (lo x) (hi x)) := by
  have hw : C.Poly (fun x => (j x).width) := by nc
  have : C.Poly (fun x => (j x).width - ((t x).2 + 1)) :=
    hw.mono (Filter.Eventually.of_forall (fun _ => Nat.sub_le ..))
  unfold read scan
  nc

theorem scan_trace (h : j.Ready) (e : a.pair ≠ c.pair)
    {f : Flavor} {lo hi} (hl : |val lo| ≤ f.limit j.Q) (hh : |val hi| ≤ f.limit j.Q)
    (i skip : ℕ)
    (hd : ∀ z ∈ D, j.Cell (i + 1 + skip) r (z a) (z (mate a)) ∧ Window c z j.Q (j.η / 2)) :
    j.Has D (j.scan a c f lo hi skip) (act c f (val (if r i then hi else lo))) := by
  have he : j.η / 2 ≤ j.η := half_le_self j.η_pos.le
  induction skip generalizing D with
  | zero =>
    have hp : f.limit j.Q ≤ f.limit j.A := by
      unfold Flavor.limit
      split
      · exact le_rfl
      · exact h.QA
    simp only [scan, List.replicate_zero, List.flatten_nil, undo, List.reverse_nil,
      List.map_nil, List.nil_append, List.append_nil]
    refine test_trace h e (by rw [val_zero, abs_zero]; est [h.QA, h.one])
      (hl.trans hp) (hh.trans hp) _ ?_
    intro z hz
    obtain ⟨b, w⟩ := hd z hz
    rw [val_zero, sub_zero]
    exact ⟨(b.window h).mono h.QA le_rfl, w.mono h.QA he, b.side⟩
  | succ skip ih =>
    rw [scan_more]
    refine (advance_trace h e (v := i + 1 + skip) (r := r) ?_).around (ih ?_)
      (advance_trace h e ?_) (baker_comm e)
    · intro z hz
      obtain ⟨b, w⟩ := hd z hz
      exact ⟨b, w.mono (by est [h.one]) he⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, w⟩ := hd z hz
      exact ⟨baker_cell b, w.via (baker_off e _) (baker_off (other e) _)⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, w⟩ := hd z hz
      refine ⟨b.off e.symm, (w.after ?_).mono le_rfl (by est)⟩
      split <;> assumption

theorem read_trace (h : j.Ready)
    {t : Wire d} (ht : t.2 < j.width) (e : t.1.pair ≠ c.pair)
    {f : Flavor} {lo hi} (hl : |val lo| ≤ f.limit j.Q) (hh : |val hi| ≤ f.limit j.Q)
    (u : Label d j.width)
    (hd : ∀ z ∈ D, j.Cell j.width (tape (u t.1)) (z t.1) (z (mate t.1)) ∧
      Window c z j.Q (j.η / 2)) :
    j.Has D (j.read t c f lo hi) (act c f (val (if bit u t then hi else lo))) := by
  let l := if t.2 + 1 = j.width then hi else lo
  let r := if t.2 + 1 = j.width then lo else hi
  have hb : (if tape (u t.1) t.2 then r else l) = (if bit u t then hi else lo) := by
    unfold tape showBit l r bit
    by_cases y : t.2 + 1 = j.width <;>
      cases (u t.1).getLsbD t.2 <;> simp [y]
  rw [← hb]
  refine scan_trace h e (by split <;> assumption)
    (by split <;> assumption) _ _ ?_
  rw [Nat.add_sub_of_le ht]
  exact hd

/-! ## Coordinate margins and the read macro on real data -/

/-- Complex ball used to certify a path. -/
def tube (j : Job M) (z : Pairs d ℝ) : Set (Phase d) :=
  Metric.closedBall (Pairs.castVec Complex.ofRealHom z) (gap M.K j.n)

/-- Internal goal before final formatting. -/
def Delivers (j : Job M) (z : Pairs d ℝ) (w : Word d) (L : Lift d ℝ) : Prop :=
  (∀ z' ∈ j.tube z, ‖z'‖ ≤ j.B) ∧
  ∃ H, j.Has (j.tube z) w H ∧ H.realPart = L

structure Offset (j : Job M) (x : ℂ) : Prop where
  re : |x.re| ≤ mesh j.b / 2 - j.clear j.width
  im : |x.im| ≤ j.thin j.width

def Inside (j : Job M) (i : BitVec j.width) (x : ℂ) : Prop :=
  j.Offset (x - mid j.b i)

variable {i k : BitVec j.width} {x y : ℂ}

theorem Offset.inside (h : j.Offset x) (i : BitVec j.width) :
    j.Inside i (x + mid j.b i) := by
  rw [Inside, add_sub_cancel_right]
  exact h

namespace Inside

theorem re (h : j.Inside i x) :
    |x.re - mid j.b i| ≤ mesh j.b / 2 - j.clear j.width := by
  simpa only [Complex.sub_re, Complex.ofReal_re] using Offset.re h

theorem im (h : j.Inside i x) : |x.im| ≤ j.thin j.width := by
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using Offset.im h

theorem endpt (h : j.Inside i x) : |x.re| ≤ M.S / 2 - j.clear j.width := by
  est [h.re, j.mid_abs i]

theorem bound (h : j.Inside i x) : ‖x‖ ≤ M.S := by
  est [h.endpt, h.im, j.thin_width, j.η_le, j.g_clear j.width, j.g_pos,
    x.norm_le_abs_re_add_abs_im, M.one_le]

theorem cell (hx : j.Inside i x) (hy : j.Inside k y) :
    j.Cell j.width (tape i) x y := by
  refine ⟨?_, hy.endpt, hx.im, hy.im⟩
  rw [point_width, unit_width]
  exact hx.re

end Inside

variable {z : Pairs d ℝ} {z' : Phase d}

theorem tube_norm (hz : z' ∈ j.tube z) (a) : ‖z' a - z a‖ ≤ gap M.K j.n := by
  rw [tube, Metric.mem_closedBall, dist_eq_norm] at hz
  exact (norm_le_pi_norm _ a).trans hz

theorem tube_im (h : j.Ready) (hz : z' ∈ j.tube z) (a) :
    |(z' a).im| ≤ j.thin j.width := by
  have hi := (Complex.abs_im_le_norm _).trans (tube_norm hz a)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  exact hi.trans h.start_thin

theorem tube_inside (h : j.Ready) (hz : z' ∈ j.tube z)
    (hx : Interior (gap M.k j.n) j.b i (z a)) : j.Inside i (z' a) := by
  constructor
  · rw [Complex.sub_re, Complex.ofReal_re]
    have hb : gap M.K j.n ≤ j.g := gap_anti (Nat.le_add_left ..) _
    have hi := (Complex.abs_re_le_norm _).trans (tube_norm hz a)
    rw [Complex.sub_re, Complex.ofReal_re] at hi
    unfold Interior at hx
    est [hi, hx, hb, j.g_clear j.width, h.start_clear]
  · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact tube_im h hz a

theorem tube_bound (h : j.Ready) (hz : z' ∈ j.tube z) (a)
    (hc : ‖z‖ ≤ qp M.k j.n) : ‖z' a‖ ≤ j.Q := by
  have hi := (norm_le_pi_norm _ a).trans hc
  rw [← sub_add_cancel (z' a) (z a : ℂ)]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real]
  est [hi, tube_norm hz a, gap_le_one M.K j.n, h.input]

/-- Quadratic read as in `BakerSpec`. -/
def probe (j : Job M) (t : Wire d) (a : Axis d) (p : RawQ) : Word d :=
  j.read t (mate a) .quad 0 (oQ (mate a) * p)

theorem probe_length (j : Job M) (t a p p') :
    (j.probe t a p).length = (j.probe t a p').length :=
  j.read_length ..

@[nc]
theorem probe_nc {α : Type} {C : Ctx α} {j : α → Job M} {t a p}
    (hj : Runs .nc C (fun x => (j x).n)) (pn : C.Poly (fun x => (j x).n))
    (hb : Runs .nc C (fun x => (j x).b)) (pb : C.Poly (fun x => (j x).b))
    (ht : Runs .nc C t) (ha : Runs .nc C a) (hp : Runs .nc C p) :
    Runs .nc C (fun x => (j x).probe (t x) (a x) (p x)) := by
  unfold probe
  nc

theorem probe_delivers (h : j.Ready)
    {t : Wire d} (ht : t.2 < j.width) (e : t.1.pair ≠ a.pair)
    {p : RawQ} (hp : |p.toRat| ≤ 1)
    {u : Label d j.width} (hc : ‖z‖ ≤ qp M.k j.n)
    (hd : ∀ i : Axis d, i.pair = t.1.pair →
      Interior (gap M.k j.n) j.b (u i) (z i)) :
    j.Delivers z (j.probe t a p) (controlled (bit u t) a p) := by
  refine ⟨fun z' hz => ?_, ?_⟩
  · refine le_trans ?_ (h.QA.trans j.A_le)
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans h.one)).mpr
      (fun i => tube_bound h hz i hc)
  refine ⟨_, read_trace h ht (other e) ?_ ?_ u ?_, ?_⟩
  · rw [val_zero, abs_zero]; exact zero_le_one
  · rw [val_mul, abs_mul, oQ_abs, one_mul, val]
    change _ ≤ 1
    exact_mod_cast hp
  · intro z' hz
    exact ⟨(tube_inside h hz (hd _ rfl)).cell
        (tube_inside h hz (hd _ (pair_mate _))),
      tube_bound h hz _ hc, tube_bound h hz _ hc,
      (tube_im h hz _).trans j.thin_width, (tube_im h hz _).trans j.thin_width⟩
  · rw [controlled]
    split
    · rw [act, mate_mate, val_mul, Complex.ofReal_mul, oQ_val, ← mul_assoc, or_self, one_mul]
      exact Lift.realPart_eq (.shape ..)
    · rw [val_zero, act_zero, Lift.realPart_one]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Job
