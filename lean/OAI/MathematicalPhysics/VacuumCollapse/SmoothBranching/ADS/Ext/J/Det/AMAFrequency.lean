module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMADyeing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.FieldKeyCap

/-!
# Back and forth between frequencies

Some arithmetic used for comparison of the actual and model singletons.

* Recenter reeds.
* Compare tuned notes to model notes.
* In a fast test, check the shifted label when a wave
  picks up the frequency of the test.
* Elementary bond geometry. `Bond.Window`, `Bond.diff`,
  `Bond.Family.realize` (pitch and resonance details when
  realizing a bond in a family of three notes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

namespace Frequency
open scoped DPrice

variable {s : Stage} {r : Reed} {y : K}

/-! ## Pitch sites -/

section
omit [Request] [Design] [Forecast]

theorem local_zero (r : Reed) : localReed 0 r = r := by simp [localReed, Reed.B, Reed.q]

theorem local_add (x y) (r : Reed) :
    localReed (x+y) r = localReed y (localReed x r) := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp [localReed, Reed.B, Reed.q, add_mul, sub_add_eq_sub_sub]

theorem local_opp (r : Reed) :
    localReed y r.opp = (localReed y r).opp := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp [localReed, Reed.opp, Reed.B, Reed.q]
  exact neg_add_eq_sub _ _

theorem local_pitch (h : r.q ≠ 0) (y : K) :
    (localReed y r).B / (localReed y r).q = r.B / r.q - y := by
  change (_ - y * r.q) / r.q = _
  rw [sub_div, mul_div_cancel_right₀ _ h]

theorem local_retune (p : Plane) (h : r.q ≠ 0) (y : K) :
    p.retune y (p.baseNote r).lab = (p.baseNote (localReed y r)).lab := by
  refine Prod.ext rfl ?_
  change p.baseKey r + p.c * y * (2 * r.B - y * r.q) = _
  let a := r.spin * p.Ω
  let b := |r.q| / r.q * p.Φ * (r.level + 1 / 2)
  change -(p.c * r.B ^ 2 / r.q + a + b) + _ =
    -(p.c * (r.B-y*r.q)^2 / r.q + a + b)
  field_simp
  ring

end

theorem audible_retune (hy : Place s y) {l} (hl : s.Audible l) :
    s.Audible (s.retune y l) :=
  ⟨hl.top, hl.low, (s.pitch_retune y hl.low.ne_zero).symm ▸ hl.pitch.sub hy⟩

theorem test_shift (hy : Place s y) (hr : s.TestReed r) :
    s.TestReed (localReed y r) where
  valid := localReed_valid y (r := r) hr.valid
  audible := by rw [← local_retune _ (show r.q ≠ 0 from hr.audible.low.ne_zero)]
                exact audible_retune hy hr.audible
  level := hr.level
  near := by rw [Plane.Λ_baseNote]; exact .zero

theorem test_shift_iff (hy : Place s y) :
    s.TestReed (localReed y r) ↔ s.TestReed r :=
  ⟨fun h => by simpa [← local_add, local_zero] using test_shift (s := s) hy.neg h,
   test_shift hy⟩

variable [PlaneTheory] (hs : s.Valid) {n : Note}
include hs

theorem near_reed (hn : s.Tuned n) (h : Price 0 (n.pitch - y)) :
    let r := localReed y (s.frame.reed n)
    Price 0 (r.B / r.q) := by
  dsimp only
  rw [local_pitch (r := s.frame.reed n) hn.audible.low.ne_zero,
      ← sub_sub_sub_cancel_left _ _ n.pitch]
  exact h.sub ((hn.pitch_reed hs).mono (by eprice [s.weight_pos]))

/-! ## The difference between the actual note and the model note -/

/-- Base note of the same reed. -/
abbrev model (s : Stage) (n : Note) := s.baseNote (s.frame.reed n)

omit hs [PlaneTheory] in
theorem b_price {l : Label} (hl : s.Audible l) :
    Price (-s.pitchR - s.bandN) l.b := by
  rw [sub_eq_add_neg]
  exact (div_mul_cancel₀ _ hl.low.ne_zero : l.pitch * l.q = l.b) ▸ hl.pitch.mul hl.top

theorem b_error (hn : s.Tuned n) :
    Price (s.fy 0.49) (n.b - (model s n).b) :=
  hn.b_reed hs

omit hs [PlaneTheory] in
theorem audible_change {l m : Label} (hl : s.Audible l)
    (hq : l.q = m.q) (hb : Price 0 (l.b - m.b)) :
    s.Audible m ∧ Price 0 (l.pitch - m.pitch) := by
  have p : Price 0 (l.pitch - m.pitch) := by
    simpa [Label.pitch, ← hq, ← sub_div] using hb.div hl.low
  refine ⟨⟨hq ▸ hl.top, hq ▸ hl.low, ?_⟩, p⟩
  rw [← sub_sub_cancel l.pitch m.pitch]
  exact hl.pitch.sub (p.mono (by eprice [s.weight_pos]))

omit hs [PlaneTheory] in
theorem change {l m : Label} (hl : Ticket s y l) (hq : l.q = m.q)
    (hb : Price 0 (l.b - m.b)) :
    Ticket s y m := by
  obtain ⟨a,p⟩ := audible_change hl.toAudible hq hb
  exact ⟨a, by simpa using (hl.near.sub p)⟩

theorem model_tuned (hn : s.Tuned n) : s.Tuned (model s n) where
  valid := ⟨hn.valid.spin, hn.valid.int, hn.valid.nonneg⟩
  audible := (audible_change hn.audible (m := (model s n).lab) rfl
    ((b_error hs hn).mono (by eprice [s.weight_pos]))).1
  level := hn.level
  near := by rw [Plane.Λ_baseNote]; exact .zero

theorem ref_cost (l : Label) (hl : s.Audible l) {b : K} (hb : Price (s.fy 0.49) b) :
    Price (s.fy 0.48) (s.c*(l.b+b)^2/l.q - s.c*l.b^2/l.q) := by
  have hc : Price 0 s.c := hs.frame.plane.bounds.c.price
  have diff : Price (s.fy 0.49) (l.b+b-l.b) := by simpa
  dprice s.weight_pos [hc, b_price hl, hb, hl.low, diff]

theorem key_cost (hn : s.Audible n.lab)
    (hb : Price (s.fy 0.49) (n.b - (model s n).b)) :
    Price (s.fy 0.48) ((n.key - (model s n).key) - s.Λ n) := by
  change Price _ ((n.key - s.baseKey _) - (n.key - s.baseKey _))
  rw [sub_sub_sub_cancel_left, Plane.baseKey, Plane.baseKey, neg_sub_neg]
  let m := model s n
  let a := n.spin * s.Ω
  let b := |n.q| / n.q * s.Φ * (n.level + 1 / 2)
  change Price _ (s.c * m.b ^ 2 / n.q + a + b - (s.c * n.b ^ 2 / n.q + a + b))
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  rw [← sub_sub_cancel n.b m.b, sub_eq_add_neg n.b (n.b-m.b)]
  exact ref_cost hs _ hn hb.neg

theorem resonance_error (hn : s.Tuned n) :
    Price (s.fy 0.48) ((n.key - (model s n).key) - s.Λ n) :=
  key_cost hs hn.audible (b_error hs hn)

/-! ## Moving the label of a hard solver by a soft frequency -/

structure Shift (s : Stage) (k : K) (l : Label) : Prop where
  q : l.q = 0
  b : Price (s.fy 0.49) l.b
  ell : l.ell = s.τ * (k*s.fast)

variable {k : K}

omit [PlaneTheory] in
theorem tag_shift (hk : OkTag s k) : Shift s k (tag s k) where
  q := mul_zero _
  b := by
    change Price _ (s.α * (s.ct * (k*s.fast) + s.cz * 0))
    rw [mul_zero, add_zero]
    have ct : Price _ s.ct := hs.frame.drift.ct_price
    have a : Price (s.fy ((1-s.β)/2)) s.α := .mon _
    dprice s.weight_pos [ct, a, hk.2, hs.clk.fast_price]
  ell := by simp [tag, Frame.lab, Label.ell, Stage.frame]

omit hs [PlaneTheory] in
theorem Shift.mute {l} (h : Shift s k l) : Shift s k (mute l.ell) :=
  ⟨rfl, show Price _ (0 : K) from .zero, h.ell⟩

omit [PlaneTheory] in
theorem Shift.ne {l} (h : Shift s k l) (hk : k ≠ 0) : l.ell ≠ 0 :=
  h.ell ▸ mul_ne_zero hs.frame.drift.τ_pos.ne' (mul_ne_zero hk hs.clk.fast_pos.ne')

omit hs [PlaneTheory] in
theorem Shift.add {l} (h : Shift s k l) {m} (hm : Ticket s y m) :
    Ticket s y (l + m) :=
  change hm (by change _ = l.q + _; rw [h.q, zero_add])
    (by simpa [Label.b] using h.b.neg.mono (show 0 ≤ _ by eprice [s.weight_pos]))

/-! ## Fast shifted inversion gaps -/

def Fast (s : Stage) : Prop :=
  ∀ {n k}, s.Tuned n → OkTag s k → k ≠ 0 → ∀ {l}, Shift s k l →
    s.Gap (n.lab + l) (s.fy (4*s.ν))

/-- Weakly separated oscillator divisor with a nonzero fast index. -/
def Diophantine (s : Stage) : Prop :=
  ∀ {a b j m : K}, IntK a → IntK b → IntK j → IntK m →
    Price (s.fy (-(100*s.b'))) a → Price (s.fy (-(100*s.b'))) b →
    Price (-(s.ny (s.v 230.449))) j → a ≠ 0 →
    Low (s.fy (4*s.ν)) (s.τ*(a*s.fast)+b*s.Ω+j*s.Φ+m)

omit hs [PlaneTheory] in
theorem gap_eq (n : Note) (i : Voice) {l} (h : Shift s k l) :
    s.Λ ((n.lab + l).note i) =
      (s.Λ n +
        (s.c*(n.b+l.b)^2/n.q - s.c*n.b^2/n.q)) +
      (s.τ * (k*s.fast) + (i.spin-n.spin) * s.Ω +
        (|n.q|/n.q*(i.level-n.level))*s.Φ + (i.key-(n.lab+l).ell)) := by
  change i.key - -(s.c*(n.b+l.b)^2/(n.q+l.q) + i.spin*s.Ω +
      |n.q+l.q|/(n.q+l.q)*s.Φ*(i.level + 1/2)) =
    (n.key - -(s.c*n.b^2/n.q + n.spin*s.Ω + |n.q|/n.q*s.Φ*(n.level+1/2)) + _) + _
  rw [h.q, add_zero, show (n.lab+l).ell = n.key+l.ell from rfl, h.ell]
  ring

omit hs [PlaneTheory] [Request] [Design] [Forecast] in
theorem unit {x : K} (hx : x = 1 ∨ x = -1) : IntK x ∧ Price 0 x := by
  rcases hx with rfl | rfl
  · exact ⟨.one,.one⟩
  · exact ⟨IntK.one.neg,Price.one.neg⟩

theorem fast (d : Diophantine s) : Fast s := by
  intro n k hn hk ne l hl i hi hp
  rw [gap_eq n i hl, add_comm]
  apply Low.add
  · have nq : n.q ≠ 0 := hn.audible.low.ne_zero
    obtain ⟨ni,np⟩ := unit (x := n.spin) hn.valid.spin
    obtain ⟨ii,ip⟩ := unit hi.spin
    obtain ⟨qi,qp⟩ := unit (x := |n.q|/n.q) (by
      rcases nq.lt_or_gt with h|h
      · right; rw [abs_of_neg h, neg_div, div_self nq]
      · left; rw [abs_of_pos h, div_self nq])
    exact d hk.1 (ii.sub ni) (qi.mul (hi.int.sub hn.valid.int)) hi.twist
      (hk.2.mono (by eprice [s.weight_pos]))
      ((ip.sub np).mono (by eprice [s.weight_pos]))
      (by dprice s.weight_pos [qp, hp, hn.level]) ne
  · exact (hn.near.high (by eprice [s.weight_pos])).add
      ((ref_cost hs _ hn.audible hl.b).high (by eprice [s.weight_pos]))

end Frequency

namespace Bond

/-! ## Elementary bond geometry

Unless indicated, this works without knowing a specific price for the gap,
beyond highness at zero.
-/

/-- Charge and level ranges. -/
structure Window (s : Stage) (q m : K) : Prop where
  pos : 0 < q
  floor : Limited q⁻¹
  ceiling : Limited (q / s.n)
  level : Limited (m/q)

variable {s : Stage} {t E : ℝ} {z : Bond} (h : z.Valid s t E)

namespace Window

variable {q m : K}

theorem low (h : Window s q m) : Low 0 q := by
  simpa using h.floor.price.inv (inv_ne_zero h.pos.ne')

theorem price (h : Window s q m) : Price (-s.bandN) q := by
  have hn : Price (-s.bandN) s.n := by
    simpa only [Params.bandN, Params.fy, mul_neg] using
      (show Price _ s.n from Price.mon _)
  simpa [div_mul_cancel₀ _ (show s.n ≠ 0 from (mon_pos _).ne')] using h.ceiling.price.mul hn

theorem level_price (h : Window s q m) : Price (-s.bandN) m := by
  simpa [div_mul_cancel₀ _ h.pos.ne'] using h.level.price.mul h.price

end Window

namespace Valid
include h

theorem pos₂ : 0 < z.2.q := h.pos.trans h.lt
theorem δ_pos : 0 < z.δ := sub_pos.mpr h.lt

theorem ratio_limit : Limited (z.δ / z.1.q) :=
  (Limited.real t).of_abs_le (by
    rw [abs_of_pos (div_pos h.δ_pos h.pos)]
    exact h.ratio.le.trans (le_abs_self _))

theorem ratio₂ : Limited (z.2.q / z.1.q) := by
  have := h.ratio_limit.add (Limited.one (A := K))
  rwa [δ, sub_div, div_self h.pos.ne', sub_add_cancel] at this

theorem window₁ : Window s z.1.q z.1.level where
  pos := h.pos
  floor := by
    have := h.low.mul h.ratio_limit
    rwa [← mul_div_assoc, inv_mul_cancel₀ h.δ_pos.ne', one_div] at this
  ceiling := h.charge
  level := by
    have := h.level.mul h.ratio₂
    rw [← mul_div_assoc, div_mul_cancel₀ _ h.pos₂.ne'] at this
    apply this.of_abs_le
    rw [abs_of_nonneg (div_nonneg h.fst.nonneg h.pos.le)]
    exact (div_le_div_of_nonneg_right h.le_level h.pos.le).trans (le_abs_self _)

theorem window₂ : Window s z.2.q z.2.level where
  pos := h.pos₂
  floor := h.window₁.floor.of_abs_le (by
    rw [abs_of_pos (inv_pos.mpr h.pos₂)]
    exact (inv_anti₀ h.pos h.lt.le).trans (le_abs_self _))
  ceiling := by
    have := h.ratio₂.mul h.charge
    rwa [← mul_div_assoc, div_mul_cancel₀ _ h.pos.ne'] at this
  level := h.level

theorem window₃ : Window s z.δ (z.2.level - z.1.level) where
  pos := h.δ_pos
  floor := h.low
  ceiling := by
    have := h.ratio_limit.mul h.charge
    rwa [← mul_div_assoc, div_mul_cancel₀ _ h.pos.ne'] at this
  level := by
    rcases h.central with ⟨same,_⟩|⟨_,d,_⟩
    · rw [same, sub_self, zero_div]
      exact .zero
    have := (h.level.mul h.window₂.ceiling).mul d
    have n : s.n ≠ 0 := (mon_pos _).ne'
    rw [← mul_div_assoc _ z.2.q, div_mul_cancel₀ _ h.pos₂.ne', ← mul_div_assoc, div_mul_cancel₀ _ n] at this
    refine this.of_abs_le ?_
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h.le_level) h.δ_pos.le)]
    exact (div_le_div_of_nonneg_right (sub_le_self _ h.fst.nonneg) h.δ_pos.le).trans (le_abs_self _)

/-! ## Pitch difference -/

variable [PlaneTheory] (hs : s.Valid)

omit h [Request] [Design] [Forecast] [PlaneTheory] in
private theorem limited_sq {x : K} (hx : Limited (x ^ 2)) : Limited x := by
  apply (hx.add (Limited.one (A := K))).of_abs_le
  rw [abs_of_pos (show 0 < x^2 + 1 by positivity), abs_le]
  constructor <;> nlinarith only [sq_nonneg (x-1), sq_nonneg (x+1), sq_nonneg x]

include hs

theorem target_sq : (z.target s) ^ 2 = -s.κ*z.δ / (s.c*z.1.q*z.2.q) := by
  have g : Plane.Bounds s.toPlane := hs.frame.plane.bounds
  have p := mul_neg_of_neg_of_pos (neg_neg_of_pos g.κ_pos) h.δ_pos
  have q := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos g.c_neg h.pos) h.pos₂
  rw [target, mul_pow, K.sq_sqrt (div_pos_of_neg_of_neg p q).le, Bond.sign]
  split <;> simp

omit hs [PlaneTheory] in
/-- Pitch bounds given that `q₁ q₂ w² / δ` is limited. -/
theorem pitch_limits (w a : K) (ha : Limited a)
    (e : w ^ 2 = a*z.δ / (z.1.q*z.2.q)) :
    Limited w ∧ Limited (w*z.2.q/z.δ) := by
  constructor
  · apply limited_sq
    rw [e, div_mul_eq_div_div, mul_div_assoc a]
    rw [div_eq_mul_inv _ z.2.q]
    exact (ha.mul h.ratio_limit).mul h.window₂.floor
  · apply limited_sq
    have e' : (w*z.2.q/z.δ)^2 = a*(z.2.q/z.1.q)*z.δ⁻¹ := by
      have := h.pos; have := h.pos₂; have := h.δ_pos
      rw [div_pow, mul_pow, e]
      field_simp
    rw [e']
    exact (ha.mul h.ratio₂).mul h.low

theorem target_limits :
    Limited (z.target s) ∧ Limited (z.target s*z.2.q/z.δ) := by
  have g : Plane.Bounds s.toPlane := hs.frame.plane.bounds
  refine h.pitch_limits _ _ (g.κ.limited.neg.mul g.c.inv.limited) ?_
  rw [h.target_sq hs, mul_assoc s.c, div_mul_eq_div_div _ s.c,
      div_right_comm, div_eq_mul_inv _ s.c]
  ring

theorem shift_limits (e : 0 < E) :
    Limited z.shift ∧ Limited (z.shift*z.2.q/z.δ) := by
  have g : Plane.Bounds s.toPlane := hs.frame.plane.bounds
  have l : Limited (z.Gap s) := ⟨_, (h.gap.1.high e).shadows⟩
  refine h.pitch_limits _ _ ((l.sub g.κ.limited).mul g.c.inv.limited) ?_
  have := h.pos; have := h.pos₂; have := h.δ_pos
  have := g.c.ne
  rw [Bond.Gap, add_sub_cancel_left]
  field_simp

end Valid

/-! ## Key of a bond -/

/-- Reed of the daughter. -/
def diff (z : Bond) : Reed := (z.2.1-z.1.1, -1, z.2.level-z.1.level)

section
omit [Request] [Design] [Forecast]

theorem reed_diff (f : Frame) (n₁ n₂ : Note) :
    f.reed (Hand.of n₁ n₂).d = diff (f.reed n₁, f.reed n₂) := by
  let a := f.α * f.ct / f.τ
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change n₂.b-n₁.b-a*(n₂.key-n₁.key) = (n₂.b-a*n₂.key)-(n₁.b-a*n₁.key)
  rw [mul_sub, sub_sub_sub_comm]

private theorem quadratic (u v : K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hd : b-a ≠ 0) :
    (v-u)^2/(b-a) = a*b/(b-a)*(v/b-u/a)^2 + (v^2/b-u^2/a) := by
  field_simp
  ring

end

private theorem key (s : Stage) (r : Reed) (p : 0 < r.q) :
    s.baseKey r = -(s.c * (r.B^2/r.q) + r.spin*s.Ω + s.Φ*(r.level+1/2)) := by
  rw [Plane.baseKey, abs_of_pos p, div_self p.ne', one_mul, mul_div_assoc]

theorem baseGap (s : Stage) (p : 0 < z.1.q) (l : z.1.q < z.2.q) (spin : z.1.spin = z.2.spin) :
    s.baseKey z.2 - s.baseKey z.1 - s.baseKey z.diff = z.Gap s := by
  rw [key _ _ p, key _ _ (p.trans l), key _ _ (show 0 < z.diff.q from sub_pos.mpr l), spin]
  have e : z.diff.B^2/z.diff.q = z.1.q*z.2.q/z.δ*z.shift^2 + (z.2.B^2/z.2.q-z.1.B^2/z.1.q) :=
    quadratic _ _ _ _ p.ne' (p.trans l).ne' (sub_pos.mpr l).ne'
  rw [e, Gap, Plane.κ, show z.diff.spin = -1 from rfl,
      show z.diff.level = z.2.level-z.1.level from rfl]
  ring

namespace Valid
include h

theorem diff_valid : z.diff.Valid :=
  ⟨.inr rfl, h.snd.int.sub h.fst.int, sub_nonneg.mpr h.le_level⟩

theorem diff_pitch :
    z.diff.B/z.diff.q - z.1.B/z.1.q = z.shift*z.2.q/z.δ := by
  change (z.2.B-z.1.B)/z.δ - _ = _
  have := h.pos; have := h.pos₂; have := h.δ_pos
  unfold Bond.shift
  field_simp
  unfold δ
  ring

end Valid

open Frequency

/-- For a bond realized on tuned notes. -/
structure Family (s : Stage) (n₁ n₂ d : Note) (z : Bond) : Prop where
  tuned : s.Tuned d
  shared : Price 0 (n₂.pitch - n₁.pitch) ∧ Price 0 (d.pitch - n₁.pitch)
  detuning : Price (s.fy 0.48) (s.Λ d - (z.Gap s + (s.Λ n₂ - s.Λ n₁)))

theorem window_test {r : Reed} (w : Window s r.q r.level) (v : r.Valid)
    (b : Price (-s.pitchR) (r.B/r.q)) : s.TestReed r where
  valid := v
  audible := ⟨w.price, w.low, b⟩
  level := w.level_price
  near := by rw [Plane.Λ_baseNote]; exact .zero

theorem gap_positive (r : Bond.Range s E) : 0 < E :=
  lt_of_lt_of_le (by eprice [s.weight_pos]) r.1

theorem gap_slot (r : Bond.Range s E) : s.pinR ≤ E :=
  le_trans (by eprice [s.weight_pos]) r.1

namespace Family
variable [PlaneTheory] (hs : s.Valid) (range : Bond.Range s E)

include h hs range in
theorem diff_test (v : s.TestReed z.1) : s.TestReed z.diff := by
  apply window_test (r := z.diff) h.window₃ h.diff_valid
  have d := (h.shift_limits hs (gap_positive range)).2.price
  rw [← h.diff_pitch] at d
  rw [← sub_add_cancel (z.diff.B/z.diff.q) (z.1.B/z.1.q)]
  exact (d.mono (by eprice [s.weight_pos])).add v.audible.pitch

include h hs range in
theorem realize {n₁ n₂ : Note} (h₁ : s.Tuned n₁) (h₂ : s.Tuned n₂)
    (ez : (s.frame.reed n₁, s.frame.reed n₂) = z) :
    Family s n₁ n₂ (Hand.of n₁ n₂).d z := by
  let d := (Hand.of n₁ n₂).d
  have e₁ : s.frame.reed n₁ = z.1 := congrArg Prod.fst ez
  have e₂ : s.frame.reed n₂ = z.2 := congrArg Prod.snd ez
  have ed : s.frame.reed d = z.diff := by unfold d; rw [reed_diff, ez]
  have eb : (Frequency.model s d).b = (Frequency.model s n₂).b - (Frequency.model s n₁).b :=
    congrArg Reed.B (reed_diff ..)
  have cheap (x : K) (h : Price (s.fy 0.49) x) : Price 0 x :=
    h.mono (by eprice [s.weight_pos])

  have hn : s.TestReed z.1 := e₁ ▸ model_tuned hs h₁
  have test : s.TestReed (s.frame.reed d) := ed ▸ diff_test h hs range hn
  have bd : Price (s.fy 0.49) (d.b - (Frequency.model s d).b) := by
    rw [eb, show d.b = n₂.b - n₁.b from rfl, sub_sub_sub_comm]
    exact (b_error hs h₂).sub (b_error hs h₁)
  obtain ⟨aud, _⟩ := audible_change (m := d.lab) test.audible rfl
    (by simpa using! (cheap _ bd).neg)
  have kd := key_cost hs aud bd
  have detune : Price (s.fy 0.48) (s.Λ d - (z.Gap s + (s.Λ n₂ - s.Λ n₁))) := by
    rw [← baseGap s h.pos h.lt h.spin]
    let p (n : Note) := (n.key - s.baseKey (s.frame.reed n)) - s.Λ n
    have v : Price _ (p n₂ - p n₁ - p d) :=
      ((resonance_error hs h₂).sub (resonance_error hs h₁)).sub kd
    unfold p at v
    rw [e₁,e₂,ed,show d.key = n₂.key - n₁.key from rfl] at v
    convert v using 1
    abel
  have near : Price s.pinR (s.Λ d) := by
    have v := (detune.mono (show s.pinR ≤ _ by eprice [s.weight_pos])).add
      ((h.gap.1.mono (gap_slot range)).add (h₂.near.sub h₁.near))
    simpa using v
  have valid : d.Valid := ⟨test.valid.spin, test.valid.int, test.valid.nonneg⟩
  refine ⟨⟨valid, aud, test.level, near⟩, ?_, detune⟩

  let y (r : Reed) := r.B/r.q
  have b (n : Note) (t : s.Tuned n) : Price 0 (n.pitch - y (s.frame.reed n)) :=
    cheap _ (t.pitch_reed hs)
  have a : Price 0 (y z.1 - n₁.pitch) := by simpa [e₁] using (b n₁ h₁).neg
  have trans (n : Note) (t : s.Tuned n) (r : Reed) (e : s.frame.reed n = r)
      (p : Price 0 (y r - y z.1)) : Price 0 (n.pitch - n₁.pitch) := by
    simpa [e] using (b n t).add (p.add a)
  have lim := h.shift_limits hs (gap_positive range)
  exact ⟨trans _ h₂ _ e₂ lim.1.price,
    trans d ⟨valid, aud, test.level, near⟩ _ ed (h.diff_pitch.symm ▸ lim.2.price)⟩

end Family

/-! ## Centered bond -/

/-- Pitch origin at zero; difference snapped to the target
instead of using the actual gap. -/
def center (z : Bond) (s : Stage) : Bond :=
  (((0, z.1.q), z.1.2), ((z.target s * z.2.q, z.2.q), z.2.2))

namespace Valid
variable [PlaneTheory] (hs : s.Valid)
include h

omit [PlaneTheory] in
theorem center_shift : (z.center s).shift = z.target s := by
  change _ * z.2.q / z.2.q - 0 / z.1.q = _
  rw [mul_div_cancel_right₀ _ h.pos₂.ne', zero_div, sub_zero]

include hs

theorem center_gap : (z.center s).Gap s = 0 := by
  have g : Plane.Bounds s.toPlane := hs.frame.plane.bounds
  have := g.c.ne
  have := h.pos; have := h.pos₂; have := h.δ_pos
  rw [Bond.Gap, h.center_shift, h.target_sq hs]
  change s.κ + s.c*z.1.q*z.2.q/z.δ * _ = 0
  field_simp
  ring

theorem model_d : (z.model s).d = s.baseNote (z.center s).diff := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  exact sub_eq_zero.mp
    ((baseGap (z := z.center s) s h.pos h.lt h.spin).trans (h.center_gap hs))

/-- Used for local singletons. -/
structure Centered (s : Stage) (r : Reed) : Prop where
  test : s.TestReed r
  pitch : Price 0 (r.B / r.q)
  level : Price 0 (r.level / r.q)

theorem centered :
    Centered s (z.center s).1 ∧ Centered s (z.center s).2 ∧ Centered s (z.center s).diff := by
  have cen (r : Reed) (w : Window s r.q r.level) (v : r.Valid) (p : Price 0 (r.B/r.q)) :
      Centered s r :=
    ⟨window_test w v (p.mono (by eprice [s.weight_pos])), p, w.level.price⟩
  refine ⟨cen _ h.window₁ ⟨h.fst.spin,h.fst.int,h.fst.nonneg⟩ ?_,
    cen _ h.window₂ ⟨h.snd.spin,h.snd.int,h.snd.nonneg⟩ ?_,
    cen _ h.window₃ ⟨h.diff_valid.spin,h.diff_valid.int,h.diff_valid.nonneg⟩ ?_⟩
  · change Price 0 (0 / _)
    rw [zero_div]; exact .zero
  · change Price 0 (_ * z.2.q / z.2.q)
    rw [mul_div_cancel_right₀ _ h.pos₂.ne']
    exact (h.target_limits hs).1.price
  · change Price 0 ((_ - 0)/z.δ)
    rw [sub_zero]
    exact (h.target_limits hs).2.price

end Valid
end Bond

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
