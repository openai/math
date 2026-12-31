module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Mint
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Spec
open scoped FastVector
open Real (exp log)

variable {p : TierBudgets} {w : Weight}

/-! ## Tailored tag for amplification

The amplification fee needs an extra tag on high frequencies
to avoid contaminating a signal at its tiny initial level.
As we amplify, decrease the tag. It's not an all-or-none cost:
we also decrease (geometrically) the slope of the ramp up to the cutoff.
This ensures that even in the transition band we can drop the
right amount, unless the fee was small enough to be handled by sup.
-/

namespace Mint

variable (m : Mint p)

/-- Log gain per module; after i gains the log gain accrued,
and remaining ("owed"), add to N = log(1/μ). -/
def gain := m.N / p.modules
def accrued (i : ℕ) := i * m.gain
def owed (i : ℕ) := m.N - m.accrued i
def ramp (i : ℕ) (x : ℝ) :=
  exp (-(m.accrued i / β p)) * (m.N * (p.κ ^ (0.9825 : ℝ))⁻¹ * |x|)

/-- Tag high frequencies with the amount still owed. -/
def tag (i : ℕ) (x : ℝ) := min (m.owed i) (m.ramp i x)

@[trop_rule] theorem exp_gain : exp m.gain = m.s.A := rfl

theorem accrued_zero : m.accrued 0 = 0 := by simp [accrued]

theorem accrued_succ (i) : m.accrued (i + 1) = m.accrued i + m.gain := by
  simp [accrued, add_mul]

theorem owed_succ (i) : m.owed (i + 1) = m.owed i - m.gain := by
  rw [owed, accrued_succ, owed, ← sub_sub]

theorem level_eq (i) : m.s.level i = exp (-m.owed i) := by
  rw [Setting.level, owed, neg_sub, Real.exp_sub, exp_N, div_inv_eq_mul,
    accrued, Real.exp_nat_mul, exp_gain, mul_comm]

theorem ramp_step (i x) :
    m.ramp i x = exp (m.gain / β p) * m.ramp (i + 1) x := by
  rw [ramp, ramp, ← mul_assoc (exp (_ / _)), ← Real.exp_add, accrued_succ, add_div]
  rw [neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]

theorem gain_nonneg : 0 ≤ m.gain := div_nonneg (by payfund []) (Nat.cast_nonneg _)

theorem accrued_nonneg (i) : 0 ≤ m.accrued i := mul_nonneg (Nat.cast_nonneg _) m.gain_nonneg

theorem ramp_ok (i) : Tariff (m.ramp i) :=
  (Tariff.absVal.scale (by payfund [])).scale (by payfund [])

theorem tiny_ramp (i) {x} (hx : |x| ≤ p.κ ^ (0.9824 : ℝ)) : m.ramp i x ≤ 0.01 := by
  unfold ramp
  have he : exp (-(m.accrued i / β p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (m.accrued_nonneg _) (by payfund [])))
  payfund [hx, he]

/-- Charge order twice *at half frequency*, plus tag. -/
def ampFee (j i : ℕ) (x : ℝ) :=
  2 * m.orderFee j (x / 2) + m.tag i (x / 2)

def cap (i : ℕ) := topFee p - m.accrued i

variable {i : ℕ}

theorem accrued_last : m.accrued p.modules = m.N :=
  mul_div_cancel₀ m.N (Nat.cast_ne_zero.mpr Tuned.modules_pos.ne')

theorem accrued_le (hi : i ≤ p.modules) : m.accrued i ≤ m.N := by
  rw [← m.accrued_last]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) m.gain_nonneg

theorem owed_nonneg (hi : i ≤ p.modules) : 0 ≤ m.owed i :=
  sub_nonneg.mpr (m.accrued_le hi)

theorem tag_ok (hi : i ≤ p.modules) : Tariff (m.tag i) :=
  (m.ramp_ok i).clip (m.owed_nonneg hi)

private theorem big_const (p : TierBudgets) : exp 3e16 ≤ p.tierBudget 0 := by
  rw [show exp 3e16 = exp 1 ^ (3e16 : ℝ) by rw [← Real.exp_mul, one_mul]]
  payfund [Real.exp_one_lt_three]

theorem near_ramp (hi : i ≤ p.modules) {x} (h : m.ramp i x ≤ topFee p) :
    |x| ≤ p.κ ^ (0.9826 : ℝ) := by
  rw [ramp, Real.exp_neg] at h
  have he := Real.exp_le_exp.mpr ((div_le_iff₀ (by payfund [])).mpr
    ((m.accrued_le hi).trans m.N_hi))
  payfund [h, he, big_const p]

theorem unsaturated (hi : i ≤ p.modules) {x} (hx : m.tag i x < m.owed i) :
    |x| ≤ p.κ ^ (0.9826 : ℝ) := by
  have h := ((min_lt_iff.mp hx).resolve_left (lt_irrefl _)).le.trans
    (sub_le_self _ (m.accrued_nonneg i))
  exact m.near_ramp hi (h.trans (by payfund []))

theorem ampFloor (j) (hi : i ≤ p.modules) (x) :
    2 * m.orderFee j (x / 2) ≤ m.ampFee j i x :=
  le_add_of_nonneg_right ((m.tag_ok hi).nonneg _)

theorem ampSolo (j) (hi : i ≤ p.modules) : Solo p (m.ampFee j i) where
  toTariff := (((m.orderFee_ok j).scale (by norm_num : (0 : ℝ) ≤ 2)).plus
    (m.tag_ok hi)).comp (fun x => x / 2) (fun _ _ => add_div ..)
  core x hx :=
    (add_le_add
      (mul_le_mul_of_nonneg_left (m.tiny_orderFee j (by payfund [hx])) (by norm_num))
      (min_le_of_right_le (m.tiny_ramp _ (by payfund [hx])))).trans (by norm_num)
  focus x hx := by
    have h := (mul_le_mul_of_nonneg_left (m.of_foot j (x / 2)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      ((m.ampFloor j hi x).trans hx)
    rw [foot_half] at h
    payfund [h]

theorem cap_hi (i) : m.cap i ≤ topFee p := sub_le_self _ (m.accrued_nonneg i)

theorem cap_lo (hi : i ≤ p.modules) : p.tierBudget 154000 ≤ m.cap i := by
  rw [cap, le_sub_iff_add_le]
  payfund [m.accrued_le hi]

/-- Drop each module. If on the ramp before the step and the new tag
is at least β, just the decrease in slope pays for the gain. -/
theorem amp_step (j) (hi : i < p.modules) (x) :
    m.ampFee j (i + 1) x ≤ m.ampFee j i x - m.gain ∨
    m.ampFee j (i + 1) x ≤ 2 * β p := by
  unfold ampFee
  rw [add_sub_assoc, add_le_add_iff_left]
  rcases (show m.tag i (x / 2) ≤ m.owed i from min_le_left ..).eq_or_lt with h | h
  · left
    rw [h, ← owed_succ]
    exact min_le_left ..
  rcases le_total (m.tag (i + 1) (x / 2)) (β p) with hlo | hhi
  · right
    have hs := m.unsaturated hi.le h
    have ht := m.tiny_orderFee j (hs.trans (by payfund []))
    linarith only [ht, hlo, β_lo p]
  left
  have hl : m.tag i (x / 2) = m.ramp i (x / 2) :=
    (min_choice ..).resolve_left h.ne
  have hb : 0 < β p := by payfund []
  rw [hl, ramp_step, le_sub_iff_add_le]
  set T := m.tag (i + 1) (x / 2)
  calc
    _ = m.gain / β p * β p + 1 * T := by rw [one_mul, div_mul_cancel₀ _ hb.ne', add_comm]
    _ ≤ _ := by
      refine (add_le_add_left (mul_le_mul_of_nonneg_left hhi (div_nonneg m.gain_nonneg hb.le))
        _).trans ?_
      rw [← add_mul]
      exact mul_le_mul (Real.add_one_le_exp _) (min_le_right ..)
        (hb.le.trans hhi) (Real.exp_pos _).le

end Mint

/-! ## Main invariant fees and book -/

/-- Budget, increasing by a fixed cash factor per module, not
charging the amplification. -/
def funds (p : TierBudgets) (i : ℕ) :=
  p.tierBudget 159999 ^ i * p.b ^ (-225 : ℝ)

theorem funds_lo (p : TierBudgets) (i) : p.b ^ (-225 : ℝ) ≤ funds p i :=
  le_mul_of_one_le_left (by payfund []) (one_le_pow₀ (by payfund []))

theorem funds_step (p : TierBudgets) (i) : funds p (i + 1) = p.tierBudget 159999 * funds p i := by
  rw [funds, pow_succ', mul_assoc, funds]

theorem funds_hi {i} (hi : i ≤ p.modules) : funds p i ≤ p.b ^ (-226 : ℝ) := by
  have hu := (pow_le_pow_right₀ (by payfund []) hi).trans Tuned.modules_fee
  unfold funds
  payfund [hu]

theorem node_carrier (p : TierBudgets) (j k) : Node (carrier p j k) := by
  obtain ⟨n, hn⟩ := carrier_lattice p j k
  refine ⟨16 * n, ?_⟩
  rw [hn]
  push_cast
  unfold step; ring

namespace Mint
variable (m : Mint p)

def outFee (x) := 2⁻¹ * m.orderFee p.rounds x

/-- Round invariant: plateau price with frugal cap; switch to full after scrub. -/
def head (j) := ticket p (twin (m.orderFee j)) (limit p j)

/-- Amplifier price after i modules. -/
def amp (j i) := ticket p (twin (m.ampFee j i)) (m.cap i)

def exit := ticket p (twin m.outFee) (limit p p.rounds / 2)

def book : SpectralBudget p where
  head := m.head
  amplify := m.amp
  budget _ := funds p
  exit := m.exit

variable {i j : ℕ}

theorem head_valid (hj : j ≤ p.rounds) :
    Valid p (m.head j) (twin (m.orderFee j)) (limit p j) :=
  (m.orderSolo j).both.pass (by payfund [limit_lo p j]) (by payfund [limit_hi hj])

theorem amp_valid (j) (hi : i ≤ p.modules) :
    Valid p (m.amp j i) (twin (m.ampFee j i)) (m.cap i) :=
  (m.ampSolo j hi).both.pass (by payfund [m.cap_lo hi]) (m.cap_hi i)

theorem open_book : Opening p m.Λ (m.head 0) := by
  have h := m.head_valid (Nat.zero_le _)
  refine ⟨h.toNice, h.twin_width (fun _ hx =>
    (m.tiny_orderFee _ hx).trans (by norm_num)), ?_, ?_⟩
  · have he : limit p 0 = 200 * β p := by rw [limit, plateau, pow_zero]; ring
    rw [h.ceiling, he, exp_β_scale]
  intro k hk
  have hx := node_carrier p 0 k
  rw [← exp_β_scale, Real.exp_le_exp]
  refine (h.upper (grid_x hx)).trans (max_le ?_ ?_)
  · simpa using m.carrier_fee (Nat.zero_le _) hk
  · simp [(m.orderFee_ok _).zero]
    payfund []

/-! ## Sieve to locate frequencies -/

theorem order_near {m : Mint p} {j} {x} (h : m.orderFee j x < 150 * β p) :
    ∃ k ∈ m.Λ, |x - carrier p j k| ≤ 2 * band p j := by
  apply small_order
  rw [← mul_lt_mul_iff_right₀ (by payfund [] : 0 < 100 * β p)]
  linarith only [h, m.of_order j x, β_lo p]

theorem head_sieve (hj : j ≤ p.rounds) {X z} (hz : m.book.HeadAt j X z) :
    Sieve p .x X z.m (OnCarrier p m.Λ j) (p.b ^ 10) := by
  have hc : 150 * β p ≤ limit p j := by linarith only [limit_lo p j, β_lo p]
  refine (m.head_valid hj).sieve (hz false) hc ?_ (by payfund []) (by payfund [])
  intro k hl
  obtain ⟨l, hl, hk⟩ := order_near (max_lt_iff.mp hl).1
  exact ⟨l, hl, by payfund [hk, band_hi hj]⟩

theorem amp_sieve (hj : j < p.rounds) (hi : i ≤ p.modules)
    {X z} (hz : m.book.AmpAt j i X z) :
    Sieve p .x X z.m (OnCarrier p m.Λ (j + 1)) (p.b ^ 10) := by
  unfold SpectralBudget.AmpAt at hz
  split at hz
  · exact m.head_sieve hj hz
  change ∀ k, Bound (m.amp j i) .x X (z.get k) (funds p i) at hz
  have hc : 300 * β p ≤ m.cap i := by payfund [m.cap_lo hi]
  refine (m.amp_valid j hi).sieve (hz false) hc ?_
    (by payfund [funds_hi hi]) (by payfund [funds_hi hi])
  intro k hl
  have hd : m.orderFee j (k 0 / 2) < 150 * β p := by
    linarith only [(m.ampFloor j hi _).trans_lt (max_lt_iff.mp hl).1]
  obtain ⟨l, hl, hk⟩ := order_near hd
  refine ⟨l, hl, ?_⟩
  rw [carrier_step, error_double]
  payfund [hk, band_hi hj.le]

/-- Away from the center the tag enforces small error
even relative to the nominal signal level. -/
theorem amp_leak (j) (hi : i ≤ p.modules) {X f}
    (hf : Bound (m.amp j i) .x X f (p.E ^ (-0.5 : ℝ))) :
    Sieve p .x X f (fun k => |k 0| ≤ narrow p) (m.s.level i * p.b ^ 10) := by
  have hc : m.owed i ≤ m.cap i := sub_le_sub_right (by payfund []) _
  rw [m.level_eq]
  refine (m.amp_valid j hi).sieve hf hc ?_ (by payfund []) ?_
  · intro k hl
    have ht : m.tag i (k 0 / 2) ≤ m.ampFee j i (k 0) :=
      le_add_of_nonneg_left (mul_nonneg (by norm_num) ((m.orderFee_ok _).nonneg _))
    payfund [m.unsaturated hi (ht.trans_lt (max_lt_iff.mp hl).1)]
  · rw [Real.exp_neg]; payfund []

/-! ## Amplification and transition to the next head -/

theorem amp_drop (j) (hi : i < p.modules) :
    Drop (m.amp j (i + 1)) (m.amp j i) .x m.gain (2 * β p) := by
  refine (m.amp_valid j hi.le).drop (m.amp_valid j hi) (m.ampSolo j hi).toTariff ?_
    (m.amp_step j hi)
  rw [cap, cap, accrued_succ, sub_add_eq_sub_sub]

theorem head_drop (hj : j < p.rounds) :
    Drop (m.head (j + 1)) (m.amp j p.modules) .x (180 * β p) (100.5 * β p) := by
  refine (m.amp_valid j le_rfl).drop (m.head_valid hj) (m.orderFee_ok _) ?_ ?_
  · rw [le_sub_iff_add_le]
    payfund [limit_hi (show j + 1 ≤ p.rounds from hj), m.cap_lo le_rfl]
  exact fun x => (m.reset hj x).imp_left fun a =>
    a.trans (sub_le_sub_right (m.ampFloor j le_rfl _) _)

theorem cap_reserve (j) (hi : i ≤ p.modules) :
    p.bond 154000 ≤ exp (m.amp j i).cap := by
  rw [p.bond_eq, (m.amp_valid j hi).ceiling, Real.exp_le_exp]
  exact m.cap_lo hi

theorem to_amp (hb : Beam p 1) (j) (hi : i < p.modules) {X} {f : R3 → R3}
    (hf : ∀ a ∈ disk 6, Bound (m.amp j i) .x (X + Mark.x.embed a) f
      (p.tierBudget 159000 * m.s.A * funds p i))
    (hc : ∀ a ∈ disk 6, ‖f (X + Mark.x.embed a)‖ ≤ p.D ^ (-0.08 : ℝ)) :
    Bound (m.amp j (i + 1)) .x X f (funds p (i + 1)) := by
  refine (pare hb (m.amp_valid j hi.le).toLeanFee (m.amp_drop j hi) hf hc ?_).mono ?_
  · payfund [m.cap_reserve j hi.le, funds_hi hi.le]
  · rw [Real.exp_neg, funds_step]
    payfund [funds_lo p i]

theorem to_head (hb : Beam p 1) (hj : j < p.rounds) {X} {f : R3 → R3}
    (hf : ∀ a ∈ disk 6, Bound (m.amp j p.modules) .x (X + Mark.x.embed a) f
      (funds p p.modules))
    (hc : ∀ a ∈ disk 6, ‖f (X + Mark.x.embed a)‖ ≤ p.D ^ (-0.08 : ℝ)) :
    Bound (m.head (j + 1)) .x X f (p.b ^ (-101 : ℝ)) := by
  refine (pare hb (m.amp_valid j le_rfl).toLeanFee (m.head_drop hj) hf hc ?_).mono ?_
  · payfund [m.cap_reserve j le_rfl, funds_hi (p := p) le_rfl]
  · rw [Real.exp_neg]; payfund [funds_hi (p := p) le_rfl]

end Mint

/-! ## Heat

Linear rates for x and y, respectively. -/

def red (p : TierBudgets) (x : ℝ) := (p.tierBudget 190010)⁻¹ * |x|
def blue (p : TierBudgets) (x : ℝ) := (p.κ ^ (0.98205 : ℝ))⁻¹ * |x|

def redW (p : TierBudgets) := ticket p (twin (red p)) (topFee p)
def blueW (p : TierBudgets) := ticket p (twin (blue p)) (topFee p)

theorem redSolo (p : TierBudgets) : Solo p (red p) where
  toTariff := Tariff.absVal.scale (by payfund [])
  core x hx := by unfold red; payfund [hx]
  focus x hx := by unfold red at hx; payfund [hx]

theorem blueSolo (p : TierBudgets) : Solo p (blue p) where
  toTariff := Tariff.absVal.scale (by payfund [])
  core x hx := by unfold blue; payfund [hx]
  focus x hx := by unfold blue at hx; payfund [hx]

theorem red_valid (p : TierBudgets) : Valid p (redW p) (twin (red p)) (topFee p) :=
  (redSolo p).both.full

theorem blue_valid (p : TierBudgets) : Valid p (blueW p) (twin (blue p)) (topFee p) :=
  (blueSolo p).both.full

theorem red_width (p : TierBudgets) : Allows (redW p) (p.tierBudget 159995 * p.scrubK) :=
  (red_valid p).twin_width (fun x hx => by unfold red; payfund [hx])

theorem blue_width (p : TierBudgets) : Allows (blueW p) (p.tierBudget 159995 * p.scrubB) :=
  (blue_valid p).twin_width (fun x hx => by unfold blue; payfund [hx])

theorem red_low {x} (h : red p x ≤ topFee p) : |x| ≤ p.tierBudget 191000 := by
  unfold red at h; payfund [h]

theorem blue_low {x} (h : blue p x ≤ topFee p) : |x| ≤ p.κ ^ (0.9821 : ℝ) := by
  unfold blue at h; payfund [h]

/-! ## Exit (slide) drop -/

namespace Mint
variable (m : Mint p)

theorem outSolo : Solo p m.outFee where
  toTariff := (m.orderFee_ok _).scale (by norm_num)
  core x hx := by
    unfold outFee
    linarith only [(m.orderSolo p.rounds).core x hx]
  focus x hx := by
    unfold outFee at hx
    exact (m.focus_orderFee p.rounds (by payfund [hx])).trans (by payfund [])

theorem exit_valid :
    Valid p m.exit (twin m.outFee) (limit p p.rounds / 2) :=
  m.outSolo.both.pass (by payfund [limit_final (p := p)])
    (by payfund [limit_hi (p := p) le_rfl])

theorem exit_cheaper : Cheaper m.exit (m.head p.rounds) 1 := by
  have ho (x) : m.outFee x ≤ m.orderFee p.rounds x :=
    mul_le_of_le_one_left ((m.orderFee_ok _).nonneg x) (by norm_num)
  exact (m.head_valid le_rfl).saves m.exit_valid
    (half_le_self (by payfund [limit_final (p := p)])) (fun k => max_le_max (ho _) (ho _))

theorem final_credit : p.bond 150000 ≤ exp (m.head p.rounds).cap := by
  rw [p.bond_eq, (m.head_valid le_rfl).ceiling]
  exact Real.exp_le_exp.mpr limit_final

theorem exit_drop :
    Drop m.exit (m.head p.rounds) .x (log (p.V ^ 10)) (log (p.V ^ 10)) := by
  refine (m.head_valid le_rfl).drop m.exit_valid m.outSolo.toTariff ?_ ?_
  · have hl : log (p.V ^ 10) ≤ p.tierBudget 0 := by
      rw [← Real.exp_le_exp, Real.exp_log (by payfund []), ← p.bond_eq]
      payfund []
    have ht : 2 * p.tierBudget 0 ≤ limit p p.rounds := by payfund [limit_final (p := p)]
    linarith only [hl, ht]
  intro x
  unfold outFee
  exact (le_total _ _).imp_left fun h => by linarith only [h]

end Mint

/-! ## Payment at release

For low cost on both axes: narrow (in-plot) vertical frequency plus
a word of horizontal carriers. Pay using `ReleasePrice`. -/

theorem node_close (x : ℝ) : ∃ y, Node y ∧ |y - x| ≤ 2 := by
  have h : 0 < step := by unfold step; positivity
  have hu : step ≤ 2 := by unfold step; linarith only [Real.pi_le_four]
  obtain ⟨n, ⟨lo, hi⟩, _⟩ := existsUnique_sub_zsmul_mem_Ico h x 0
  refine ⟨n • step, ⟨n, by rw [zsmul_eq_mul, mul_comm]⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg lo]
  exact hi.le.trans (by rwa [zero_add])

namespace Mint

theorem node_center (m : Mint p) (j l) : Node (m.center j l) := by
  induction l with
  | nil => simpa [center] using Node.zero
  | cons k l ih => simpa [center] using (node_carrier p j k).add ih

variable {m : Mint p}

private theorem paidNear (hw : ReleasePrice p m.Λ w) {x y}
    (hx : OnGrid x) (hy : OnGrid y) (hd : ‖x - y‖ ≤ narrow p) :
    w.cost x ≤ w.cost y + 1 := by
  have he : w.cost (x - y) ≤ 1 := by
    obtain ⟨i, hi⟩ := hx.sub hy
    rw [hi] at hd ⊢
    exact hw.allows i hd
  exact (w.tariff.bump x y).trans (add_le_add_right he _)

private theorem paidOne (hw : ReleasePrice p m.Λ w) {k} (hk : k ∈ m.Λ) :
    w.cost (carrier p p.rounds k • unitVec 0) ≤ β p := by
  obtain ⟨y, hy, hd⟩ := node_close k
  refine (paidNear hw (grid_x (node_carrier ..)) (grid_x hy) ?_).trans ?_
  · rw [← sub_smul, norm_smul, norm_unitVec, mul_one]
    have he := abs_sub_le (carrier p p.rounds k) k y
    rw [abs_sub_comm k y] at he
    payfund [he, hd, Tuned.off (p := p) k]
  · obtain ⟨i, hi⟩ := grid_x hy
    have h1 := hw.cost k hk i (by rwa [← hi, ← sub_smul, norm_smul, norm_unitVec, mul_one])
    rw [hi, ← Real.exp_le_exp, Real.exp_add]
    payfund [h1, Real.exp_one_lt_three]

private theorem paidWord (hw : ReleasePrice p m.Λ w) (l) :
    w.cost (m.center p.rounds l • unitVec 0) ≤ β p * l.length := by
  induction l with
  | nil => simp [center, w.cost_zero]
  | cons k l ih =>
    simp only [center, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_smul]
    exact ((w.cost_add ..).trans (add_le_add (paidOne hw k.property) ih)).trans_eq (by ring)

private theorem paidLow (hw : ReleasePrice p m.Λ w) {k} (hk : OnGrid k)
    (hx : m.outFee (k 0) ≤ p.tierBudget 149900) (hy : blue p (k 1) ≤ topFee p) :
    w.cost k ≤ m.outFee (k 0) + 2 * β p := by
  let d := m.order p.rounds (k 0)
  have hd : 0 ≤ d := (m.order_ok _).nonneg _
  have hf : (50 * β p) * d ≤ m.outFee (k 0) := by
    unfold outFee
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (m.of_order ..) (by norm_num))
    unfold d; ring
  have hdp : d + 1 ≤ plateau p.rounds := by
    unfold plateau
    payfund [hd, hf.trans hx, Tuned.rounds_base (p := p)]
  obtain ⟨l, hl, he⟩ := find_word (m := m) (show d < d + 1 by simp) hdp
  refine (paidNear hw hk (grid_x (m.node_center p.rounds l)) ?_).trans ?_
  · refine (norm_box (r := p.κ ^ (0.9832 : ℝ)) ?_ ?_).trans (by payfund [])
    · simp
      payfund [he, hd, hdp.trans (plateau_hi (p := p) le_rfl), band_hi (p := p) le_rfl]
    · simp; payfund [blue_low hy]
  · have hc := paidWord hw l
    have hl' := mul_le_mul_of_nonneg_left hl.le (by payfund [] : 0 ≤ β p)
    linarith only [hc, hl', hf, β_lo p, mul_nonneg (by payfund [] : 0 ≤ β p) hd]

private theorem paid (hw : ReleasePrice p m.Λ w) {k} (hk : OnGrid k) :
    w.cost k ≤ m.exit.cost (ray .x k) + 2 * β p ∨
    w.cost k ≤ (blueW p).cost (ray .y k) + 2 * β p := by
  rw [m.exit_valid.charge _ (grid_ray hk .x), (blue_valid p).charge _ (grid_ray hk .y),
    twin_x m.outSolo.toTariff, twin_y (blueSolo p).toTariff]
  have hc := (w.cost_le k).trans hw.cap
  have hx : p.tierBudget 149900 ≤ limit p p.rounds / 2 := by payfund [limit_final (p := p)]
  rcases le_total (p.tierBudget 149900) (m.outFee (k 0)) with hi | hi
  · exact .inl (le_add_of_le_of_nonneg (hc.trans (le_min hx hi)) (by payfund []))
  rw [min_eq_right (hi.trans hx)]
  rcases le_total (topFee p) (blue p (k 1)) with hy | hy
  · right; rw [min_eq_left hy]; payfund [hc]
  exact .inl (paidLow hw hk hi hy)

theorem account (m : Mint p) (hb : Beam p 1) : Account m.Λ m.book where
  opening := m.open_book
  head_sieve := m.head_sieve
  amp_sieve := m.amp_sieve
  final_nice := (m.head_valid le_rfl).toNice
  exit_nice := m.exit_valid.toNice
  exit_cheaper := m.exit_cheaper
  exit_tiny hf ht := by
    have hx (a) (ha : a ∈ disk 6) : |a 0| ≤ 100 :=
      (coord a 0).trans ((mem_disk.mp ha).trans (by norm_num))
    refine (pare hb (m.head_valid le_rfl).toLeanFee m.exit_drop
      (fun a ha => hf _ (hx a ha)) (fun a ha => ht _ (hx a ha)) ?_).mono ?_
    · payfund [m.final_credit]
    · rw [Real.exp_neg, Real.exp_log (by payfund [])]; payfund []
  pay {X w} hw {f} hx hy := by
    let A := p.b ^ (-200 : ℝ)
    have hs : Source p .x X f m.exit A :=
      ⟨m.exit_valid.lamp m.outSolo _, hx⟩
    have ht : Source p .y X f (blueW p) A :=
      ⟨(blue_valid p).lamp (blueSolo p) _, fun Y hY =>
        (hy Y hY _ (blue_valid p).toNice (blue_width p)).mono (by unfold A; payfund [])⟩
    refine (blend hb (by payfund [] : 0 ≤ 2 * β p) (.split hs ht ?_ ?_) ?_).mono ?_
    · rw [m.exit_valid.ceiling]; payfund [hw.cap, limit_final (p := p)]
    · rw [(blue_valid p).ceiling]; payfund [hw.cap]
    · intro k hk
      rcases paid hw hk with h | h
      · exact ⟨_, _, hs, h⟩
      · exact ⟨_, _, ht, h⟩
    · unfold A; payfund []

end Mint

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
