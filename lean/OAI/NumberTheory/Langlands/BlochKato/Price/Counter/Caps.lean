module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Spend
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Root
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Menu

/-!
# Growth of spending rates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable {C : Room k (p : Set I)} {W : Wallet C.toPre} {t : Test k I}

lemma relative_spend (C : Room k (p : Set I)) (t : Test k I) :
    relative C t = spend C (Wallet.all _) t := by
  funext n
  ext r
  constructor
  · rintro ⟨x, y, hxy, hy, rfl⟩
    refine ⟨C.toPre.bill x, C.toPre.bill y, trivial, trivial,
      (match_bill _ ..).mpr hxy, ?_, ?_⟩
    · simpa only [value, Charge.ofBill_bill] using hy
    · simp only [value, Charge.ofBill_bill, Room.h]
  · rintro ⟨x, y, -, -, hxy, hy, rfl⟩
    obtain ⟨x, rfl⟩ := C.toPre.bill_surjective x
    obtain ⟨y, rfl⟩ := C.toPre.bill_surjective y
    simp only [value, Charge.ofBill_bill] at hy ⊢
    exact ⟨x, y, (match_bill _ ..).mp hxy, hy, rfl⟩

lemma floor_iff (d : ℝ) : Floor C W t d ↔
    ∀ n, 0 < n → ∀ r ∈ spend C W t n, d ^ n ≤ r := by
  constructor
  · rintro h n _ _ ⟨x, y, hx, hy, hxy, pos, rfl⟩
    exact (le_div_iff₀ pos).mpr (h n x y hx hy hxy)
  · intro h n x y hx hy hxy
    rcases (Nat.zero_le n).eq_or_lt with e | hn
    · subst n
      rw [pow_zero, one_mul]
      exact C.charge.ofBill_mono ((match_zero _ ..).mp hxy)
    rcases (C.charge.ofBill_nn y).eq_or_lt with e | pos
    · change 0 = value C y at e
      rw [← e, mul_zero]
      exact C.charge.ofBill_nn _
    exact (le_div_iff₀ pos).mp (h n hn _ ⟨x, y, hx, hy, hxy, pos, rfl⟩)

lemma spend_nn {n r} (hr : r ∈ spend C W t n) : 0 ≤ r := by
  obtain ⟨x, y, -, -, -, pos, rfl⟩ := hr
  exact div_nonneg (C.charge.ofBill_nn _) pos.le

lemma spend_mul {m n r s} (hr : r ∈ spend C W t m) (hs : s ∈ spend C W t n) :
    r * s ∈ spend C W t (m+n) := by
  obtain ⟨x, y, hx, hy, hxy, py, rfl⟩ := hr
  obtain ⟨z, w, hz, hw, hzw, pw, rfl⟩ := hs
  refine ⟨_, _, W.times hx hz, W.times hy hw, hxy.times hzw, ?_, ?_⟩
  · rw [map_mul]
    exact mul_pos py pw
  · rw [map_mul, map_mul, div_mul_div_comm]

lemma rate_le {n r} (hr : r ∈ spend C W t n) :
    rate (spend C W t) n ≤ r :=
  csInf_le ⟨0, fun _ => spend_nn⟩ hr

def OpenCounter (C : Room k (p : Set I)) (W : Wallet C.toPre) (t : Test k I) :=
  (spend C W t 1).Nonempty

variable (op : OpenCounter C W t)

namespace OpenCounter
include op

lemma available (n) : (spend C W t n).Nonempty := by
  induction n with
  | zero =>
    refine ⟨_, 1, 1, W.one, W.one, (match_zero _ ..).mpr le_rfl, ?_, rfl⟩
    rw [map_one]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨_, hr⟩ := ih
    obtain ⟨_, hs⟩ := op
    exact ⟨_, spend_mul hr hs⟩

lemma nn (n) : 0 ≤ rate (spend C W t) n :=
  le_csInf (op.available n) (fun _ => spend_nn)

lemma geometric : Geometric (rate (spend C W t)) := by
  refine ⟨fun n _ => op.nn n, fun m n _ _ => ?_⟩
  refine le_cost_scale (op.available m) (op.nn n) (fun r hr => ?_)
  rw [mul_comm]
  refine le_cost_scale (op.available n) (spend_nn hr) (fun s hs => ?_)
  rw [mul_comm]
  exact rate_le (spend_mul hr hs)

lemma bound (n) (hn : 0 < n) : ∀ r ∈ spend C W t n, cap (spend C W t) ^ n ≤ r :=
  fun _ hr => (op.geometric.pow_le n hn).trans (rate_le hr)

lemma guar : Floor C W t (cap (spend C W t)) :=
  (floor_iff _).mpr op.bound

lemma le {d} (hd : Floor C W t d) : d ≤ cap (spend C W t) := by
  rcases le_total d 0 with h | h
  · exact h.trans op.geometric.nonneg
  · exact op.geometric.le_growth h fun n hn =>
      le_csInf (op.available n) ((floor_iff _).mp hd n hn)

lemma rates {w d} (pos : 0 < d) (hd : Floor C W t d)
    (z : w = 0 → d ∈ spend C W t 1) :
    Rates (spend C W t) w := by
  have le := op.le hd
  refine ⟨fun n _ => op.available n, pos.trans_le le, op.bound,
    op.geometric.limits, fun h => ?_⟩
  have rev := op.bound 1 one_pos d (z h)
  rw [pow_one] at rev
  rw [rev.antisymm le]
  exact z h

end OpenCounter

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
