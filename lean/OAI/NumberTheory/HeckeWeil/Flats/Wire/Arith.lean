module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Nat

/-!
# More circuit arithmetic

In particular quadratic bound via long multiplication / division, only linear
overhead for summing, and Fin operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

variable {σ α : Type} {D : Deck σ} {x y : σ → ℕ} {k l n : ℕ}

namespace Cost
variable [Finite σ]

/-- Scan prefixes of x, computing f for each. -/
lemma bitloop [Bus α] (x : σ → ℕ) (f : σ → ℕ → α)
    (start : Cost D (fun s => f s 0) k)
    (step : ∀ i : ℕ, Cost (D.add (fun s => f s (x s / 2 ^ i / 2)))
      (fun s => f s (x s / 2 ^ i)) l) :
    Cost D (fun s => f s (x s)) (k + span x * l) := by
  have h : ∀ j i : ℕ, span x ≤ j + i →
      Cost D (fun s => f s (x s / 2 ^ i)) (k + j * l) := by
    intro j; induction j with
    | zero =>
      intro i h
      rw [zero_mul, add_zero]
      exact start.congr (fun s => by rw [Nat.div_eq_of_lt (by oom [span_lt x s])])
    | succ j ih =>
      intro i hi
      rw [Nat.succ_mul, ← add_assoc]
      have h := ih (i + 1) (by omega)
      simp only [pow_succ, ← Nat.div_div_eq_div_mul] at h
      exact h.bind (step i)
  simpa using h (span x) 0 (by omega)

omit [Finite σ] in
private lemma mul_rec (a b : ℕ) :
    2 ^ 1 * (a / 2 * b) + (if a.testBit 0 then b else 0) = a * b := by
  conv => rhs; rw [ALU.recLow a]
  unfold ALU.low
  cases a.testBit 0 <;> simp only [Nat.bit] <;> simp <;> ring

@[wire_rule] lemma mulNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s * y s)
      (k + l + span x * (shield 2048 * (1 + span x + span y))) := by
  apply hx.bind₂ hy
  rw [← zero_add (span x * _)]
  refine bitloop x (fun s a => a * y s) (by simp only [zero_mul]; wire; oom) ?_
  intro i
  refine Cost.congr ?_ (fun s => mul_rec ..)
  wire; oom

private lemma div_rec (a b : ℕ) :
    (let z := (a / 2 / b, a / 2 % b)
     let r := Nat.bit (a.testBit 0) z.2
     let c := decide (0 < b ∧ b ≤ r)
     (Nat.bit c z.1, if c then r - b else r)) = (a / b, a % b) := by
  let q := a / 2 / b
  let r := Nat.bit (a.testBit 0) (a / 2 % b)
  have he : a = r + b * (2 * q) := by
    have h := ALU.recLow a
    have g := Nat.div_add_mod (a / 2) b
    unfold q r
    rw [mul_left_comm]
    simp only [Nat.bit, ALU.low] at h ⊢
    revert h; cases a.testBit 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  let c := decide (0 < b ∧ b ≤ r)
  change (Nat.bit c q, if c then r - b else r) = _
  conv => rhs; rw [he]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [q, c]
  rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left]
  have hr : r < 2 * b := by
    have := Nat.mod_lt (a / 2) hb
    unfold r
    cases a.testBit 0 <;> simp [Nat.bit] <;> omega
  rcases lt_or_ge r b with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp [c, h.not_ge, Nat.bit]
  · rw [show r / b = 1 from Nat.div_eq_of_lt_le (k := 1)
      (by simpa using h) (by simpa [mul_comm] using hr),
      Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp [c, h, hb, Nat.bit, add_comm]

@[oom_hint] lemma bit_le (b : Bool) (x : ℕ) : Nat.bit b x ≤ 2 * x + 1 := by
  cases b <;> simp [Nat.bit]

lemma qrNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => (x s / y s, x s % y s))
      (k + l + span x * (shield 65536 * (1 + span x + span y))) := by
  apply hx.bind₂ hy
  rw [← zero_add (span x * _)]
  refine bitloop x (fun s a => (a / y s, a % y s))
    (by simp only [Nat.zero_div, Nat.zero_mod]; wire; oom) ?_
  intro i
  refine Cost.congr ?_ (fun s => div_rec ..)
  wire; oom

@[wire_rule] lemma divNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s / y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  (qrNat hx hy).fst

@[wire_rule] lemma modNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s % y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  (qrNat hx hy).snd

@[wire_rule 1] lemma testBitNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => (x s).testBit (y s))
      (k + l + shield 65536 * (1 + span x) * (1 + Nat.clog 2 (span x) + span y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s =>
    decide (∃ i : Fin (span x), i.val = y s ∧ (x s).testBit i = true)) ?_ ?_
  · wire; oom
  · intro s
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨i, h, g⟩; rwa [← h]
    intro ht
    have h : y s < span x := by
      by_contra! h
      rw [Nat.testBit_lt_two_pow (by oom [span_lt x s])] at ht
      contradiction
    exact ⟨⟨_, h⟩, rfl, ht⟩

@[wire_rule] lemma twoPowNat (hx : Cost D x k) :
    Cost D (fun s => (2 : ℕ) ^ (x s))
      (k + shield 2048 * (1 + peak x) * (1 + span x)) := by
  apply hx.bind
  let n := peak x + 1
  refine Cost.congr (x := fun s =>
    ofBits (fun i : Fin n => decide (x s = i.val))) ?_ ?_
  · wire; oom
  · intro s
    have h : x s < n := Nat.lt_succ_of_le (le_peak x s)
    have hh := ofBits_bits (2 ^ (x s)) (n := n) (by oom)
    refine Eq.trans ?_ hh
    congr 1; funext i; simp [bits, Nat.testBit_two_pow]

lemma bitwiseNat (f : Bool → Bool → Bool) (hf : f false false = false)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => Nat.bitwise f (x s) (y s))
      (k + l + max (span x) (span y)) := by
  apply hx.bind₂ hy
  let n := max (span x) (span y)
  have gf := Gates.binary f
  refine Cost.congr (x := fun s =>
    ofBits (fun i : Fin n => f ((x s).testBit i) ((y s).testBit i))) ?_ ?_
  · wire [gf]; oom
  · intro s
    have h : Nat.bitwise f (x s) (y s) < 2 ^ n :=
      Nat.bitwise_lt_two_pow (by oom [span_lt x s]) (by oom [span_lt y s])
    refine Eq.trans ?_ (ofBits_bits _ h)
    congr 1; funext i; exact (Nat.testBit_bitwise hf ..).symm

@[wire_rule] lemma andNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s &&& y s) (k + l + max (span x) (span y)) :=
  (bitwiseNat Bool.and rfl hx hy).congr (by
    intro s; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_bitwise rfl])

@[wire_rule] lemma orNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ||| y s) (k + l + max (span x) (span y)) :=
  (bitwiseNat Bool.or rfl hx hy).congr (by
    intro s; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, Nat.testBit_bitwise rfl])

@[wire_rule] lemma xorNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ^^^ y s) (k + l + max (span x) (span y)) :=
  (bitwiseNat Bool.xor rfl hx hy).congr (by
    intro s; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor, Nat.testBit_bitwise rfl])

@[wire_rule] lemma sumNat {f : σ → α → ℕ} {ks : α → ℕ}
    (t : Finset α) (h : ∀ i, Cost D (fun s => f s i) (ks i)) :
    Cost D (fun s => t.sum (f s))
      (t.sum ks + t.card * (16 * span (fun s => t.sum (f s)))) := by
  let n := span fun s => t.sum (f s)
  have lt : ∀ s, t.sum (f s) < 2 ^ n := span_lt _
  change Cost _ _ (_ + _ * (16 * n))
  clear_value n
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, add_zero]
    wire; oom
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi] at lt ⊢
    have h1 s : f s i < 2 ^ n := by have := lt s; omega
    have h2 s : t.sum (f s) < 2 ^ n := (Nat.le_add_left ..).trans_lt (lt s)
    exact (addN n h1 h2 (h i) (ih h2)).le (by
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]; oom)

end Cost

attribute [wire_rule] tally
attribute [oom_hint] Finset.card_univ

@[wire_rule] lemma Cost.clogNat [Finite σ] (hx : Cost D x k) :
    Cost D (fun s => Nat.clog 2 (x s))
      (k + shield 65536 * (1 + span x) ^ 2) := by
  apply hx.bind
  refine Cost.congr (x := fun s =>
    ∑ i : Fin (span x), if 2 ^ i.val < x s then 1 else 0) ?_ ?_
  · wire; oom
  intro s
  have hl : Nat.clog 2 (x s) ≤ span x :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (span_lt x s).le
  have g (i : ℕ) : 2 ^ i < x s ↔ i < Nat.clog 2 (x s) := by
    rw [← not_le, ← Nat.clog_le_iff_le_pow (by decide), not_le]
  simp only [g, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hl, Nat.cast_id]

namespace Gates

lemma via_fin [Bus α] (f : α → Fin n)
    (h : Gates (fun x => (f x).val) k) : Gates f k :=
  Cost.fin (fun x => (f x).isLt) h

@[wire_rule] lemma finAdd :
    Gates (fun p : Fin n × Fin n => p.1 + p.2) (shield 8192 * (1 + Nat.clog 2 n)) := by
  apply via_fin; simp only [Fin.val_add_eq_ite]; wire; oom

private lemma sub_val (a b : Fin n) :
    (a - b).val = if a.val < b.val then n - b.val + a.val else a.val - b.val := by
  split
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  · exact Fin.sub_val_of_le (by omega)

@[wire_rule] lemma finSub :
    Gates (fun p : Fin n × Fin n => p.1 - p.2) (shield 8192 * (1 + Nat.clog 2 n)) := by
  apply via_fin; simp only [sub_val]; wire; oom

@[wire_rule] lemma finMul :
    Gates (fun p : Fin n × Fin n => p.1 * p.2)
      (shield 33554432 * (1 + Nat.clog 2 n) ^ 2) := by
  apply via_fin; simp only [Fin.val_mul]; wire; oom

@[wire_rule] lemma fin_lt :
    Gates (fun p : Fin n × Fin n => p.1 < p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val < p.2.val) _
  wire; oom

@[wire_rule] lemma fin_le :
    Gates (fun p : Fin n × Fin n => p.1 ≤ p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val ≤ p.2.val) _
  wire; oom

attribute [wire_rule] Fin.cast Fin.castLE Fin.castLT Fin.castAdd Fin.castSucc
  Fin.addNat Fin.natAdd Fin.ofNat Fin.rev Fin.pred Fin.subNat

@[wire_rule] lemma finSucc :
    Gates (@Fin.succ n) (128 * (1 + Nat.clog 2 n)) := by
  apply via_fin
  change Gates (fun i : Fin n => i.val + 1) _
  wire; oom

end Gates

end OAI.NumberTheory.HeckeWeil.Flats
