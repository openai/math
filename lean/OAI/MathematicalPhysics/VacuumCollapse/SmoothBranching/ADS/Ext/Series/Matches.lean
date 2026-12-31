module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Series evaluation with prices

A quantitative relation for transporting algebraic computations
between formal series and physical fields. In ADS bchirp/breact we
want e.g. the evaluated Einstein density to match the physical Einstein
density, though the degree cutoff breaks exact multiplicativity of
evaluation. When we have positive prices per degree, products still
match up to a small tail error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable {σ A : Type} [Finite σ] [Prices A]

/-- The formal field `f` and physical field `x` match through degree `d`
for price slope `c` and reserve `r`, up to a `fee` (subtracted from all price
bounds). In uses of multiplicativity we take `c` and `r` nonnegative. -/
structure Matches [AddCommGroup A] (d : ℕ) (c r fee : ℝ)
    (f : Series σ A) (x : A) : Prop where
  head : Price (-fee) (f 0)
  tail : ∀ {n : MI σ}, n ≠ 0 → n.size ≤ d → Price (c * n.size + r - fee) (f n)
  err : Price (c * (d + 1) + r - fee) (eval d f - x)

namespace Matches
open scoped RealArith

variable {d : ℕ} {c r s t : ℝ} {f g : Series σ A} {x y : A}

section Add

variable [AddCommGroup A]

theorem reprice (h : Matches d c r s f x) {r' : ℝ}
    (head : Price (-t) (f 0)) (reserve : r' - t ≤ r - s) :
    Matches d c r' t f x where
  head := head
  tail hn hd := (h.tail hn hd).mono (by rarith [reserve])
  err := h.err.mono (by rarith [reserve])

theorem mono (h : Matches d c r s f x) (hst : s ≤ t) : Matches d c r t f x :=
  h.reprice (h.head.mono (neg_le_neg hst)) (by rarith [hst])

theorem reserve (h : Matches d c r s f x) {r' : ℝ} (hr : r' ≤ r) :
    Matches d c r' s f x :=
  h.reprice h.head (by rarith [hr])

theorem coeff (h : Matches d c r s f x) (hr : 0 ≤ r) {n : MI σ} (hd : n.size ≤ d) :
    Price (c * n.size - s) (f n) := by
  by_cases hn : n = 0
  · simpa [hn] using h.head
  exact (h.tail hn hd).mono (by rarith [hr])

theorem congr (h : Matches d c r s f x) (ha : Agree {n | n.size ≤ d} g f) :
    Matches d c r s g x := by
  have he : eval d g = eval d f :=
    Finset.sum_congr rfl fun _ hn => ha (MI.mem_cap.mp hn)
  refine ⟨?_, ?_, he.symm ▸ h.err⟩
  · rw [ha (MI.down_size d).zero]; exact h.head
  · intro n hn hd
    rw [ha hd]; exact h.tail hn hd

variable [PriceGroup A]

theorem shift (h : Matches d c r s f x)
    (e : Price (c * (d + 1) + r - s) (x - y)) :
    Matches d c r s f y :=
  ⟨h.head, h.tail, h.err.sub_trans e⟩

theorem price_eval (h : Matches d c r s f x) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Price (-s) (eval d f) :=
  Price.sum fun n hn => (h.coeff hr (MI.mem_cap.mp hn)).mono
    (by rarith [hc * (Nat.cast_nonneg (α := ℝ) n.size)])

theorem price (h : Matches d c r s f x) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Price (-s) x := by
  have e : -s ≤ c * (d + 1) + r - s := by
    rarith [hc * (Nat.cast_nonneg (α := ℝ) d), hc, hr]
  simpa only [sub_sub_cancel] using (h.price_eval hc hr).sub (h.err.mono e)

theorem evaluated (head : Price (-s) (f 0))
    (tail : ∀ {n : MI σ}, n ≠ 0 → n.size ≤ d → Price (c * n.size + r - s) (f n)) :
    Matches d c r s f (eval d f) :=
  ⟨head, tail, by rw [sub_self]; exact Price.zero⟩

theorem zero : Matches d c r s (0 : Series σ A) 0 :=
  ⟨Price.zero, fun _ _ => Price.zero, by rw [eval_zero, sub_self]; exact Price.zero⟩

theorem add (h : Matches d c r s f x) (h' : Matches d c r s g y) :
    Matches d c r s (f + g) (x + y) where
  head := h.head.add h'.head
  tail hn hd := (h.tail hn hd).add (h'.tail hn hd)
  err := by
    rw [eval_add, add_sub_add_comm]
    exact h.err.add h'.err

theorem neg (h : Matches d c r s f x) : Matches d c r s (-f) (-x) where
  head := h.head.neg
  tail hn hd := (h.tail hn hd).neg
  err := by
    rw [eval_neg, neg_sub_neg]
    exact h.err.sub_symm

theorem sub (h : Matches d c r s f x) (h' : Matches d c r s g y) :
    Matches d c r s (f - g) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem through (h : Matches d c r s f x) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ d) :
    Matches k c r s f x := by
  refine ⟨h.head, fun hn hnk => h.tail hn (hnk.trans hk), ?_⟩
  have old : Price (c * (k + 1) + r - s) (eval d f - x) :=
    h.err.mono (by rarith [hc * (Nat.cast_le (α := ℝ) |>.mpr hk)])
  refine Price.sub_trans ?_ old
  apply Price.sub_symm
  classical
  have sub : MI.cap (σ := σ) k ⊆ MI.cap d :=
    fun _ hn => MI.mem_cap.mpr ((MI.mem_cap.mp hn).trans hk)
  rw [eval, eval, ← Finset.sum_sdiff_eq_sub sub]
  refine Price.sum fun n hn => ?_
  rw [Finset.mem_sdiff, MI.mem_cap, MI.mem_cap, not_le] at hn
  have hne : n ≠ 0 := MI.size_pos.mp ((Nat.zero_le _).trans_lt hn.2)
  have hl : (k : ℝ) + 1 ≤ n.size := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr hn.2
  exact (h.tail hne hn.1).mono (by rarith [hc * hl])

theorem delta (h : Matches d c r s f x) (hc : 0 ≤ c) :
    Price (c + r - s) (x - f 0) := by
  simpa using (h.through hc (Nat.zero_le _)).err.sub_symm

end Add

section Mul
variable [Ring A] [PriceGroup A]

theorem const (hx : Price (-s) x) : Matches d c r s (C (σ := σ) x) x where
  head := by rw [C_zero]; exact hx
  tail hn _ := by rw [C_ne x hn]; exact Price.zero
  err := by rw [eval_C, sub_self]; exact Price.zero

theorem one [PriceOne A] : Matches d c r 0 (1 : Series σ A) 1 :=
  const (x := 1) (by rw [neg_zero]; exact Price.one)

variable [PriceMul A]

omit [PriceGroup A] in
theorem mul_term (h : Matches d c r s f x) (h' : Matches d c r t g y)
    (hr : 0 ≤ r) {m n : MI σ} (hm : m.size ≤ d) (hn : n.size ≤ d)
    (hne : m + n ≠ 0) :
    Price (c * (m + n).size + r - (s + t)) (f m * g n) := by
  rw [MI.size_add, Nat.cast_add]
  by_cases em : m = 0
  · have en : n ≠ 0 := by simpa [em] using hne
    exact ((h.coeff hr hm).mul (h'.tail en hn)).mono (by rarith)
  exact ((h.tail em hm).mul (h'.coeff hr hn)).mono (by rarith)

theorem mul (h : Matches d c r s f x) (h' : Matches d c r t g y)
    (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Matches d c r (s + t) (f * g) (x * y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_apply_zero]
    exact (h.head.mul h'.head).mono (by rarith)
  · intro n hn hd
    rw [mul_apply]
    refine Price.sum fun k hk => ?_
    have h₁ := (MI.size_mono (MI.fst_le hk)).trans hd
    have h₂ := (MI.size_mono (MI.snd_le hk)).trans hd
    rw [← MI.mem_split.mp hk] at hn ⊢
    exact h.mul_term h' hr h₁ h₂ hn
  · apply Price.sub_trans (b := eval d f * eval d g)
    · apply Price.sub_symm
      rw [← eval_mul, add_sub_cancel_left]
      refine Price.sum fun k hk => ?_
      obtain ⟨h₁,h₂,h₃⟩ := mem_tail.mp hk
      have hne := MI.size_pos.mp ((Nat.zero_le _).trans_lt h₃)
      have hl : (d : ℝ) + 1 ≤ (k.1 + k.2).size := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr h₃
      exact (h.mul_term h' hr h₁ h₂ hne).mono (by rarith [hc * hl])
    · apply Price.sub_trans (b := x * eval d g)
      · rw [← sub_mul]
        exact (h.err.mul (h'.price_eval hc hr)).mono (by rarith)
      · rw [← mul_sub]
        exact ((h.price hc hr).mul h'.err).mono (by rarith)

theorem mul_zero_fee (h : Matches d c r 0 f x) (h' : Matches d c r 0 g y)
    (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Matches d c r 0 (f * g) (x * y) := by
  simpa only [add_zero] using h.mul h' hc hr

end Mul

section Map
variable [AddCommGroup A] {B : Type} [Prices B] [AddCommGroup B]

theorem map_hom (h : Matches d c r s f x) (φ : A →+ B) (loss : ℝ)
    (hp : ∀ {p a}, Price p a → Price (p - loss) (φ a)) :
    Matches d c r (s + loss) (f.map φ) (φ x) where
  head := (hp h.head).mono (by rarith)
  tail hn hd := (hp (h.tail hn hd)).mono (by rarith)
  err := by
    rw [eval_map, ← map_sub]
    exact (hp h.err).mono (by rarith)

theorem map_hom_exact (h : Matches d c r s f x) (φ : A →+ B)
    (hp : ∀ {p a}, Price p a → Price p (φ a)) :
    Matches d c r s (f.map φ) (φ x) where
  head := hp h.head
  tail hn hd := hp (h.tail hn hd)
  err := by rw [eval_map, ← map_sub]; exact hp h.err

theorem sum [PriceGroup A] {ι : Type*} {S : Finset ι} {F : ι → Series σ A} {X : ι → A}
    (h : ∀ i ∈ S, Matches d c r s (F i) (X i)) :
    Matches d c r s (∑ i ∈ S, F i) (∑ i ∈ S, X i) where
  head := by rw [sum_apply]; exact Price.sum fun i hi => (h i hi).head
  tail hn hd := by rw [sum_apply]; exact Price.sum fun i hi => (h i hi).tail hn hd
  err := by
    rw [eval_sum, ← Finset.sum_sub_distrib]
    exact Price.sum fun i hi => (h i hi).err

end Map

/-! ### Normalized units -/

section Units
variable [CommRing A] [PriceGroup A] [PriceMul A] [PriceOne A]

theorem inv1_iter (h : Matches d c r 0 f x) (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    Matches d c r 0 (inv1It k f) (inv1It k x) := by
  induction k with
  | zero => rw [inv1It_zero, inv1It_zero]; exact .one
  | succ k ih =>
    rw [inv1It_succ, inv1It_succ]
    exact .sub .one (h.mul_zero_fee ih hc hr)

theorem inv1 (h : Matches d c r 0 f x) (hc : 0 ≤ c) (hr : 0 ≤ r) (hf : f 0 = 0)
    (hy : (1 + x) * y = 1) (hpy : Price 0 y) :
    Matches d c r 0 (inv1 f) y := by
  have it := (h.inv1_iter hc hr d).congr (inv1It_agree hf d).symm
  apply it.shift
  have err := ((one.add h).mul_zero_fee it hc hr).err
  rw [mul_inv1 hf, eval_one] at err
  have e := err.sub_symm.mul hpy
  rw [add_zero, sub_mul, mul_right_comm, hy, one_mul, one_mul] at e
  exact e

omit [PriceOne A] in
theorem sqrt1_tail (h : Matches d c r 0 f x) (hhalf : Matches d c r 0 g y)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    Matches d c r 0 (sqrt1Tail k g f) (sqrt1Tail k y x) := by
  induction k with
  | zero => rw [sqrt1Tail_zero, sqrt1Tail_zero]; exact .zero
  | succ k ih =>
    rw [sqrt1Tail_succ, sqrt1Tail_succ]
    exact hhalf.mul_zero_fee (h.sub (ih.mul_zero_fee ih hc hr)) hc hr

theorem sqrt1_iter (h : Matches d c r 0 f x) (hhalf : Matches d c r 0 g y)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    Matches d c r 0 (sqrt1It k g f) (sqrt1It k y x) :=
  .add .one (h.sqrt1_tail hhalf hc hr k)

theorem sqrt1 (h : Matches d c r 0 f x) {half : A} (hhalf : Matches d c r 0 g half)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hf : f 0 = 0) (h2 : half + half = 1)
    (hy : y * y = 1 + x) (hpy : Price (c + r) (y - 1)) :
    Matches d c r 0 (sqrt1 g f) y := by
  apply ((h.sqrt1_iter hhalf hc hr d).congr (sqrt1It_agree g hf d).symm).shift
  let u := y - 1
  have ey : y = 1 + u := (add_sub_cancel _ _).symm
  have fp : u = half * (x - u * u) := by
    rw [ey, mul_add, mul_one, add_mul, one_mul, add_assoc, ← add_assoc u] at hy
    rw [← add_left_cancel hy, add_sub_cancel_right, mul_add, ← add_mul, h2, one_mul]
  suffices key : ∀ k : ℕ, Price (c * (k + 1) + r) (u - sqrt1Tail k half x) by
    rw [ey, sqrt1It, add_sub_add_left_eq_sub, sub_zero]
    exact (key d).sub_symm
  intro k
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_add, mul_one, sqrt1Tail_zero, sub_zero] using hpy
  | succ k ih =>
    have hp := (h.sqrt1_tail hhalf hc hr k).delta hc
    rw [sqrt1Tail_apply_zero g hf, sub_zero, sub_zero] at hp
    have both := hp.add (show Price (c + r) u from hpy)
    rw [sqrt1Tail_succ, fp, ← mul_sub, sub_sub_sub_cancel_left]
    have prod := both.mul ih.sub_symm
    rw [← mul_self_sub_mul_self] at prod
    rw [Nat.cast_succ]
    exact ((hhalf.price hc hr).mul prod).mono (by rarith [hr])

end Units
end Matches

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series
