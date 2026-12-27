module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierOps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Amounts

Natural arrays with a bound-degree d:
each entry < `b.cap d = 2^(b.H*d)`.
This is meant to be a cheap automatically-computed weight.
Operations need d ≤ 2^20 (side goal; auto `decide`, as
degrees typically closed numerical expressions). Cost tier as usual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

namespace Board
variable (b : Board)

def cap (d : ℕ) := 2^(b.H*d)
lemma cap_one : b.cap 1 = 2^b.H := by simp [cap]
lemma cap_pos (d : ℕ) : 0 < b.cap d := Nat.pow_pos (by decide)
lemma cap_mono : Monotone b.cap :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)
lemma cap_add (d e : ℕ) : b.cap (d+e) = b.cap d * b.cap e := by
  rw [cap, Nat.mul_add, pow_add]; rfl
lemma cap_gt : b.L < b.cap 1 := b.bits.trans_eq b.cap_one.symm

variable {b} {d e x y : ℕ}

lemma cap_wide (hd : d ≤ 2^20) : b.cap d ≤ b.wide := by
  apply Nat.pow_le_pow_right (by decide)
  have hd' : d ≤ b.H := hd.trans b.base
  rw [show 4 = 1+3 from rfl, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (hd'.trans (Nat.le_self_pow (by decide) _))


lemma cap_mul_lt (hx : x < b.cap d) (hy : y < b.cap e) :
    x*y < b.cap (d+e) := by rw [cap_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy

lemma cap_max_lt (hx : x < b.cap d) (hy : y < b.cap e) :
    max x y < b.cap (max d e) :=
  max_lt (hx.trans_le (b.cap_mono (le_max_left ..))) (hy.trans_le (b.cap_mono (le_max_right ..)))

lemma cap_add_lt (hx : x < b.cap d) (hy : y < b.cap e) :
    x+y < b.cap (max d e + 1) := by
  have h2 : 2 ≤ b.L := by board_size
  exact (show x+y ≤ max x y * 2 by omega).trans_lt
    (cap_mul_lt (cap_max_lt hx hy) (h2.trans_lt b.cap_gt))

lemma cap_sum_lt {I : Type} (a : I → ℕ) (ha : ∀ i, a i < b.cap d) (s : Finset I)
    (hs : s.card ≤ b.L) : ∑ i ∈ s, a i < b.cap (d+1) := by
  calc ∑ i ∈ s, a i
  _ ≤ ∑ _ ∈ s, b.cap d := Finset.sum_le_sum fun i _ => (ha i).le
  _ < b.cap (d+1) := by
    rw [Finset.sum_const]
    change s.card * _ < _
    rw [Nat.mul_comm, cap_add]
    exact Nat.mul_lt_mul_of_pos_left (hs.trans_lt b.cap_gt) (b.cap_pos d)

end Board

variable {b : Board} {Ω I J α : Type}
namespace Source

structure Amt (s : Source b Ω) (t d : ℕ) (x : Ω → I → ℕ) : Prop where
  got : s.Got t x
  bound (ω i) : x ω i < b.cap d

variable {s : Source b Ω} {t u v d e : ℕ} {x y : Ω → I → ℕ}


lemma Got.amt (hx : s.Got t x) (bnd : ∀ ω i, x ω i < b.cap d) :
    s.Amt t d x := ⟨hx, bnd⟩

lemma Got.amt1 (hx : s.Got t x) (bnd : ∀ ω i, x ω i ≤ b.L) :
    s.Amt t 1 x := hx.amt fun ω i => (bnd ω i).trans_lt b.cap_gt

lemma Reg.amt [Finite α] {a : Ω → I → α} (ha : s.Reg t a)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Amt t 1 (fun ω i => num (a ω i)) :=
  ha.got.amt1 fun _ _ => (num_lt _).le.trans sα

lemma numeral (s : Source b Ω) (n : ℕ) (hn : n ≤ b.L := by board_size) :
    s.Amt 0 1 (fun _ (_ : I) => n) :=
  (s.const _).amt1 fun _ _ => hn

namespace Amt
lemma up (hx : s.Amt t d x) (ht : t ≤ u := by tier_le) (hd : d ≤ e := by tier_le) :
    s.Amt u e x :=
  ⟨hx.got.up ht, fun ω i => (hx.bound ω i).trans_le (b.cap_mono hd)⟩

lemma cong (hx : s.Amt t d x) (h : ∀ ω i, x ω i = y ω i) : s.Amt t d y :=
  (funext fun ω => funext (h ω)) ▸ hx

lemma reindex (hx : s.Amt t d x) (f : J → I) : s.Amt t d (fun ω j => x ω (f j)) :=
  ⟨hx.got.reindex f, fun _ _ => hx.bound _ _⟩


lemma wide (hx : s.Amt t d x) (hd : d ≤ 2^20) (i : I) (ω : Ω) :
    x ω i < 2^(b.H^4) :=
  (hx.bound _ _).trans_le (Board.cap_wide hd)

variable [Finite I]

lemma gather [Finite J] (hx : s.Amt t d x) {j : Ω → J → I}
    (hj : s.Reg u j) (hd : d ≤ 2^20 := by decide) (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size) :
    s.Amt (max t u + 2) d (fun ω i => x ω (j ω i)) :=
  ⟨hx.got.gather hj (Fits.nat fun _ => hx.wide hd _ _) hJ hI, fun _ _ => hx.bound _ _⟩

section
variable (hx : s.Amt t d x) (hy : s.Amt u e y)
include hx hy

lemma add (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max t u + 2) (max d e + 1) (fun ω i => x ω i + y ω i) :=
  ⟨(hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_add (hx.wide hd i) (hy.wide he i)).reads),
   fun _ _ => Board.cap_add_lt (hx.bound _ _) (hy.bound _ _)⟩

lemma sub (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max t u + 2) d (fun ω i => x ω i - y ω i) :=
  ⟨(hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_sub (hx.wide hd i) (hy.wide he i)).reads),
   fun _ _ => (Nat.sub_le ..).trans_lt (hx.bound _ _)⟩

lemma mul (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max t u + 2) (d+e) (fun ω i => x ω i * y ω i) :=
  ⟨(hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_mul (hx.wide hd i) (hy.wide he i)).reads),
   fun _ _ => Board.cap_mul_lt (hx.bound _ _) (hy.bound _ _)⟩

lemma div (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max t u + 2) d (fun ω i => x ω i / y ω i) :=
  ⟨(hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_div (hx.wide hd i) (hy.wide he i)).reads),
   fun _ _ => (Nat.div_le_self ..).trans_lt (hx.bound _ _)⟩

lemma mod (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max t u + 2) d (fun ω i => x ω i % y ω i) :=
  ⟨(hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_mod (hx.wide hd i) (hy.wide he i)).reads),
   fun _ _ => (Nat.mod_le ..).trans_lt (hx.bound _ _)⟩

lemma le (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => decide (x ω i ≤ y ω i)) :=
  (hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_le (hx.wide hd i) (hy.wide he i)).reads)

lemma lt (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => decide (x ω i < y ω i)) :=
  (hx.got.zip hy.got).each_step (fun i =>
    (Honors.nat_lt (hx.wide hd i) (hy.wide he i)).reads)


lemma compare (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => decide (x ω i = y ω i)) :=
  hx.got.compare hy.got (fun i => Fits.nat (by
    rintro (ω|ω)
    · exact hx.wide hd i ω
    · exact hy.wide he i ω))

lemma branch {p : Ω → I → Bool} (hp : s.Got v p)
    (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max v (max t u) + 3) (max d e) (fun ω i => if p ω i then x ω i else y ω i) := by
  refine ⟨hp.select hx.got hy.got (fun i => Fits.nat (by
    rintro (ω|ω)
    · exact hx.wide hd i ω
    · exact hy.wide he i ω)), ?_⟩
  intro ω i
  exact (by split <;> simp : (if p ω i then x ω i else y ω i) ≤ max (x ω i) (y ω i)).trans_lt
    (Board.cap_max_lt (hx.bound _ _) (hy.bound _ _))

end
end Amt

lemma Got.toNat [Finite I] {p : Ω → I → Bool} (hp : s.Got t p)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (t+3) 1 (fun ω i => (p ω i).toNat) :=
  ((((s.numeral 1).branch (s.numeral 0) hp).cong
    (y := fun ω i => (p ω i).toNat) (fun ω i => by cases p ω i <;> rfl))).up


namespace Amt
variable [Fintype I]

lemma rowSum [Finite J] {z : Ω → J × I → ℕ} (hz : s.Amt t d z)
    (hd : d+1 ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size)
    (both : Nat.card (J × I) ≤ b.L := by board_size) :
    s.Amt (t+1) (d+1) (fun ω j => ∑ i, z ω (j,i)) := by
  let := Fintype.ofFinite J
  have bound (ω j) : ∑ i, z ω (j,i) < b.cap (d+1) :=
    Board.cap_sum_lt _ (fun _ => hz.bound _ _) _ (by simpa using Board.card_as_nat hI)
  refine ⟨hz.got.curry.step ?_, bound⟩
  have claim (j : J) : Reads (64*(b.H^4+1)*Fintype.card I)
      (fun ω j i => z ω (j,i)) (fun ω => ∑ i, z ω (j,i)) :=
    ((Reads.wired _ (Wired.id.app j)).trans
      (Honors.nat_sum fun ω => (bound ω j).trans_le (Board.cap_wide hd)).reads).mono (by simp)
  refine (Reads.pi_const claim).mono ?_
  rw [Nat.mul_comm _ (Fintype.card I), ← Nat.mul_assoc, ← Fintype.card_prod]
  exact b.tier_low (Board.card_as_nat both) (by board_size)

lemma sum (hx : s.Amt t d x) (hd : d+1 ≤ 2^20 := by decide) (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (t+1) (d+1) (fun ω (_ : Unit) => ∑ i, x ω i) :=
  (hx.reindex (Prod.snd (α := Unit))).rowSum hd hI


variable [LinearOrder I]

lemma «prefix» (hx : s.Amt t d x) (hd : d+1 ≤ 2^20 := by decide) (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (t+1) (d+1) (fun ω j => ∑ i with i < j, x ω i) := by
  refine ⟨hx.got.step ?_, fun ω _ => Board.cap_sum_lt _ (hx.bound ω) _
    ((Finset.card_le_univ _).trans (Board.card_as_nat hI))⟩
  refine (Honors.nat_prefix ((hx.sum hd hI).wide hd ())).reads.mono ?_
  rw [Nat.mul_comm]
  exact b.tier_low (Board.card_as_nat hI) (by board_size)

lemma segmentedView [View α] [DecidableEq α] (hx : s.Amt t d x)
    {a : Ω → I → α} (ha : s.Got u a) (w : Fits (b.H^4) (Function.uncurry a))
    (hd : d+1 ≤ 2^20 := by decide) (hI : Nat.card I ≤ b.L := by board_size) :
    s.Amt (max u t + 2) (d+1) (fun ω j => ∑ i with i < j ∧ a ω i = a ω j, x ω i) := by
  refine ⟨(ha.pair hx.got).step ?_, fun ω _ => Board.cap_sum_lt _ (hx.bound ω) _
    ((Finset.card_le_univ _).trans (Board.card_as_nat hI))⟩
  refine (Honors.segmented w ((hx.sum hd hI).wide hd ()) (Board.countBits hI)).reads.mono ?_
  rw [Nat.mul_comm]
  exact b.tier_low (Board.card_as_nat hI) (by board_size)


lemma segmented [Finite α] [DecidableEq α] (hx : s.Amt t d x)
    {a : Ω → I → α} (ha : s.Reg u a)
    (hd : d+1 ≤ 2^20 := by decide) (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Amt (max u t + 2) (d+1) (fun ω j => ∑ i with i < j ∧ a ω i = a ω j, x ω i) := by
  simpa only [num_inj.eq_iff] using
    hx.segmentedView ha.got ((Board.fits_num' sα).pull (Function.uncurry a)) hd hI
end Amt

/-! Existential test over an array. -/
lemma Got.or_rows [Finite I] [Finite J] {p : Ω → J × I → Bool}
    (hp : s.Got t p) (q : Ω → J → Bool)
    (h : ∀ ω j, q ω j = true ↔ ∃ i, p ω (j,i) = true)
    (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size)
    (both : Nat.card (J × I) ≤ b.L := by board_size) :
    s.Got (t+6) q := by
  let := Fintype.ofFinite I
  refine ((s.numeral 0).lt hp.toNat.rowSum).up.cong ?_
  intro ω
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [h, Finset.sum_pos_iff_of_nonneg]
  refine exists_congr (fun i => ?_)
  cases p ω (j,i) <;> simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
