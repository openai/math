module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Nozzle
public import OAI.NumberTheory.Langlands.Separation.Words

/-!
# Fitting finite nozzle tests onto common slots

For a fixed finite set of nozzles, choose a common time mesh, say
with denominator m. Write as n the numerator on this mesh. At each
index, slots have a common length L (bits); one slot per mesh step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Filter Separation
open scoped NNRat

variable {I : Type} {c : Clock I}

structure Snow (c : Clock I) where
  i : I
  m : ℕ
  L : ℕ
  N : ℕ

namespace Snow

variable (s : Snow c)

/-- Time a fits n slots. -/
structure Slot (a : ℚ≥0) (n : ℕ) : Prop where
  count : (n : ℝ) = s.m * (a : ℝ)
  size : Nonempty (Words s.L n ≃ (c.binary a).idx s.i)

structure Socket (q : Nozzle c) (n k : ℕ) : Prop where
  left : s.Slot q.a n
  right : s.Slot q.b k
  result : s.Slot (q.a+q.b) (n+k)
  energy : (source c q.a q.b).energy s.i = (c.binary (q.a+q.b)).energy s.i
  bound : n+k ≤ s.N

def Fits (S : Finset (Nozzle c)) : Prop :=
  ∀ q ∈ S, ∃ n k, s.Socket q n k

variable {s} {a : ℚ≥0} {n n' : ℕ}

theorem Slot.unique (h : s.Slot a n) (k : s.Slot a n') : n = n' :=
  Nat.cast_injective (h.count.trans k.count.symm)

def Slot.decode (h : s.Slot a n) : Words s.L n ≃ (c.binary a).idx s.i :=
  h.size.some

variable (c)

def length (m : ℕ) (i : I) : ℕ := (c.n i)^2 / m

theorem length_top {m : ℕ} (h : 0 < m) :
    Tendsto (length c m) c.U.f atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [tendsto_atTop.mp c.top (n*m)] with i hi
  exact (Nat.le_div_iff_mul_le h).mpr (hi.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

private theorem slot {m N : ℕ} (h : 0 < m) (e : (n : ℝ) = m * (a : ℝ)) :
    ∀ᶠ i in c.U.f, (mk (c := c) i m (length c m i) N).Slot a n := by
  filter_upwards [c.eventually_bits a, c.dvd m h] with i bits hi
  have cnt : n * length c m i = c.bits a i := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, e, mul_comm (m:ℝ), mul_assoc, ← Nat.cast_mul, length,
      Nat.mul_div_cancel' (dvd_pow hi (by decide)), Nat.cast_pow, bits]
  refine ⟨e,Finite.card_eq.mp ?_⟩
  change Nat.card (Words (length c m i) n) = Nat.card (Bits (c.bits a i))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_words, card_bits, cnt]

variable {c}

theorem assemble (S : Finset (Nozzle c)) :
    ∃ m N, 0 < m ∧ ∀ᶠ i in c.U.f, (mk i m (length c m i) N).Fits S := by
  let d (q : Nozzle c) := q.a.den * q.b.den
  let m := ∏ q ∈ S, d q
  have p : 0 < m := Finset.prod_pos fun q _ => Nat.mul_pos q.a.den_pos q.b.den_pos
  let count (a : ℚ≥0) := (m / a.den) * a.num
  have r (a : ℚ≥0) (dvd : a.den ∣ m) : (count a : ℝ) = m * (a : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_div_charZero dvd, NNRat.cast_def]
    ring
  let need (q : Nozzle c) := count q.a + count q.b
  let N := S.sup need
  refine ⟨m,N,p,?_⟩
  unfold Fits
  rw [eventually_all_finset]
  intro q hq
  have both := Finset.dvd_prod_of_mem d hq
  have u := r q.a ((dvd_mul_right ..).trans both)
  have v := r q.b ((dvd_mul_left ..).trans both)
  have w : (need q : ℝ) = m * ((q.a + q.b : ℚ≥0) : ℝ) := by rw [Nat.cast_add, u, v,
    NNRat.cast_add, mul_add]
  filter_upwards [slot c (N := N) p u, slot c (N := N) p v, slot c (N := N) p w,
    (c.same_binary_add q.a q.b).matches'] with i h k e eq
  exact ⟨_,_,h,k,e,eq,Finset.le_sup (f := need) hq⟩

variable {q : Nozzle c} {k : ℕ}

/-- Identification from words to paired bit strings. -/
def Socket.sourceDecode (w : s.Socket q n k) : Words s.L (n+k) ≃ (source c q.a q.b).idx s.i :=
  (wordsAdd ..).trans (w.left.decode.prodCongr w.right.decode)

/-- The wire gate expressed on words. -/
def Socket.target (w : s.Socket q n k) :
    MatIso (Words s.L (n+k)) (Words s.L (n+k)) :=
  (q.tip.gate s.i w.energy).pull w.sourceDecode w.result.decode

variable (s)

private theorem request (q : Nozzle c) :
    ∃ f : ∀ n, MatIso (Words s.L n) (Words s.L n),
      ∀ {n k} (w : s.Socket q n k), f (n+k) = w.target := by
  by_cases p : ∃ n k, s.Socket q n k
  · obtain ⟨n,k,w⟩ := p
    refine ⟨Function.update (fun _ => .refl _) (n+k) w.target, ?_⟩
    intro u v z
    obtain rfl := z.left.unique w.left
    obtain rfl := z.right.unique w.right
    rw [Function.update_self]
  · exact ⟨fun _ => .refl _, fun w => (p ⟨_,_,w⟩).elim⟩

theorem requests (S : Finset (Nozzle c)) :
    ∃ f : ∀ n, Finset (MatIso (Words s.L n) (Words s.L n)),
      (∀ n, (f n).card ≤ S.card) ∧
      ∀ q ∈ S, ∀ {n k} (w : s.Socket q n k), w.target ∈ f (n+k) := by
  classical
  choose g h using s.request
  exact ⟨fun n => S.image (fun q => g q n), fun _ => Finset.card_image_le,
    fun q hq _ _ w => Finset.mem_image.mpr ⟨q,hq,h q w⟩⟩

end Snow
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
