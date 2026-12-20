module
public import OAI.NumberTheory.HeckeWeil.Flats.Paid
public import OAI.NumberTheory.HeckeWeil.T.Core

/-!
# Conversions between bits and nats
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

variable {k : ℕ}
variable {X : Type} [Finite X]

/-- nats = bits times log 2. -/
def bit (x : ℝ) : WithBot ℝ := ↑(x * Real.log 2)

lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

@[simp] lemma bit_le_bit {x y} : bit x ≤ bit y ↔ x ≤ y := by
  simp [bit, logTwo]

lemma bit_zero : bit 0 = 0 := by simp [bit]

lemma bit_add (x y) : bit (x + y) = bit x + bit y := by
  rw [bit, add_mul, WithBot.coe_add]; rfl

lemma bit_mul (x y) : bit (x * y) = scaleBot x (bit y) := by
  rw [bit, mul_assoc]; rfl

lemma bit_sum {I} [Fintype I] (f : I → ℝ) : bit (∑ i, f i) = ∑ i, bit (f i) := by
  simp [bit, Finset.sum_mul]

lemma clog {n : ℕ} : Real.log n ≤ Nat.clog 2 n * Real.log 2 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n

variable {K : Type} [Field K] {C : Tariff K}
variable (P : Price (Point k) C)

lemma wire (p q : Point k) [Nonempty X] :
    P.book.vval (joint p q X) 1 = ↑((dist p q + C.c) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  have e : joint p q X = ghzView {p, q} X := by
    ext; simp [joint, ghzView]; grind
  rw [e, (P.split (Finset.insert_nonempty ..)).ghz P.rules, Width.pair]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

lemma wire_le (p q : Point k) (hc : C.c = 0) :
    P.book.vval (joint p q X) 1 ≤ bit (dist p q * Nat.clog 2 (Nat.card X)) := by
  cases isEmpty_or_nonempty X
  · rw [Subsingleton.elim (1 : X → K) 0, P.rules.vval_zero]; exact bot_le
  · rw [wire, bit, hc, add_zero, mul_assoc, WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_left clog dist_nonneg

lemma pi_one {I} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (U : ∀ i, View (Point k) (A i)) :
    P.book.vval (View.pi U) 1 = ∑ i, P.book.vval (U i) 1 := by
  rw [← P.rules.vval_pi U]; congr 1; ext; simp

lemma sum_le {I : Type} [Fintype I] {L : Layout (Point k) X} {s : Finset (Point k)}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {w} (hw : C.pad s ≤ w) (T : I → X → K) {a} (h : ∀ i, P.val L (T i) ≤ bit a) :
    P.val L (∑ i, T i) ≤ bit (a + w * Nat.clog 2 (Nat.card I)) := by
  have hf := (P.fold hs).mono hw
  refine (hf.crude.bound hL T h).trans ?_
  rw [bit_add]
  refine add_le_add le_rfl ?_
  rw [bit, WithBot.coe_le_coe, mul_assoc]
  exact mul_le_mul_of_nonneg_left clog hf.nonneg

lemma add_le {L : Layout (Point k) X} {s : Finset (Point k)}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {w} (hw : C.pad s ≤ w) {T U : X → K} {a}
    (h : P.val L T ≤ bit a) (j : P.val L U ≤ bit a) :
    P.val L (T + U) ≤ bit (a + w) := by
  have H := sum_le P hs hL hw (fun b : Bool => if b then T else U) (a := a)
    (by intro; split <;> assumption)
  simpa [Nat.card_eq_fintype_card, show Nat.clog 2 2 = 1 by decide] using H

lemma width_ball {s : Finset (Point k)} {p : Point k} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ q ∈ s, dist q p ≤ r) :
    width s ≤ 2 * k * r := by
  rw [← Width.isometry (isometry_add_right (-p))]
  simpa [Point] using Width.ball (s := s.image (· + -p)) hr
    (by
      intro _ hx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      simpa [dist_eq_norm_sub, sub_eq_add_neg] using h x hx')

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
