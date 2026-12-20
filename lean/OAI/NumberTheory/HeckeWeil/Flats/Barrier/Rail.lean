module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Sound
public import OAI.NumberTheory.HeckeWeil.Flats.TripSpec

/-!
# Price to return rail
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {A : Type} [Finite A] {n k : ℕ}
variable (hn : Nat.card A = 2 ^ n)
local notation "X" => Tip k → A

lemma tip_card : Nat.card (Tip k) = 2 * k := by
  simp [Nat.card_eq_fintype_card, Tip]

omit [Finite A] in
include hn in
lemma grid_card : Nat.card (X) = 2 ^ (2 * k * n) := by
  rw [Nat.card_fun, tip_card, hn, ← pow_mul, mul_comm n]

lemma norm_pole (t : Tip k) : ‖pole t‖ = 1 := by
  simp [pole]
  split <;> simp

lemma dist_pole (i : Fin k) : dist (pole (false, i)) (pole (true, i)) = 2 := by
  norm_num [pole, Real.dist_eq]

/-- Tips at the poles, independent alphabet at each. -/
def deck (k : ℕ) (A : Type) : Layout (Point k) (Tip k → A) :=
  Layout.pi fun t => Layout.atom (pole t) A

lemma view : (deck k A).view = railView k A := rfl

/-- All poles together with the center. -/
def arena (k : ℕ) : Finset (Point k) := insert 0 (Finset.univ.image pole)

lemma arena_ne : (arena k).Nonempty := Finset.insert_nonempty ..

omit [Finite A] in
lemma supp : (deck k A).supp ⊆ arena k := by
  intro p hp
  by_contra h
  obtain ⟨x, y, hxy⟩ := hp
  exact hxy fun t e =>
    (h (e ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole (Finset.mem_univ t)))).elim

variable {K : Type} [Field K] {C : Tariff K}
variable (P : Price (Point k) C)

lemma pad (hc : C.c ≤ 1) : C.pad (arena k) ≤ 4 * k + 2 := by
  have card : (arena k).card ≤ 2 * k + 1 := by
    refine (Finset.card_insert_le ..).trans ?_
    exact add_le_add (Finset.card_image_le.trans (by rw [Finset.card_univ,
      ← Nat.card_eq_fintype_card, tip_card])) le_rfl
  have w := Width.ball (s := arena k) (R := 1) (by norm_num) (by
    simp only [arena, Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨_, _, rfl⟩)
    · simp
    · exact (norm_pole _).le)
  simp only [Point, finrank_euclideanSpace_fin, mul_one] at w
  unfold Tariff.pad
  have card' : ((arena k).card : ℝ) ≤ 2 * k + 1 := by exact_mod_cast card
  linarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (arena k).card)]

lemma join (hc : C.c ≤ 1) {a : ℝ} {T U : (X) → K}
    (hT : P.val (deck k A) T ≤ bit a) (hU : P.val (deck k A) U ≤ bit a) :
    P.val (deck k A) (T + U) ≤ bit (a + (4 * k + 2)) :=
  add_le _ arena_ne supp (pad hc) hT hU

include hn
lemma upper (T : (X) → K) :
    P.val (deck k A) T ≤ C.mass T + bit (2 * k * n) := by
  have h := (Change.finset_sup Finset.univ _ _ _
    (fun t _ => P.rules.change_copy 0 (pole t) (fun x : X => x t))).bound T
  have e : Finset.univ.sup (fun t => View.copy (0 : Point k) (fun x : X => x t)) =
      (Layout.atom 0 (X)).view := by
    ext a x y; by_cases h : a = 0 <;> simp [h, funext_iff]
  have e' : Finset.univ.sup (fun t => View.copy (pole t) (fun x : X => x t)) =
      (deck k A).view := by
    ext a x y; simp [deck]
  rw [e, e', P.rules.vval_view, P.rules.vval_view] at h
  refine h.trans (add_le_add (P.rules.atom_upper ..) ?_)
  rw [bit, WithBot.coe_le_coe]
  simp [norm_pole, hn, Real.log_pow, mul_assoc]

/-- A return rail is a product of diametral wires annotated by the poles. -/
lemma rail (hc : C.c = 0) (φ : ℚ →+* K) :
    P.val (deck k A) (φ ∘ returnRail) = bit (2 * k * n) := by
  have : Nonempty A := (Nat.card_pos_iff.mp (hn ▸ pow_pos (by decide : 0 < 2) n)).1
  let U (i : Fin k) := joint (pole (false, i)) (pole (true, i)) A
  let s (x : Fin k → A) (t : Tip k) := x t.2
  have e : P.book.vval (View.pi U) 1 = P.book.vval (deck k A).view (φ ∘ returnRail) := by
    refine P.rules.vval_embed s
      (fun _ _ h => funext fun i => congrFun h (false, i)) ?_ ?_ ?_
    · intro x _ y _ p; simp [deck, s, U, joint, forall_and]
    · simp [returnRail, s]
    · intro y hy
      have rel : ∀ i, y (false, i) = y (true, i) := by simpa [returnRail] using hy
      refine ⟨fun i => y (false, i), ?_⟩
      ext ⟨b, i⟩
      cases b
      · rfl
      · exact rel i
  rw [P.rules.vval_view, pi_one] at e
  exact e.symm.trans (by
    simp only [U, wire, dist_pole, hc, hn, add_zero, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, ← WithBot.coe_sum, bit, WithBot.coe_eq_coe]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
