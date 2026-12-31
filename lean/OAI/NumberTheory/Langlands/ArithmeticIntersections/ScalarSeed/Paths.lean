module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Equalize

/-!
# A flag from weighted paths

Manuscript's path construction inside the interval of large exchange displacement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Finset Real bipro

variable {I Γ : Type} [Fintype I] [DecidableEq I] [Fintype Γ] {c : Γ → ℕ}
    (hs : Sparse c) (w : Γ → Matrix I I ℚ)

def step (n : ℕ) (rec : ∀ k : ℕ, k < n → Finset (Matrix I I ℚ)) (g : Γ) :
    Finset (Matrix I I ℚ) :=
  if h : c g ≤ n then
    (rec (n-c g) (by have := hs.1 g; omega)).image (w g * ·)
  else ∅

def ball (n : ℕ) : Finset (Matrix I I ℚ) :=
  insert 1 (univ.biUnion (step hs w n (fun k _ => ball k)))

private theorem ball_mem (n : ℕ) (z : Matrix I I ℚ) :
    z ∈ ball hs w n ↔ z = 1 ∨ ∃ g : Γ, c g ≤ n ∧ ∃ x ∈ ball hs w (n-c g), w g * x = z := by
  rw [ball, mem_insert, mem_biUnion]
  simp only [mem_univ, true_and]
  apply or_congr Iff.rfl
  apply exists_congr
  intro g
  by_cases h : c g ≤ n <;> simp [step, h]

private theorem grow : Monotone (ball hs w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hnm z hz
    rw [ball_mem] at hz ⊢
    rcases hz with e|⟨g,hg,x,hx,e⟩
    · exact Or.inl e
    have lt : n - c g < n := by have := hs.1 g; omega
    exact Or.inr ⟨g,hg.trans hnm,x,ih _ lt (Nat.sub_le_sub_right hnm _) hx,e⟩

theorem ball_card (n : ℕ) : (ball hs w n).card ≤ 2 * exp (2 * n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let s := step hs w n (fun k _ => ball hs w k)
    have b (g : Γ) : (s g).card ≤ 2 * exp (2 * n) * exp (-2 * c g) := by
      dsimp [s,step]
      split
      next h =>
        rw [mul_assoc, ← exp_add, show 2 * (n:ℝ) + -2 * c g = 2 * (↑(n-c g) : ℝ) by
          rw [Nat.cast_sub h]; ring]
        refine le_trans ?_ (ih (n-c g) (by have := hs.1 g; omega))
        exact_mod_cast card_image_le
      next => rw [card_empty, Nat.cast_zero]; positivity
    rw [ball]
    have h : (insert 1 (univ.biUnion s)).card ≤ (∑ g, (s g).card) + 1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (card_biUnion_le ..) _)
    refine le_trans (Nat.cast_le (α := ℝ) |>.mpr h) ?_
    push_cast
    refine le_trans (add_le_add_left (sum_le_sum fun g _ => b g) 1) ?_
    rw [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ exp (2 * n) by positivity),
      one_le_exp (show 0 ≤ 2 * (n : ℝ) by positivity)]

variable {C : Ac} [Abel C] [Measured C] [QLinear C] {P : C} [Nonempty I]

theorem paths {L V : Sb (copies I P)} (pos : 0 < len C P)
    (motion : ∀ R, L ≤ R → R ≤ V → ample R)
    (m r : ℕ) (hr : r = (m+1)/2)
    (move : ∀ z ∈ ball hs w r, (scalar P z).Sends L V) :
    ∃ (Q : C) (G : NFlag m (Sb (copies I Q))), Good c w G := by
  let cut n := (ball hs w n).sup (fun z => (scalar P z).push L)
  have mo : Monotone cut := fun _ _ h => sup_mono (grow hs w h)
  let F : NFlag r (Sb (copies I P)) := {
    ge := fun i => if i=0 then ⊤ else if i ≤ r then cut (r-i) else ⊥
    at_zero := by simp
    at_end := by simp
    anti := by
      intro i j h
      dsimp
      split_ifs <;> first | omega | exact mo (Nat.sub_le_sub_left h _) | simp }
  apply equalize hr F pos
  · intro g i
    rw [Mor.sends_iff_pull]
    by_cases hi : i = 0
    · simp [hi]
    have hgi : i + c g ≠ 0 := by omega
    by_cases hj : i + c g ≤ r
    · simp only [F, hj, show i≤r by omega, hi, hgi, ↓reduceIte]
      apply Finset.sup_le
      intro z hz
      rw [← Mor.push_le_iff, ← Mor.seq_push, ← scalar_mul]
      apply le_sup (f := fun z => (scalar P z).push L)
      rw [ball_mem]
      exact Or.inr ⟨g,by omega,z, by rwa [Nat.sub_sub],rfl⟩
    · rw [F.ge_eq_bot (by omega : r < i + c g)]
      exact bot_le
  · intro k hk
    rw [show F.ge (k+1) = cut (r-(k+1)) by simp [F, Nat.succ_le_of_lt hk]]
    apply motion
    · have : (scalar P (1 : Matrix I I ℚ)).push L ≤ cut (r-(k+1)) := by
        exact le_sup (f := fun z => (scalar P z).push L) ((ball_mem ..).mpr (Or.inl rfl))
      rwa [scalar_one, Mor.aid_push] at this
    · refine le_trans (mo (Nat.sub_le _ _)) ?_
      exact Finset.sup_le fun z hz => Mor.sends_iff_push.mp (move z hz)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
