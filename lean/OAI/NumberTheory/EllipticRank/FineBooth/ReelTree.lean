module

public import OAI.NumberTheory.RankCircuits.Igneous.Numbers
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth ScaleSeq

private abbrev Reel (n b : ℕ) := Fin (n+1) → Fin (n+1) × Fin b

private def turn {A : Type} {n b : ℕ} (push : ℕ → ℕ → Fin b → A → A)
    (root : A) (w : Reel n b) (j : ℕ) : A :=
  if h : j < n then
    let t := w ⟨j, by omega⟩
    if hj : j < t.1 then push t.1 j t.2 (turn push root w t.1)
    else root
  else root
termination_by n - j
decreasing_by simp only [t] at hj; omega

private theorem later {A : Type} {n b : ℕ} (push : ℕ → ℕ → Fin b → A → A)
    (root : A) (w v : Reel n b) (j : ℕ) (e : ∀ l : Fin (n+1), j ≤ l → w l = v l) :
    turn push root w j = turn push root v j := by
  conv_lhs => rw [turn]
  conv_rhs => rw [turn]
  by_cases h : j < n
  · simp only [dite_eq_left h, e ⟨j,by omega⟩ le_rfl]
    split
    · next h' =>
      rw [later push root w v _ (fun l hl => e l (h'.le.trans hl))]
    · rfl
  · simp [h]
termination_by n - j
decreasing_by omega

abbrev Negative (n b : ℕˢ) := HFin (n+1) ⟶ᵢ (HFin (n+1) ×ᵢ HFin b)

/-- Given transitions from time `i` to time `j < i`, branching b per target time,
a test-tree: at each time ≤ n decode from n+1 letters. All
children of decoded states also have a decode. -/
theorem tree {A : Obj.{0}} {n b : ℕˢ}
    (push : ℕˢ ⟶ᵢ (ℕˢ ⟶ᵢ (HFin b ⟶ᵢ (A ⟶ᵢ A)))) (root : A) :
    ∃ dec : Negative n b ⟶ᵢ (ℕˢ ⟶ᵢ A), (∀ w, dec w n = root) ∧
      ∀ w i j a, j < i → i ≤ n → ∃ v, dec v j = push i j a (dec w i) := by
  standardize
  refine ⟨turn push root,fun w => by rw [turn,dite_eq_right (lt_irrefl _)],?_⟩
  intro w i j a hj hi
  let J : Fin (n+1) := ⟨j,by omega⟩
  let v := Function.update w J (⟨i,by omega⟩,a)
  refine ⟨v,?_⟩
  have e : v J = (⟨i,by omega⟩,a) := Function.update_self ..
  rw [turn,dite_eq_left (hj.trans_le hi)]
  simp only
  rw [e]
  simp only [dite_eq_left hj]
  rw [later push root v w i (fun l hl => Function.update_of_ne
    (fun (eq : l = J) => hj.not_ge (eq ▸ hl : i ≤ J)) _ _)]

theorem negative_nonempty {n b} (p : 0 < b) : Nonempty (Negative n b) := by
  obtain ⟨w,_⟩ : ∃ _ : Negative n b, True := by
    standardize with p; exact ⟨fun _ => (0,⟨0,p⟩),trivial⟩
  exact ⟨w⟩

theorem negative_testable {n : ℕˢ} (h : (n:ℝˢ) = U^3072) :
    Testable (Negative n UN) := by
  let b := UN
  have c : (hcard (Negative n b) : ℝˢ) ≤ hexp (((n:ℝˢ)+1)*((n+1)*b)) := by
    standardize
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_mul]
    rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by norm_cast, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  have d : hexp (((n:ℝˢ)+1)*((n+1)*b)) ≤ expU 6200 := by
    have t : ((n:ℝˢ)+1)*((n+1)*b) ≤ U^(6200+1) := by
      simp only [b,Nat.reduceAdd]
      trop only [h, UN_cast]
    unfold expU
    standardize with t; exact Real.exp_le_exp.mpr t
  rw [testable_iff_card]
  change (hcard (Negative n b) : ℝˢ) ≼ₐ[horizonH] 1
  trop only [c.trans d]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
