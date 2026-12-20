module

public import OAI.NumberTheory.BSD.C05.QEmb.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.QIso

open Matrix

variable {ι κ σ : Type*} [Finite ι] [Finite κ]

open Classical in
def upper (T : Matrix ι κ ℚ) : QIso (ι ⊕ κ) (ι ⊕ κ) where
  mat := fromBlocks 1 T 0 1
  card := ⟨.refl _⟩
  indep := by
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    apply QEmb.indep_of_left (L := fromBlocks 1 (-T) 0 1)
    simp [fromBlocks_multiply]

lemma mat_upper [DecidableEq ι] [DecidableEq κ] (T : Matrix ι κ ℚ) :
    (upper T).mat = fromBlocks 1 T 0 1 := by
  dsimp only [upper]
  congr <;> exact Subsingleton.elim ..

lemma upper_symm (T : Matrix ι κ ℚ) : (upper T).symm = upper (-T) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  apply symm_eq
  exact QIso.ext (by simp [mat_comp, mat_upper, id_toQEmb, QEmb.mat_id,
    fromBlocks_multiply])

lemma upper_left (T : Matrix ι κ ℚ) :
    (upper T).left = .pad .inl := by
  classical
  ext (_|_) <;> simp [QEmb.mat_left_apply, mat_upper, Matrix.one_apply, QEmb.mat_pad_apply]

def lower (T : Matrix κ ι ℚ) : QIso (ι ⊕ κ) (ι ⊕ κ) := (upper (-Tᵀ)).dual

lemma mat_lower [DecidableEq ι] [DecidableEq κ] (T : Matrix κ ι ℚ) :
    (lower T).mat = fromBlocks 1 0 T 1 := by
  simp [lower, mat_dual, upper_symm, mat_upper, fromBlocks_transpose]

lemma lower_symm (T : Matrix κ ι ℚ) : (lower T).symm = lower (-T) := by
  simp [lower, upper_symm]

lemma lower_dual (T : Matrix κ ι ℚ) : (lower T).dual = upper (-Tᵀ) := dual_dual _

lemma upper_dual (T : Matrix ι κ ℚ) : (upper T).dual = lower (-Tᵀ) := by simp [lower]

lemma symm_left_eq [Finite σ] (g : QIso (ι ⊕ κ) (ι ⊕ σ)) (h : g.left = .pad .inl) :
    g.symm.left = .pad .inl := by
  rw [QEmb.left, ← h, ← QEmb.comp_left, ← comp_toQEmb, symm_comp, id_toQEmb,
    QEmb.left, QEmb.id_comp]

lemma toBlocks₁₁_of_left {K : Type*} [Field K] [CharZero K] [DecidableEq ι]
    (g : QIso (ι ⊕ κ) (ι ⊕ σ)) (h : g.left = .pad .inl) :
    (g.M K).toBlocks₁₁ = 1 := by
  classical
  ext i j
  change g.M K (.inl i) (.inl j) = _
  rw [← QEmb.M_left_apply, h, QEmb.M_pad_apply]
  simp [Matrix.one_apply]

lemma blocks_dual_of_left [Finite σ] {K : Type*} [Field K] [CharZero K] [DecidableEq ι]
    (g : QIso (ι ⊕ κ) (ι ⊕ σ)) (h : g.left = .pad .inl) :
    (g.dual.M K).toBlocks₁₁ = 1 ∧ (g.dual.M K).toBlocks₁₂ = 0 := by
  classical
  constructor
  · ext i j
    change g.symm.M K (.inl j) (.inl i) = _
    rw [← QEmb.M_left_apply, symm_left_eq g h, QEmb.M_pad_apply]
    simp [Matrix.one_apply, eq_comm]
  · ext i j
    change g.symm.M K (.inr j) (.inl i) = _
    rw [← QEmb.M_left_apply, symm_left_eq g h, QEmb.M_pad_apply]
    simp

section

variable [Nonempty κ]

omit [Nonempty κ] in
private lemma lower_comp_top (g : QIso (Unit ⊕ ι) (Unit ⊕ κ)) (T : Matrix κ Unit ℚ) :
    ((lower T).comp g).mat (.inl ()) (.inl ()) = g.mat (.inl ()) (.inl ()) := by
  classical
  cases nonempty_fintype κ
  simp [mat_comp, mat_lower, Matrix.mul_apply, Fintype.sum_sum_type]

omit [Nonempty κ] in
private lemma lower_comp_bot (g : QIso (Unit ⊕ ι) (Unit ⊕ κ)) (T : Matrix κ Unit ℚ) (j : κ) :
    ((lower T).comp g).mat (.inr j) (.inl ()) =
      T j () * g.mat (.inl ()) (.inl ()) + g.mat (.inr j) (.inl ()) := by
  classical
  cases nonempty_fintype κ
  simp [mat_comp, mat_lower, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

lemma by_left_stabilizers
    (P : QIso (Unit ⊕ ι) (Unit ⊕ κ) → Prop)
    (base : ∀ g, g.left = .pad .inl → P g)
    (step : ∀ (h : QIso (Unit ⊕ κ) (Unit ⊕ κ)),
      h.left = .pad .inl ∨ h.dual.left = .pad .inl →
      ∀ g, P g → P (h.comp g))
    (g : QIso (Unit ⊕ ι) (Unit ⊕ κ)) : P g := by
  classical
  cases nonempty_fintype κ
  have undo (g') (T : Matrix κ Unit ℚ) (h : P ((lower T).comp g')) : P g' := by
    simpa [← comp_assoc] using step (lower T).symm
      (.inr (by rw [lower_symm, lower_dual, upper_left])) _ h

  have h1 (g' : QIso (Unit ⊕ ι) (Unit ⊕ κ))
      (he : g'.mat (.inl ()) (.inl ()) = 1) : P g' := by
    apply undo _ (.of fun j _ => -g'.mat (.inr j) (.inl ()))
    apply base
    ext (⟨⟨⟩⟩|_) ⟨⟩ <;>
      simp [QEmb.mat_left_apply, lower_comp_top, lower_comp_bot, he, QEmb.mat_pad_apply]
  have h2 (g' : QIso (Unit ⊕ ι) (Unit ⊕ κ)) (j : κ)
      (hj : g'.mat (.inr j) (.inl ()) ≠ 0) : P g' := by
    let c := (1 - g'.mat (.inl ()) (.inl ())) / g'.mat (.inr j) (.inl ())
    let T : Matrix Unit κ ℚ := .of fun _ k => if j = k then c else 0
    have hp : P ((upper T).comp g') := by
      apply h1
      simp [mat_comp, mat_upper, Matrix.mul_apply, Fintype.sum_sum_type, T, c,
        div_mul_cancel₀ _ hj]
    simpa [← comp_assoc] using step (upper T).symm
      (.inl (by rw [upper_symm, upper_left])) _ hp
  by_cases hx : ∃ j, g.mat (.inr j) (.inl ()) ≠ 0
  · exact h2 g hx.choose hx.choose_spec
  push Not at hx
  have hn : g.mat (.inl ()) (.inl ()) ≠ 0 := by
    intro hz
    apply g.indep.ne_zero (.inl ())
    ext (⟨⟨⟩⟩|_)
    · exact hz
    · exact hx _
  apply undo _ (.of fun _ _ => 1)
  exact h2 _ (Classical.arbitrary _) (by simp [lower_comp_bot, hx, hn])

end

end OAI.NumberTheory.BSD.QIso
