module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Volume

/-!
Weyl operator on standard blades.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
variable {n : ℕ}

/-- Prepend slot. -/
def put (l : Letter) : Blade n →ₗ[ℂ] Blade (n+1) :=
  (LinearMap.mulLeft ℂ (slot 0 l)).comp shift.toLinearMap

lemma put_apply (l : Letter) (a : Blade n) : put l a = slot 0 l * shift a := rfl

lemma put_word (l : Letter) (w : Word n) : put l (word w) = word (cons l w) :=
  (word_cons l w).symm

@[elab_as_elim]
lemma induction_put {P : Blade (n+1) → Prop}
    (put : ∀ l a, P (put l a))
    (add : ∀ a b, P a → P b → P (a+b)) (a) : P a := by
  have hz : P 0 := by simpa using put .e 0
  rw [← sum_word a]
  apply Finset.sum_induction _ _ add hz
  intro w _
  obtain ⟨l,w,rfl⟩ := cons_exists w
  rw [← put_word, ← map_smul]
  exact put ..

def Letter.turn : Letter → Letter
  | .e => .v
  | .v => .e
  | .z => .z
  | .b => .b

def Letter.sign : Letter → ℂ
  | .v => -1
  | _ => 1

def Word.turn (w : Word n) : Word n := fun i => (w i).turn

def Word.sign (w : Word n) := ∏ i, (w i).sign

lemma turn_cons (l : Letter) (w : Word n) :
    (cons l w).turn = cons l.turn w.turn := by
  funext i
  cases i using Fin.cases <;> simp [cons, Word.turn]

lemma sign_cons (l : Letter) (w : Word n) : (cons l w).sign = l.sign * w.sign := by
  simp [Word.sign, Fin.prod_univ_succ, cons]

lemma Word.p_turn (w : Word n) : w.turn.p + w.q = n := by
  rw [Word.p, Word.q, ← Finset.sum_add_distrib]
  have h i : (w.turn i).p + (w i).q = 1 := by dsimp [turn]; cases w i <;> rfl
  simp [h]

lemma Word.q_turn (w : Word n) : w.turn.q + w.p = n := by
  rw [Word.q, Word.p, ← Finset.sum_add_distrib]
  have h i : (w.turn i).q + (w i).p = 1 := by dsimp [turn]; cases w i <;> rfl
  simp [h]

lemma Word.turn_turn (w : Word n) : w.turn.turn = w := by
  funext i; dsimp [turn]; cases w i <;> rfl

lemma Word.sign_turn (w : Word n) :
    w.sign * w.turn.sign = (-1 : ℂ)^n * (-1)^(w.p+w.q) := by
  have h i : (w i).sign * (w.turn i).sign =
      (-1 : ℂ) * (-1)^((w i).p+(w i).q) := by
    dsimp [turn]
    cases w i <;> norm_num [Letter.sign, Letter.turn, Letter.p, Letter.q]
  rw [sign, sign, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  rfl

/-- Weyl quarter-turn on exterior algebra. -/
def W : Blade n →ₗ[ℂ] Blade n :=
  (basis n).constr ℂ (fun w => w.sign • word w.turn)

lemma W_word (w : Word n) : W (word w) = w.sign • word w.turn := by
  rw [← basis_apply, W, Module.Basis.constr_basis]

lemma W_zero (a : Blade 0) : W a = a := by
  induction a using induction_word with
  | word w => rw [W_word, Subsingleton.elim w.turn w]; simp [Word.sign]
  | add _ _ ih jh => rw [map_add, ih, jh]
  | smul _ _ ih => rw [map_smul, ih]

lemma W_put (l : Letter) (a : Blade n) :
    W (put l a) = l.sign • put l.turn (W a) := by
  induction a using induction_word with
  | word w =>
    rw [put_word, W_word, turn_cons, sign_cons, W_word, map_smul, put_word, smul_smul]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add, smul_add]
  | smul _ _ ih => rw [map_smul, map_smul, ih, map_smul, map_smul, smul_comm]

lemma W_square (a : Blade n) : W (W a) = (-1 : ℂ)^n • flip a := by
  induction a using induction_word with
  | word w => rw [W_word, map_smul, W_word, w.turn_turn, smul_smul,
      w.sign_turn, flip_word, smul_smul]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, smul_add]
  | smul _ _ ih => rw [map_smul, map_smul, ih, map_smul, smul_comm]

lemma W_flip (a : Blade n) : W (flip a) = flip (W a) := by
  apply smul_right_injective _ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α := ℂ))))
  dsimp only
  rw [← map_smul, ← W_square, ← W_square]

lemma W_band {P Q : ℕ → ℕ → Prop} {a : Blade n} (ha : a ∈ band n P)
    (h : ∀ ⦃p q p' q'⦄, P p q → p' + q = n → q' + p = n → Q p' q') :
    W a ∈ band n Q := by
  rw [← sum_word a, map_sum]
  apply Submodule.sum_mem
  intro w _
  by_cases hw : P w.p w.q
  · rw [map_smul, W_word]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (word_mem_band _ (h hw w.p_turn w.q_turn)))
  · rw [ha w hw, zero_smul, map_zero]
    exact Submodule.zero_mem _

lemma W_paint {f g : ℕ → ℕ → ℂ}
    (h : ∀ ⦃p q p' q'⦄, p' + q = n → q' + p = n → f p q = g p' q')
    (a : Blade n) : W (paint f a) = paint g (W a) := by
  induction a using induction_word with
  | word w =>
    rw [paint_word, map_smul, W_word, map_smul, paint_word,
      h w.p_turn w.q_turn, smul_comm]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | smul _ _ ih => rw [map_smul, map_smul, ih, map_smul, map_smul]

lemma W_cc (a : Blade n) : W (cc a) = cc (W a) := by
  induction a using induction_word with
  | word w =>
    have ht : w.cc.turn = w.turn.cc := by
      funext i; dsimp [Word.turn, Word.cc]; cases w i <;> rfl
    have hs : w.cc.sign = starRingEnd ℂ w.sign := by
      rw [Word.sign, Word.sign, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [Word.cc]; cases w i <;> simp [Letter.sign, Letter.cc]
    rw [cc_word, W_word, W_word, cc_smul, cc_word, ht, hs]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | smul _ _ ih => rw [cc_smul, map_smul, ih, map_smul, cc_smul]

def Wi : Blade n →ₗ[ℂ] Blade n := (-1 : ℂ)^n • (flip.toLinearMap.comp W)

lemma Wi_apply (a : Blade n) : Wi a = (-1 : ℂ)^n • flip (W a) := rfl

lemma Wi_W (a : Blade n) : Wi (W a) = a := by
  rw [Wi_apply, W_square, map_smul, flip_flip, smul_smul, ← mul_pow]; simp

lemma W_Wi (a : Blade n) : W (Wi a) = a := by
  rw [Wi_apply, map_smul, W_flip, ← Wi_apply, Wi_W]

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
