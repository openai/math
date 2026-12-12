module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost
public import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line

/-!
# Tensor powers

Compare `TensorExpr.exists_power`, whose proof we adapt to a
specific tensor expression (we need quantitative syntax,
weights and a version over general rings).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups

open TPower

variable {n : Type} [DecidableEq n] [Fintype n]

lemma dimensionBound (n : Type) [DecidableEq n] [Fintype n] (e : TensorExpr) :
    Fintype.card (e.idx n) ≤ (Fintype.card n + 2) ^ stock e := by
  let b := Fintype.card n + 2
  have lo : 0 < b := by omega
  change _ ≤ b ^ _
  induction e with
  | x =>
    change Fintype.card n ≤ b ^ 1
    rw [pow_one]; omega
  | one => exact Nat.one_le_pow _ _ lo
  | plus e f h k =>
    rw [stock, pow_succ]
    change Fintype.card (e.idx n ⊕ f.idx n) ≤ _
    rw [Fintype.card_sum]
    refine (Nat.add_le_add h k).trans ?_
    generalize stock e = i, stock f = j
    refine le_trans (b := b^(i+j)*2) ?_ (Nat.mul_le_mul_left _ (by omega))
    rw [mul_two]; gcongr <;> omega
  | tens e f h k =>
    change Fintype.card (e.idx n × f.idx n) ≤ _
    rw [Fintype.card_prod, stock]
    refine (Nat.mul_le_mul h k).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right lo (Nat.le_succ _)
  | dual e h => exact h.trans (Nat.pow_le_pow_right lo (Nat.le_succ _))

def tensorPowerExpr (e : TensorExpr) : ℕ → TensorExpr
  | 0 => .one
  | r+1 => e.tens (tensorPowerExpr e r)

variable (e : TensorExpr)

lemma stock_tensorPowerExpr (r) : stock (tensorPowerExpr e r) = (stock e + 1)*r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [tensorPowerExpr, stock, ih, mul_add, mul_one]; omega

variable (n) in
def route : ∀ r, (tensorPowerExpr e r).idx n ≃ (Fin r → e.idx n)
  | 0 => Equiv.ofUnique Unit _
  | r+1 => (Equiv.prodCongr (Equiv.refl _) (route r)).trans (Fin.consEquiv (fun _ => e.idx n))

lemma eval_tensorPowerExpr {A : Type*} [CommRing A] (g : GL n A) (r) :
    ((tensorPowerExpr e r).eval g).val =
      (tmat (Fin r) (e.eval g).val).submatrix (route n e r) (route n e r) := by
  induction r with
  | zero =>
    ext ⟨⟩ ⟨⟩
    change (1 : Matrix Unit Unit A) () () =
      tmat (Fin 0) (e.eval g).val (route n e 0 ()) (route n e 0 ())
    simp [tmat_apply]
  | succ r ih =>
    let i := route n e r
    ext ⟨j,k⟩ ⟨l,m⟩
    change (e.eval g).val j l * ((tensorPowerExpr e r).eval g).val k m =
      tmat _ _ (Fin.cons j (i k)) (Fin.cons l (i m))
    simp [ih, tmat_apply, Fin.prod_univ_succ, i]

lemma wt_tensorPowerExpr (d : n → ℤ) (r) (i) :
    wt (tensorPowerExpr e r) d i = ∑ j : Fin r, wt e d (route n e r i j) := by
  induction r with
  | zero =>
    rw [Fintype.sum_empty]
    rfl
  | succ r ih =>
    obtain ⟨i,k⟩ := i
    change wt e d i + wt (tensorPowerExpr e r) d k =
      ∑ j, wt e d (Fin.cons (α := fun _ => e.idx n) i (route n e r k) j)
    rw [Fin.sum_univ_succ, ih]
    simp

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
