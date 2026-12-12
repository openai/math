module

public import OAI.AlgebraicGeometry.ZilberPink.Period.ScalarCoordinate

/-!
# Repeating a distinguished coordinate to twist

Similar to `exists_tensor_linePow` but here quantitative, a distinguished
coordinate, and using a single containing expression for each bound.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]
variable {A : Type} [CommRing A]
open AffineSystem
open scoped Kronecker

variable {g : GL n A} {t : Aˣ} {i : n}

lemma solo_dual (s : ScalarCoordinate g.val i t.val) :
    ScalarCoordinate (glDual g).val i t⁻¹.val := by
  constructor
  · intro j
    have e := congrArg (fun M => M i j) g.mul_inv
    simp [-coe_units_inv,mul_apply, s.2, one_apply, eq_comm (a:=i) (b:=j)] at e
    change g⁻¹.val i j = _
    rw [← t.inv_mul_cancel_left (g⁻¹.val i j), e]
    split <;> simp
  · intro j
    have e := congrArg (fun M => M j i) g.inv_mul
    simp [-coe_units_inv,mul_apply, s.1, one_apply] at e
    change g⁻¹.val j i = _
    rw [← t.mul_inv_cancel_right (g⁻¹.val j i), e]
    split <;> simp

omit [Fintype n] in
lemma solo_tens {m} [DecidableEq m] {M : Matrix n n A} {N : Matrix m m A}
    {a b j} (s : ScalarCoordinate M i a) (t : ScalarCoordinate N j b) :
    ScalarCoordinate (M ⊗ₖ N) (i, j) (a * b) := by
  constructor <;> rintro ⟨k,l⟩ <;> simp [s.1,s.2,t.1,t.2,ite_and] <;>
    split_ifs <;> rfl

lemma solo_hit (s : ScalarCoordinate g.val i t.val) :
    g.val *ᵥ (Pi.single i 1) = t.val • (Pi.single i 1) := by
  rw [mulVec_single_one]
  ext; simp [s.1, Pi.single_apply]

def tateExpression : ℕ → TensorExpr
  | 0 => .one
  | d+1 => (TensorExpr.plus .one (.plus .x (.dual .x))).tens (tateExpression d)

lemma stock_coil (d) : stock (tateExpression d) = 7*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [tateExpression, stock, ih]; omega

def tip (i : n) : ∀ d, ℤ → (tateExpression d).idx n
  | 0, _ => ()
  | d+1, a =>
      if 0 < a then (Sum.inr (Sum.inl i), tip i d (a-1))
      else if a < 0 then (Sum.inr (Sum.inr i), tip i d (a+1))
      else (Sum.inl (), tip i d a)

lemma solo_unit : ScalarCoordinate (1 : Matrix Unit Unit A) () 1 :=
  ⟨fun _ => one_apply .., fun _ => one_apply ..⟩

lemma solo_tip (s : ScalarCoordinate g.val i t.val) {a : ℤ} {d : ℕ} (le : a.natAbs ≤ d) :
    ScalarCoordinate ((tateExpression d).eval g).val (tip i d a) (t^a).val := by
  induction d generalizing a with
  | zero =>
    rw [show a = 0 by omega, zpow_zero]
    exact solo_unit
  | succ d ih =>
    change ScalarCoordinate
      ((fromBlocks (1 : Matrix Unit Unit A) 0 0 (fromBlocks g.val 0 0 (glDual g).val)) ⊗ₖ
        ((tateExpression d).eval g).val)
      (if 0 < a then (Sum.inr (Sum.inl i), tip i d (a-1))
        else if a < 0 then (Sum.inr (Sum.inr i), tip i d (a+1))
        else (Sum.inl (), tip i d a)) _
    split_ifs
    · rw [show t^a = t * t^(a-1) by rw [zpow_sub, zpow_one]; group]
      exact solo_tens ((s.inl _).inr _) (ih (by omega))
    · rw [show t^a = t⁻¹ * t^(a+1) by rw [zpow_add, zpow_one]; group]
      exact solo_tens (((solo_dual s).inr _).inr _) (ih (by omega))
    · rw [← one_mul (t^a)]
      exact solo_tens (solo_unit.inl _) (ih (by omega))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
