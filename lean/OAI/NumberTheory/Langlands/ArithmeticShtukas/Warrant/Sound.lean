module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral matrices with unit determinant
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Matrix
variable {E : Type} [Field E] [NumberField E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

structure Sound (v : FinPlace E) (g : GL ι E) : Prop where
  direct : ∀ i j, v.toPlace.abv (g i j) ≤ 1
  back : ∀ i j, v.toPlace.abv (g⁻¹ i j) ≤ 1

private def ball (v : FinPlace E) : Subring E where
  carrier := {x | v.toPlace.abv x ≤ 1}
  one_mem' := (map_one v.toPlace.abv).le
  zero_mem' := le_trans (map_zero v.toPlace.abv).le zero_le_one
  add_mem' := fun {x y} hx hy => le_trans (v.isNonarchimedean x y) (max_le hx hy)
  neg_mem' := fun {x} hx => le_trans (v.toPlace.abv.map_neg x).le hx
  mul_mem' := fun {x y} hx hy =>
    le_trans (map_mul v.toPlace.abv x y).le ((mul_le_of_le_one_left (v.toPlace.abv.nonneg y) hx).trans hy)

variable {v : FinPlace E}

private lemma blocks (g : GL ι E) (h : ∀ i j, v.toPlace.abv (g i j) ≤ 1) :
    v.toPlace.abv g.val.det ≤ 1 ∧ ∀ i j, v.toPlace.abv (g.val.adjugate i j) ≤ 1 := by
  let X : Matrix ι ι (ball v) := of (fun i j => ⟨g i j,h i j⟩)
  have e : g.val = (ball v).subtype.mapMatrix X := rfl
  rw [e, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨X.det.2, fun i j => (X.adjugate i j).2⟩

lemma Sound.of_det {g : GL ι E} (h : ∀ i j, v.toPlace.abv (g i j) ≤ 1)
    (d : v.toPlace.abv g.val.det = 1) : Sound v g := by
  refine ⟨h, fun i j => ?_⟩
  have k : g.val.adjugate = g.val.det • (g⁻¹).val := by
    calc
      _ = (g.val.adjugate * g.val) * (g⁻¹).val := by
        rw [mul_assoc, show g.val * (g⁻¹).val = 1 from g.val_inv, mul_one]
      _ = _ := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have p := (blocks g h).2 i j
  rw [k, Matrix.smul_apply, smul_eq_mul, map_mul, d, one_mul] at p
  exact p

lemma Sound.det {g : GL ι E} (h : Sound v g) : v.toPlace.abv g.val.det = 1 := by
  refine le_antisymm (blocks g h.direct).1 ?_
  calc
    _ = v.toPlace.abv g.val.det * v.toPlace.abv (g⁻¹).val.det := by
      rw [← map_mul, ← Matrix.det_mul, show g.val * (g⁻¹).val = 1 from g.val_inv,
        Matrix.det_one, map_one]
    _ ≤ _ := mul_le_of_le_one_right (v.toPlace.abv.nonneg _) (blocks _ h.back).1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
