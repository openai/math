module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import Mathlib.Data.ZMod.Basic

/-! Reduction surjects onto the special-linear subgroup. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
open Auto
open scoped MatrixGroups

@[expose] public section

def red (N : ℕ) : SL(2,ℤ) →* GL2 (ZMod N) :=
  GL2.sl.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom _))

variable {N M : ℕ}

@[simp] lemma red_apply (γ : SL(2,ℤ)) (i j : Fin 2) : red N γ i j = γ i j := rfl
@[simp] lemma det_red (γ : SL(2,ℤ)) : (red N γ).det = 1 := GL2.det_sl _

lemma cast_red (h : N ∣ M) (γ : SL(2,ℤ)) :
    GL2.map (ZMod.castHom h _) (red M γ) = red N γ := by ext; simp

end
variable {N : ℕ}


private lemma of_one (a : GL2 (ZMod N)) (d : a.det = 1) (h : a 0 0 = 1) :
    a ∈ (red N).range := by
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (a 0 1)
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective (a 1 0)
  refine ⟨⟨!![1,x;y,1+x*y],by simp [Matrix.det_fin_two]⟩, ?_⟩
  have e := a.det_eq
  rw [d,h,Units.val_one] at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,hx,hy]
  rw [one_mul] at e
  exact eq_sub_iff_add_eq.mp e

private lemma mul_step (a : GL2 (ZMod N)) (d : a.det = 1) (γ : SL(2,ℤ))
    (h : ∀ b : GL2 (ZMod N), b.det = 1 → b = red N γ * a → b ∈ (red N).range) :
    a ∈ (red N).range := by
  rw [← inv_mul_cancel_left (red N γ) a]
  exact (red N).range.mul_mem ((red N).range.inv_mem ⟨γ,rfl⟩) (h _ (by simp [d]) rfl)

private lemma of_zero (a : GL2 (ZMod N)) (d : a.det = 1) (h : a 0 0 = 0) :
    a ∈ (red N).range := by
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (-a 0 1)
  apply mul_step a d ⟨!![1,x;0,1],by simp [Matrix.det_fin_two]⟩
  rintro _ d' rfl
  refine of_one _ d' ?_
  simpa [GL2.mul_apply,h,hx,d] using a.det_eq.symm


public lemma exists_red [NeZero N] (a : GL2 (ZMod N)) (d : a.det = 1) :
    ∃ γ, red N γ = a := by
  obtain ⟨g,x,y,h,hx,hy⟩ :
      ∃ g x y : ℕ, x.Coprime y ∧ a 0 0 = x * (g : ZMod N) ∧ a 1 0 = y * (g : ZMod N) := by
    obtain ⟨x,y,h,hx,hy⟩ := Nat.exists_coprime (a 0 0).val (a 1 0).val
    exact ⟨_,x,y,h,by rw [← Nat.cast_mul,← hx]; simp, by rw [← Nat.cast_mul,← hy]; simp⟩
  have c : IsCoprime (x:ℤ) (y:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using h)
  obtain ⟨γ,e,k⟩ := c.symm.neg_left.exists_SL2_row 0
  apply mul_step a d γ
  rintro _ d' rfl
  apply of_zero _ d'
  simp [GL2.mul_apply,hx,hy,e,k,mul_left_comm (y:ZMod N) (x:ZMod N)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
