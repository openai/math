module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBasis
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-! # Projective line -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG Space Function

variable {K : Type} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]

lemma Tower.cyclic {T : Tower ℓ} {x : T.lim}
    (h : ∀ n, Bijective (fun a : Fin (ℓ^(n+1)) => a.val • x.val n)) :
    Bijective (fun a : ℚ_[ℓ] => a • T.of x) := by
  have b : (element x).Bijective := by
    intro n
    let e : Fin (ℓ^(n+1)) ≃ (scalar ℓ).obj n :=
      { toFun := fun a => ULift.up a.val
        invFun := fun a => ⟨a.down.val,ZMod.val_lt _⟩
        left_inv := fun a => Fin.ext (ZMod.val_natCast_of_lt a.isLt)
        right_inv := fun a => ULift.ext _ _ (ZMod.natCast_zmod_val _) }
    apply (e.bijective.of_comp_iff _).mp
    refine (congrArg Bijective ?_).mpr (h n)
    funext a
    have t : e a = a.val • (scalarOne ℓ).val n := by
      apply ULift.ext
      change (↑a.val : ZMod (ℓ^(n+1))) = _ • (1 : ZMod _)
      rw [nsmul_eq_mul,mul_one]
    rw [comp_apply,t,map_nsmul,element_one]
  refine (congrArg Bijective ?_).mp (b.Q.comp (qOne_bijective ℓ))
  funext a
  rw [comp_apply,map_smul,element_Q]

namespace RAdic

variable [LynBasis]
    (inv : InvertibleOn (spec K) ℓ) (w : Mu.Wheel (Lyn (spec K)) ℓ)

include inv

lemma lyn_level [Concrete] (n) :
    Bijective (fun a : Fin (ℓ^(n+1)) => a.val • (w.int (Lyn.O1 _).cls).val n) := by
  refine (congrArg Bijective ?_).mp (((w.b n).bijective_to.H 2).comp (LynBasis.basis inv n))
  funext a
  rw [comp_apply,map_nsmul]
  rfl

lemma lyn_cyclic [Concrete] :
    Bijective (fun a : ℚ_[ℓ] => a • w.c (Lyn.O1 _).cls) :=
  Tower.cyclic (lyn_level inv w)

include w in
lemma lyn_zero {i : ℕ} (h : i ≠ 0) (h' : i ≠ 2)
    (x : alg etale ℓ (Lyn (spec K)) i) : x = 0 := by
  obtain ⟨_,x,rfl⟩ := Tower.smul_integral x
  have t : x = 0 := Tower.lim.ext' fun n => by
    obtain ⟨y,hy⟩ := ((w.b n).bijective_to.H i).2 (x.val n)
    rw [← hy, (LynBasis.vanish inv n h h').allEq y 0, map_zero]
    rfl
  rw [t,map_zero,smul_zero]

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
