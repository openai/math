module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Current
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Apex
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Sphere.Spark

/-! # Nonzero complex comparison on P¹ (assuming T-affine-line acyclicity) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory NumberTheory.Langlands.AG Space RAdic

namespace Sphere

variable (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ]
    [LynFacts] [Concrete] [LocalAn] [LynBasis] [IsScheme P.left]

lemma complexCmp_ne (h : ∀ M, ∀ x : (T ℂ M).H 1, x = 0)
    (p : T.Products (An P)) :
    ∃ x, complexCmp ℓ p 2 x ≠ 0 := by
  obtain ⟨y,hy⟩ := ne (n := ℓ^(0+1)) (one_lt_pow₀ (Fact.out (p := ℓ.Prime)).one_lt
    (by decide)) (h _)
  obtain ⟨v⟩ := Mu.Wheel.nonempty (K := ℂ) (ℓ := ℓ) (by exact_mod_cast NeZero.ne ℓ)
  let w := v.pull P.hom
  obtain ⟨a,rfl⟩ := (lyn_level ((v.b 0).inv.of_dvd (dvd_pow_self _ (by decide))) w 0).2 y
  let x := w.int (Lyn.O1 _).cls
  refine ⟨x, fun e => hy ?_⟩
  have z : raw ℓ p 2 x = 0 :=
    T.coeff_inj_succ (n := 1) (a := (embed ℓ).toAddMonoidHom) (embed_injective ℓ)
      (fun M => one (h M)) (e.trans (map_zero _).symm)
  change cmp P (T.Products.Res ℓ 0) 2 (a.val • x.val 0) = 0
  rw [map_nsmul,← raw_mod p,z,map_zero,smul_zero]

end Sphere

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
