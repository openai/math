module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Hold

/-!
# Factorization through the residue field

At a place of a curve function field over an algebraically closed field, a
noninjective morphism from the local ring to a reduced algebra factors
through the residue map.
-/

public section
namespace OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

open CategoryTheory NumberTheory.Langlands.AG Space

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {w : D.Places}

lemma pow_dvd_of_residue_zero {x : D.localRing w} (hx : D.residue w x = 0)
    {y : D.localRing w} (hy : y ≠ 0) : ∃ n : ℕ, y ∣ x^n := by
  by_cases h : x = 0
  · exact ⟨1,by simp [h]⟩
  have xp : 0 < D.ord w x := lt_of_le_of_ne ((D.mem_localRing _).mp x.property)
    (fun e => (D.residue_ne w x).mpr ⟨h,e.symm⟩ hx)
  obtain ⟨n,hn⟩ := exists_nat_gt (D.ord w y / D.ord w x)
  rw [div_lt_iff₀ xp, ← D.ord_pow] at hn
  have xx : (x:D.Generic) ≠ 0 := fun e => h (Subtype.ext e)
  have yy : (y:D.Generic) ≠ 0 := fun e => hy (Subtype.ext e)
  have m : ((y:D.Generic)⁻¹ * (x:D.Generic)^n) ∈ D.localRing w := by
    rw [D.mem_localRing, D.ord_mul w (inv_ne_zero yy) (pow_ne_zero _ xx), D.ord_inv]
    rw [add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr hn.le
  exact ⟨n,⟨_,m⟩,Subtype.ext (mul_inv_cancel_left₀ yy _).symm⟩

lemma collapse_loc {A : CommAlgCat.{0} k} [IsReduced A]
    (p : D.Loc w ⟶ A) (h : ¬ Function.Injective p) :
    p = D.locRes w ≫ fromBase A := by
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp h
  ext x
  change p.hom x = algebraMap k A (D.residue w x)
  rw [← p.hom.commutes, ← sub_eq_zero, ← map_sub]
  have he : D.residue w (x - algebraMap k _ (D.residue w x)) = 0 := by
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  obtain ⟨n,hd⟩ := pow_dvd_of_residue_zero he (sub_ne_zero.mpr ne)
  have he := map_dvd p.hom hd
  change p.hom a = p.hom b at e
  rw [map_sub _ a b,e,sub_self,map_pow,zero_dvd_iff] at he
  exact isNilpotent_iff_eq_zero.mp ⟨n,he⟩

end OAI.AlgebraicGeometry.Langlands.CFF.FunctionField
