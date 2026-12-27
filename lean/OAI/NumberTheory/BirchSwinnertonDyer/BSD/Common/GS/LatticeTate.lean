module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Lattice

/-!
# Betti to Tate in an embedding

For use also away from ℚ (no coefficient-system coordinates).
As in the [Tate comparison for 1-motives](../RealizationTate.lean).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory

section Complex
variable (G : GS ℂ) (p : Nat.Primes)

/-- Period lattice into Tate tower. -/
def latticeT : G.lattice →ₗ[ℤ] Tate p (G.pt (.id ℂ)) where
  toFun x :=
    { seq n := G.exp (((p.val : ℂ)^n)⁻¹ • (x : G.Lie))
      zero' := by rw [pow_zero, inv_one, one_smul]; exact x.property
      step' n := by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul]
        have : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
        congr 2
        rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ this, one_mul] }
  map_add' x y := Tate.ext fun n => by simp; rfl
  map_smul' k x := Tate.ext fun n => by simp [smul_comm (_ : ℂ) k]; rfl

lemma latticeT_apply (x : G.lattice) (n : ℕ) :
    G.latticeT p x n = G.exp (((p.val : ℂ)^n)⁻¹ • (x : G.Lie)) := rfl

theorem latticeT_baseChange [G.IsSmooth] [G.GeomConnected] :
    IsBaseChange ℤ_[p] (G.latticeT p) := by
  apply Tate.isBaseChange
  · intro x
    obtain ⟨l, h⟩ := G.surjective_latticeToNTors p.prop.ne_zero
      ⟨x 1, by rw [ntors.mem_iff]; simp⟩
    exact ⟨l, by simpa [latticeT_apply] using congrArg Subtype.val h⟩
  · intro l h
    have : l ∈ (G.latticeToNTors p.val).ker :=
      Subtype.ext (by simpa [latticeT_apply] using h)
    rw [ker_latticeToNTors _ p.prop.ne_zero] at this
    obtain ⟨x,hx⟩ := this
    exact ⟨_, hx.symm⟩
end Complex

section Comparison

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (G : GS K)
  [G.FiniteType] [G.IsSmooth]
  (η : AlgebraicClosure K →ₐ[K] ℂ) (p : Nat.Primes)

/-- The isomorphism on the Tate tower, in a complex embedding. -/
def complexT : G.Tp p ≃ₗ[ℤ_[p]] Tate p (G.pts ℂ) :=
  LinearEquiv.ofBijective (Tate.map (G.mapPts η)) (G.bijective_tate_map p _ _)

def bettiT : G.betti →ₗ[ℤ] G.Tp p :=
  ((G.complexT η p).symm.toLinearMap.restrictScalars ℤ).comp
    ((G.bc (algebraMap K ℂ)).latticeT p)

theorem bettiT_baseChange [G.GeomConnected] :
    IsBaseChange ℤ_[p] (G.bettiT η p) := by
  let h := (G.bc (algebraMap K ℂ)).latticeT_baseChange p
  refine .of_equiv (h.equiv.trans (G.complexT η p).symm) fun x => ?_
  rw [LinearEquiv.trans_apply, h.equiv_tmul, one_smul]
  rfl

lemma bettiT_apply (x : G.betti) (n : ℕ) :
    G.mapPts η (G.bettiT η p x n) =
      G.expOver ℂ (((p.val : ℂ)^n)⁻¹ • (x : G.LieOver ℂ)) := by
  change (G.complexT η p ((G.complexT η p).symm _) n) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable {G} {H : GS K} [H.FiniteType] [H.IsSmooth]

lemma NatHom.onTp_bettiT (f : G ⟶ H) (x : G.betti) :
    f.onTp p (G.bettiT η p x) = H.bettiT η p (f.onBetti x) := by
  refine Tate.ext fun n => H.mapPts_injective η ?_
  change H.mapPts η (f.onPts _ _) = _
  rw [← f.onPts_mapPts, bettiT_apply, bettiT_apply, f.onPts_expOver, map_smul]
  rfl

end Comparison

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
