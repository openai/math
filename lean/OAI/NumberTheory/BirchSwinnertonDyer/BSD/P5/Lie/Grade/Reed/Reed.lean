module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Cord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module Common P4
open scoped _root_.Matrix

namespace Reed
open Hodge

/-! ## The pairing at finite places -/

variable (A : AV ℚ) (p : Nat.Primes)

abbrev D := A.primary.dR p
abbrev F := A.primary.fil p

def col : D A p →ₗ[ℚ_[p]] (A.cof.ι → BDR p) where
  toFun x := Periods.col p x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cast_through {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    ((chain A).val.castInt R).map f = (chain A).val.castInt S := by
  ext
  simp

variable (g : Gp p)

def rep : Matrix A.cof.ι A.cof.ι (BDR p) :=
  (A.cof.act p ((ratPlace p).loc g)).map (algebraMap ℤ_[p] (BDR p))

lemma col_fix (x : D A p) : rep A p g *ᵥ (g • col A p x) = col A p x :=
  MatRep.act_col (base p) (A.cof.localRep p) x g

lemma rep_simil :
    (rep A p g)ᵀ * (chain A).val.castInt (BDR p) * rep A.dual p g =
      (algebraMap ℤ_[p] (BDR p) (cyc ℚ_[p] p g).val) • (chain A).val.castInt (BDR p) := by
  let f := algebraMap ℤ_[p] (BDR p)
  have h := chain_simil A p ((ratPlace p).loc g)
  have hc : cyc ℚ p ((ratPlace p).loc g) = cyc ℚ_[p] p g := cyc_galRestrict (L := ℚ_[p]) _ _ g
  rw [hc] at h
  have H := congrArg (fun M => M.map f) h
  rw [Matrix.map_mul, Matrix.map_mul,
    Matrix.map_smul _ _ (by intro; rw [smul_eq_mul,map_mul,Algebra.smul_def]),
    cast_through] at H
  rw [algebraMap_smul]
  exact H

lemma pluck_smul (y x) :
    g • pluck A (BDR p) y x = pluck A (BDR p) (g • y) (g • x) := by
  let f : BDR p →+* BDR p := MulSemiringAction.toRingHom _ _ g
  rw [pluck_apply,pluck_apply]
  change f _ = _
  rw [f.map_dotProduct,
    show f ∘ (((chain A).val.castInt _)*ᵥ y) = _ from funext (f.map_mulVec _ y), cast_through]
  rfl

open _root_.Matrix Matrix in
lemma pluck_rep (y x) :
    pluck A (BDR p) (rep A.dual p g *ᵥ y) (rep A p g *ᵥ x) =
      algebraMap ℤ_[p] (BDR p) (cyc ℚ_[p] p g).val * pluck A (BDR p) y x := by
  rw [pluck_apply,pluck_apply, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec,rep_simil,smul_mulVec,dotProduct_smul,smul_eq_mul]

def raw : D A.dual p →ₗ[ℚ_[p]] D A p →ₗ[ℚ_[p]] BDR p :=
  LinearMap.mk₂ _ (fun y x => -BDR.t p * pluck A (BDR p) (col _ _ y) (col _ _ x))
    (by intros; rw [map_add,map_add,LinearMap.add_apply,mul_add])
    (by intros; rw [map_smul,LinearMap.map_smul_of_tower,LinearMap.smul_apply,mul_smul_comm])
    (by intros; rw [map_add,map_add,mul_add])
    (by intros; rw [map_smul,LinearMap.map_smul_of_tower,mul_smul_comm])

lemma fixed (y x) : g • raw A p y x = raw A p y x := by
  have h := pluck_rep A p g (g • col _ _ y) (g • col _ _ x)
  rw [col_fix,col_fix] at h
  unfold raw
  rw [LinearMap.mk₂_apply, smul_mul', smul_neg, BDR.smul_t, Algebra.smul_def, pluck_smul, h]
  ring

@[no_expose] def chord : D A.dual p →ₗ[ℚ_[p]] D A p →ₗ[ℚ_[p]] ℚ_[p] :=
  ((LinearMap.llcomp _ _ _ _) (base p).constant).comp (raw A p)

lemma chord_eq (y x) :
    algebraMap _ (BDR p) (chord A p y x) = raw A p y x := by
  obtain ⟨a,e⟩ := BDR.invariant _ (fun g => fixed A p g y x)
  change algebraMap ℚ_[p] (BDR p) ((base p).constant (raw A p y x)) = _
  rw [← e,(base p).constant_algebraMap]

lemma chord_pluck (y x) :
    pluck A (BDR p) (col _ _ y) (col _ _ x) =
      algebraMap _ (BDR p) (chord A p y x) * (-(BDR.t p)⁻¹) := by
  rw [chord_eq]
  unfold raw
  rw [LinearMap.mk₂_apply, mul_comm _ (-_), ← mul_assoc, neg_mul_neg,
    inv_mul_cancel₀ (BDR.t_ne_zero _), one_mul]

lemma chord_combines (y x) :
    Polar.Combines _ _ .tate p (cord A) y x (chord A p y x • note p) := by
  unfold Polar.Combines
  funext i
  rcases i with ⟨⟩
  refine (cord_pluck A (BDR p) (col _ _ y) (col _ _ x)).trans ?_
  rw [chord_pluck, ← Algebra.smul_def, ← col_note]
  rfl

lemma col_plus (x : F A p) (i) : col A p x i ∈ BDR.plus p := by
  rw [← BDR.mem_fil_zero]
  exact x.property (LinearMap.proj i)

lemma chord_zero (y : F A.dual p) (x : F A p) : chord A p y x = 0 := by
  refine (base p).constant_eq_zero (x := raw A p y x) ?_
  unfold raw
  rw [LinearMap.mk₂_apply]
  apply BDR.mul_mem_fil_plus
  · apply Submodule.neg_mem
    simpa only [zpow_one] using BDR.t_zpow_mem_fil p 1
  · rw [pluck_apply]
    let S := BDR.plus p
    refine S.sum_mem fun i _ => S.mul_mem (col_plus A p x i) ?_
    unfold Matrix.mulVec dotProduct
    apply S.sum_mem
    exact fun j _ => S.mul_mem (S.intCast_mem ((chain A).val i j)) (col_plus _ _ y j)

end Reed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
