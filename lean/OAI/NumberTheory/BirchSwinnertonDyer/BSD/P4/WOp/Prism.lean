module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI

/-!
# Betti WOp payloads

Primary Betti operations with coefficients post- or pre-composed.
In particular operations to and from the Betti template, at
log cutoff zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat
variable {I J : Type}

namespace WOp

variable (A : Primary) (i : I) (c : ℝ) (s : Cut ℝ)
variable (y : Wrd I)

/-- Postcompose after Betti out. -/
def bettiPost (f : Matrix y.ι A.obj.ι ℤ) :
    WOp (.ins (.plus A) i c) y :=
  (WAtom.bettiOut _ i s).op.comp (WAtom.coeff _ _ f).op

/-- Precompose before Betti in. -/
def bettiPre (f : Matrix A.obj.ι y.ι ℤ) :
    WOp y (.ins (.plus A) i c) :=
  (WAtom.coeff _ _ f).op.comp (WAtom.bettiIn _ i s).op

/-- Primary to template. -/
abbrev prismOut : WOp (.ins (.plus A) i c) (.ins (.plus (.template A.obj)) i 0) :=
  bettiPost A i c s _ 1

/-- Template to primary. -/
abbrev prismIn : WOp (.ins (.plus (.template A.obj)) i 0) (.ins (.plus A) i c) :=
  bettiPre A i c s _ 1

variable (r : Matrix y.ι A.obj.ι ℤ) (l : Matrix A.obj.ι y.ι ℤ)
variable (p : Nat.Primes) (g : I → GQ)

@[simp] lemma cost_bettiPost : (bettiPost A i c s y r).cost = 0 := by simp [bettiPost]

@[simp] lemma cost_bettiPre : (bettiPre A i c s y l).cost = 0 := by simp [bettiPre]

@[simp] lemma single_bettiPost :
    (bettiPost A i c s y r).Single (.pin i (.infinite ratInf) s) := by simp [bettiPost]

@[simp] lemma single_bettiPre :
    (bettiPre A i c s y l).Single (.pin i (.infinite ratInf) s) := by simp [bettiPre]

@[simp] lemma reaxis_bettiPost (σ : I → J) :
    (bettiPost A i c s y r).reaxis σ =
      bettiPost A (σ i) c s (y.reaxis σ) r := rfl

@[simp] lemma reaxis_bettiPre (σ : I → J) :
    (bettiPre A i c s y l).reaxis σ =
      bettiPre A (σ i) c s (y.reaxis σ) l := rfl

lemma mat_bettiPost :
    (bettiPost A i c s y r).mat p g =
      r.castInt _ * A.obj.act p (ArchSector.ofRep (g i)).gal := rfl

lemma mat_bettiPre :
    (bettiPre A i c s y l).mat p g =
      A.obj.act p (ArchSector.ofRep (g i)).gal⁻¹ * l.castInt _ := rfl

lemma mat_prismOut :
    (prismOut A i c s).mat p g = A.obj.act p (ArchSector.ofRep (g i)).gal := by
  rw [prismOut,mat_bettiPost,Matrix.castInt_one,Matrix.one_mul]

lemma mat_prismIn :
    (prismIn A i c s).mat p g = A.obj.act p (ArchSector.ofRep (g i)).gal⁻¹ := by
  rw [prismIn,mat_bettiPre,Matrix.castInt_one,Matrix.mul_one]

private lemma reflect (B : Coeff) (a : GQ) :
    B.act p (ArchSector.reflect a) = B.template.act p a := by
  unfold Coeff.template
  rw [Coeff.invol_act,ArchSector.reflect]
  split
  · rw [map_one]
  rw [Coeff.act_conj]

lemma denorm_prismOut :
    (prismOut A i c s).mat p g =
      A.obj.template.act p (g i) * A.obj.act p (g i)⁻¹ := by
  rw [mat_prismOut,ArchSector.gal_ofRep,map_mul,reflect]

lemma denorm_prismIn :
    (prismIn A i c s).mat p g =
      A.obj.act p (g i) * A.obj.template.act p (g i)⁻¹ := by
  rw [mat_prismIn,ArchSector.gal_ofRep,mul_inv_rev,inv_inv,map_mul,
    ArchSector.inv_reflect,← ArchSector.reflect_inv,reflect]

/-- Prism reading one coordinate to scalar. -/
abbrev prismRow (j : A.obj.ι) : WOp (.ins (.plus A) i c) 1 :=
  bettiPost A i c s 1 (Matrix.single () j 1)

/-- Prism inserting one coordinate from scalar. -/
abbrev prismCol (j : A.obj.ι) : WOp 1 (.ins (.plus A) i c) :=
  bettiPre A i c s 1 (Matrix.single j () 1)

lemma mat_prismRow (j u k) :
    (prismRow A i c s j).mat p g u k =
      A.obj.act p (ArchSector.ofRep (g i)).gal j k := by
  cases u
  simp [prismRow,mat_bettiPost,Matrix.castInt,Matrix.mul_apply,Matrix.single]

lemma mat_prismCol (j u k) :
    (prismCol A i c s j).mat p g k u =
      A.obj.act p (ArchSector.ofRep (g i)).gal⁻¹ k j := by
  cases u
  simp [prismCol,mat_bettiPre,Matrix.castInt,Matrix.mul_apply,Matrix.single]

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
