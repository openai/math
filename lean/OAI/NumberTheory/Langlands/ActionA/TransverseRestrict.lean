module

public import OAI.NumberTheory.Langlands.TransverseAction
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Balance under restriction of scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac


open Transverse

variable {K A H : Ac.{0}} [Tensor K] [Tensor A]
  (S : ActionA H K) (j : TFun A K) {X : H}

theorem bal_swap (X : H) (Y Z : A) :
    ((S.restrict j).swap X Y Z).hom = (S.swap X (j Y) (j Z)).hom := by
  apply ((S.restrict j).assoc X Z Y).hom_isIso.cancel_right.mp
  rw [swap_assoc]
  change ((S.assoc ..).hom ≫ₐ S.map (aid X) (j.mul Y Z).hom) ≫ₐ
    S.map _ (j.map (tBraid _ _).hom) =
    _ ≫ₐ (S.assoc ..).hom ≫ₐ S.map _ _
  rw [Mor.seq_assoc, ← S.map_seq, j.braid, S.map_seq, ← Mor.seq_assoc,
    ← swap_assoc, Mor.seq_assoc]
  rfl

variable [Abel H]

theorem bal_sub (Y : A) (U : Sb X) :
    ((S.restrict j).right Y).sub U = (S.right (j Y)).sub U := by
  rw [AF.sub, restrict_right_map]; rfl

theorem bal_overlap {Y Z : A} (U : Sb (S X (j Y))) (V : Sb (S X (j Z))) :
    (S.restrict j).overlap (B := Y) (X := Z) U V = S.overlap U V := by
  unfold overlap
  rw [bal_sub, bal_sub, bal_swap]

variable {S j} [Measured H] [Abel K] [Measured K] [Abel A] [Measured A]
  (hj : j.toAF.Scales 1)
include hj

theorem bal_measured (h : S.IsMeasured) : (S.restrict j).IsMeasured where
  left_exact X := hj.exact.seq (h.left_exact X)
  right_exact Y := (h.right_exact (j Y)).of_iso (S.restrictRightAI j Y).symm
  len_mul X Y := (h.len_mul X (j Y)).trans (by rw [hj.len_eq])

variable {Y : A} {D : Sb (S X (j Y))} {y η : ℝ}

theorem Balanced.restrict (h : S.Balanced D y η) :
    (S.restrict j).Balanced (X := Y) D y η := by
  intro B U
  rw [bal_overlap, ← hj.len_eq B]
  exact h _ U

theorem Balanced.project {W Z : A} {ε : ℝ} {f : Mor (Y ⊗ₒ W) Z}
    (h : S.Balanced D y η) (hf : Projects (len A) f y ε)
    (hc : S.Coherent) (hm : S.IsMeasured) :
    (len H).sb ((S.right (j W)).sub D ⊓
      (((S.restrict j).assoc X Y W).hom ≫ₐ S.map (aid X) (j.map f)).ker) ≤
      (η + len H X * ε) * len A W := by
  rw [← bal_sub]
  exact hf.action (hc.restrict j) (bal_measured hj hm) (h.restrict hj)

end OAI.NumberTheory.Langlands.ActionA
