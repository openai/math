module

public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C14.Dual.NCylinderDefs
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C03.NaryStrict
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C14.Dual.NCylinder

/-!
# Fee of tensor boxes

For n-ary tensors we use the tensor of quotient projections; it is onto even on models,
hence the mass of its target computes the fee of its dual range.
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual Function
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} [A.Tensor]

section binary

variable {B D : A.Bundle} {X : B.DCut} {Y : D.DCut}

theorem DGood.tens (hx : B.DGood X) (hy : D.DGood Y) :
    (B ⊗ᵦ D).DGood (X ⊗ᵈ Y) :=
  hx.good.cross hy.good

theorem DGood.cross (hx : B.DGood X) (hy : D.DGood Y) :
    (B ⊗ᵦ D).DGood (X.cross Y) :=
  hx.good.tens hy.good

theorem DClear.tens [A.Ntensor] (hx : B.DClear X) (hy : D.DClear Y) :
    (B ⊗ᵦ D).DClear (X ⊗ᵈ Y) :=
  hx.clear.cross hy.clear

theorem DClear.cross [A.Ntensor] (hx : B.DClear X) (hy : D.DClear Y) :
    (B ⊗ᵦ D).DClear (X.cross Y) :=
  hx.clear.tens hy.clear

variable (B D)

theorem fee_tens (hx : B.DGood X) (hy : D.DGood Y) :
    (B ⊗ᵦ D).fee (X ⊗ᵈ Y) = B.fee X * len Y + len X * D.fee Y :=
  B.mass_sub_price_cross D hx.good hy.good

theorem fee_tens_top (hx : B.DGood X) :
    (B ⊗ᵦ D).fee (X ⊗ᵈ ⊤) = B.fee X * D.rank + len X * D.mass := by
  rw [B.fee_tens D hx D.dgood_top, fee_top, DCut.len_top]
  rfl

theorem fee_top_tens (hy : D.DGood Y) :
    (B ⊗ᵦ D).fee (⊤ ⊗ᵈ Y) = B.mass * len Y + B.rank * D.fee Y := by
  rw [B.fee_tens D B.dgood_top hy, fee_top, DCut.len_top]
  rfl

theorem fee_cross (hx : B.DGood X) (hy : D.DGood Y) :
    (B ⊗ᵦ D).fee (X.cross Y) =
      (B ⊗ᵦ D).fee (X ⊗ᵈ ⊤) + (B ⊗ᵦ D).fee (⊤ ⊗ᵈ Y) -
      (B ⊗ᵦ D).fee (X ⊗ᵈ Y) := by
  rw [← DCut.cross_bot, ← DCut.bot_cross]
  let p := (B ⊗ᵦ D).price
  let m := (B ⊗ᵦ D).mass
  let u := ofDual X
  let v := ofDual Y
  change m - p (u ⊗ₛ v) =
    m - p (u ⊗ₛ ⊤) + (m - p (⊤ ⊗ₛ v)) - (m - p (u.cross v))
  have e : p (u.cross v) = p (u ⊗ₛ ⊤) + p (⊤ ⊗ₛ v) - p (u ⊗ₛ v) :=
    B.price_cross D hx.good hy.good
  rw [e]
  abel

end binary

variable {ι : Type*}

variable {B : ι → A.Bundle} {X : ∀ i, (B i).DCut}

set_option backward.isDefEq.respectTransparency false in
private theorem quotient_box [Finite ι] (h : ∀ i, (B i).DGood (X i)) :
    (tensor B).DGood (DCut.tensor X) ∧ (tensor B).fee (DCut.tensor X) =
      (tensor (fun i => (B i).quot (ofDual (X i)) (h i))).mass := by
  let f := Hom.tensor (fun i => (B i).proj (ofDual (X i)) (h i))
  have hf : Surjective f.obj :=
    Hom.tensor_surjective (fun i => ((B i).sat _).proj_surjective)
  have e : f.fiber.drange = DCut.tensor X := by
    simp [f]
  rw [← e]
  refine ⟨f.dgood_drange, ?_⟩
  rw [← Obj.Hom.dmap_top, f.fee_dmap hf (dgood_top _), fee_top]

theorem dgood_tensor [Finite ι] (h : ∀ i, (B i).DGood (X i)) :
    (tensor B).DGood (DCut.tensor X) :=
  (quotient_box h).1

section
variable [Fintype ι] (B)

theorem fee_tensor [DecidableEq ι] (h : ∀ i, (B i).DGood (X i)) :
    (tensor B).fee (DCut.tensor X) =
      ∑ i, (B i).fee (X i) * ∏ j ∈ Finset.univ.erase i, len (X j) := by
  rw [(quotient_box h).2, mass_tensor]
  simp_rw [fun i => (h i).mass_quot, fun j => (h j).rank_quot]

theorem fee_tensor_eq (h : ∀ i, (B i).DGood (X i)) :
    (tensor B).fee (DCut.tensor X) =
      (∑ i, (B i).fee (X i) / len (X i)) * len (DCut.tensor X) := by
  rw [(quotient_box h).2, mass_tensor_eq, rank_tensor, DCut.len_tensor]
  simp_rw [fun i => (h i).mass_quot, fun j => (h j).rank_quot]

theorem fee_tensor_le (h : ∀ i, (B i).DGood (X i)) (r : ι → ℝ)
    (hf : ∀ i, (B i).fee (X i) ≤ r i * len (X i)) :
    (tensor B).fee (DCut.tensor X) ≤ (∑ i, r i) * len (DCut.tensor X) := by
  classical
  rw [fee_tensor B h, DCut.len_tensor, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.mul_prod_erase _ _ hi, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf i) (Finset.prod_nonneg (fun _ _ => DCut.len_nonneg _))

end

theorem dclear_tensor [A.Ntensor] [Finite ι] (h : ∀ i, (B i).DClear (X i)) :
    (tensor B).DClear (DCut.tensor X) := by
  classical
  let := Fintype.ofFinite ι
  have hg := fun i => (h i).dgood
  apply (Neutral.tensor (fun i => (h i).neutral)).dclear (dgood_tensor hg)
  simp [fee_tensor B hg, fun i => (h i).fee_eq_zero]

section dcyl

variable [Finite ι] (B : ι → A.Bundle) (i : ι) {U : (B i).DCut}

theorem dgood_dcyl (h : (B i).DGood U) :
    (tensor B).DGood (dcyl (fun j => (B j).fiber) i U) := by
  rw [← (tensorSplit i B).dgood_dcomap, tensorSplit_fiber, dcomap_tensorSplit_dcyl]
  exact h.tens (dgood_top _)

theorem fee_dcyl (h : (B i).DGood U) :
    (tensor B).fee (dcyl (fun j => (B j).fiber) i U) =
      (B i).fee U * (tensor fun j : {j // j ≠ i} => B j.val).rank +
      len U * (tensor fun j : {j // j ≠ i} => B j.val).mass := by
  rw [← (tensorSplit i B).fee_dcomap, tensorSplit_fiber, dcomap_tensorSplit_dcyl]
  exact fee_tens_top _ _ h

theorem dclear_dcyl [A.Ntensor] (n : ∀ j, (B j).Neutral) (h : (B i).DClear U) :
    (tensor B).DClear (dcyl (fun j => (B j).fiber) i U) := by
  rw [← (tensorSplit i B).dclear_dcomap, tensorSplit_fiber, dcomap_tensorSplit_dcyl]
  exact h.tens (Neutral.tensor (fun _ => n _)).dclear_top

end dcyl

end OAI.NumberTheory.BSD.AC.Bundle
