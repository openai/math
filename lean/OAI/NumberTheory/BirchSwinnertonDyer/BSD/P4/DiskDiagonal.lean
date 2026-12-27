module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso.MIsoMore

/-!
# Diagonal description of the pole lattices

In an adapted de Rham basis the period matrix Λ becomes invertible over
B_dR⁺ after column scaling by powers of a uniformizer. This gives a diagonal
description of the transition between frames at an intervening leg,
including its relation to the de Rham jet in the upper frame.

We also prepare the elementary implications of diagonal type for upper and
lower bounds and determinant.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge Module

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Disk

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The diagonal iso with a weight function. -/
def factor (u : Sˣ) (w : κ → ℤ) : MIso κ κ S :=
  MIso.diagonal (fun i => u ^ w i)

lemma val_factor (u : Sˣ) (w : κ → ℤ) :
    (factor u w).val = Matrix.diagonal (fun i => ↑(u ^ w i)) :=
  rfl

lemma symm_factor (u : Sˣ) (w : κ → ℤ) :
    (factor u w).symm = factor u (-w) := by
  simp only [factor, MIso.symm_diagonal, Pi.neg_apply, zpow_neg]

lemma factor_mul (u v : Sˣ) (w : κ → ℤ) :
    factor (u*v) w = factor u w * factor v w := by
  simp only [factor, mul_zpow, MIso.diagonal_mul]

lemma map_factor (f : R →+* S) (u : Rˣ) (w : κ → ℤ) :
    (factor u w).map f = factor (Units.map f u) w := by
  simp only [factor, MIso.map_diagonal, map_zpow]

lemma smul_factor (u : Sˣ) (a : ℤ) (w : κ → ℤ) :
    (↑(u ^ a) : S) • (factor u w).val = (factor u (fun i => a + w i)).val := by
  rw [val_factor, val_factor]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, zpow_add, Units.val_mul, smul_eq_mul]
  split
  · rfl
  · rw [mul_zero]

lemma det_factor (u : Sˣ) (w : κ → ℤ) :
    (factor u w).val.det = ↑(u ^ (∑ i, w i)) := by
  rw [val_factor, Matrix.det_diagonal]
  generalize (Finset.univ : Finset κ) = t
  induction t using Finset.induction with
  | empty => simp
  | @insert i t ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, zpow_add, Units.val_mul, ih]

/-- Effective diagonal over the base ring (if weights nonnegative). -/
def weightDiag (s : R) (w : κ → ℤ) : Matrix κ κ R :=
  Matrix.diagonal (fun i => s ^ (w i).toNat)

omit [Fintype κ] in
lemma map_weightDiag (f : R →+* S) (s : R) (w : κ → ℤ) :
    (weightDiag s w).map f = weightDiag (f s) w := by
  simp only [weightDiag, Matrix.diagonal_map (map_zero f), map_pow]

lemma map_weightDiag_eq_factor {f : R →+* S} {u : Sˣ} {s : R} (h : f s = u)
    {w : κ → ℤ} (hw : ∀ i, 0 ≤ w i) :
    (weightDiag s w).map f = (factor u w).val := by
  rw [map_weightDiag, weightDiag, val_factor, h]
  exact congrArg Matrix.diagonal (funext fun i => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (hw i)])

/-- Elementary divisor description. -/
def DiagonalType (f : R →+* S) (u : Sˣ) (w : ι → ℤ) (A : MIso ι ι S) : Prop :=
  (u : S) ∈ Set.range f ∧
  ∃ D E : MIso ι ι R, A = D.map f * factor u w * E.map f

namespace DiagonalType

variable {f : R →+* S} {u : Sˣ} {w : ι → ℤ} {A : MIso ι ι S}

lemma of_unit (hA : A.Descends f) {s : R} (hs : IsUnit s) (hu : f s = u) :
    DiagonalType f u w A := by
  obtain ⟨A,rfl⟩ := hA
  obtain ⟨v,rfl⟩ := hs
  have hv : Units.map f v = u := Units.ext hu
  refine ⟨⟨_,hu⟩, A, (factor v w).symm, ?_⟩
  rw [MIso.map_symm, map_factor, hv, MIso.mul_mul_symm]

lemma symm (h : DiagonalType f u w A) : DiagonalType f u (-w) A.symm := by
  obtain ⟨hu,D,E,rfl⟩ := h
  refine ⟨hu, E.symm, D.symm, ?_⟩
  rw [MIso.symm_mul, MIso.symm_mul, MIso.map_symm, MIso.map_symm, symm_factor, MIso.mul_assoc]

lemma val (h : DiagonalType f u w A) {a : ℤ} (ha : ∀ i, 0 ≤ a + w i) :
    ((↑(u ^ a) : S) • A.val).Descends f := by
  obtain ⟨⟨s,hs⟩,D,E,rfl⟩ := h
  refine ⟨D.val * weightDiag s (fun i => a + w i) * E.val, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul,
    MIso.val_mul, MIso.val_mul, ← Matrix.smul_mul, ← Matrix.mul_smul,
    smul_factor, map_weightDiag_eq_factor hs ha, MIso.val_map, MIso.val_map]

lemma lower (h : DiagonalType f u w A) {a : ℤ} (ha : ∀ i, a ≤ w i) :
    ((↑(u ^ (-a)) : S) • A.val).Descends f :=
  h.val fun i => by have := ha i; omega

lemma upper (h : DiagonalType f u w A) {a : ℤ} (ha : ∀ i, w i ≤ a) :
    ((↑(u ^ a) : S) • A.inv).Descends f :=
  h.symm.val (a := a) fun i => by rw [Pi.neg_apply]; have := ha i; omega

lemma unit_det (h : DiagonalType f u w A) :
    ∃ v : Rˣ, (↑(u ^ (∑ i, w i)) : S) * A.inv.det = f v := by
  obtain ⟨_,D,E,e⟩ := h
  let a := D.val.det * E.val.det
  have ha : IsUnit a :=
    ((Matrix.isUnit_iff_isUnit_det _).mp D.isUnit_val).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp E.isUnit_val)
  have eq : f a * ↑(u ^ (∑ i, w i)) = A.val.det := by
    rw [map_mul, RingHom.map_det, RingHom.map_det, e, MIso.val_mul, MIso.val_mul,
      Matrix.det_mul, Matrix.det_mul, det_factor, mul_right_comm]
    rfl
  refine ⟨ha.unit⁻¹, (ha.map f).mul_left_cancel ?_⟩
  rw [← mul_assoc, eq, ← Matrix.det_mul, A.val_inv, Matrix.det_one, ← map_mul]
  change 1 = f (ha.unit.val * _)
  rw [Units.mul_inv, map_one]

end DiagonalType
end Disk

namespace MatRep

open Disk

variable {p : Nat.Primes} {X : LocalRep p ι}
  {b : Basis κ ℚ_[p] (DR (base p) X.V)} {w : κ → ℤ}

open scoped _root_.Matrix

namespace IsDR

variable (h : X.IsDR) (hb : DR.Adapted (K := base p) b w)
include hb

lemma lambda_mulVec_fil (c : κ → BDR p) (a : ℤ) :
    (∀ i, ((h.lambda b).val *ᵥ c) i ∈ BDR.fil p a) ↔
    ∀ i, c i ∈ BDR.fil p (a + w i) := by
  rw [val_lambda, ← col_sum, ← Periods.mem_fil_iff_col]
  exact hb.sum_mem_fil_iff a c

lemma lambda_mul_descends {α : Type} (N : Matrix κ α (BDR p)) :
    ((h.lambda b).val * N).Descends (incPlus p) ↔
    ∀ i j, N i j ∈ BDR.fil p (w i) := by
  have iff (j) :
      (∀ i, ((h.lambda b).val * N) i j ∈ Set.range (incPlus p)) ↔
      ∀ i, N i j ∈ BDR.fil p (w i) := by
    simpa only [zero_add, BDR.mem_fil_zero] using! h.lambda_mulVec_fil hb (N.col j) 0
  exact ⟨fun e i j => (iff j).mp (fun _ => e.entry ..) i,
    fun m => .of_entry fun i j => (iff j).mpr (fun _ => m ..) i⟩

private def tUnit (p : Nat.Primes) : (BDR p)ˣ := Units.mk0 _ (BDR.t_ne_zero p)

private lemma normalized {α : Type} (N : Matrix κ α (BDR p)) :
    ((h.lambda b * factor (tUnit p) w).val * N).Descends (incPlus p) ↔ N.Descends (incPlus p) := by
  rw [MIso.val_mul, Matrix.mul_assoc, h.lambda_mul_descends hb, val_factor]
  have cancel (k : ℤ) (z : BDR p) :
      (↑((tUnit p)^k) : BDR p) * z / BDR.t p ^ k = z := by
    rw [Units.val_zpow_eq_zpow_val]
    exact mul_div_cancel_left₀ z (zpow_ne_zero k (BDR.t_ne_zero p))
  simp only [Matrix.diagonal_mul, BDR.mem_fil, cancel]
  exact ⟨fun H => .of_entry H, fun H => H.entry⟩

lemma lambda_factor_descends {s : BDRPlus p} (hs : Associated s (BDRPlus.t p))
    {u : (BDR p)ˣ} (hu : incPlus p s = u) :
    (h.lambda b * factor u w).Descends (incPlus p) := by
  let D := h.lambda b * factor (tUnit p) w
  have hd : D.Descends (incPlus p) := by
    apply MIso.Descends.of_injective (BDRPlus.inj p)
    · rw [← Matrix.mul_one D.val]
      exact (normalized h hb _).mpr (.one _)
    · exact (normalized h hb D.inv).mp (by rw [D.val_inv]; exact .one _)
  obtain ⟨v,hv⟩ := hs.symm
  have e : u = tUnit p * Units.map (incPlus p) v := by
    apply Units.ext
    rw [← hu, ← hv, map_mul]; rfl
  rw [e, factor_mul, ← MIso.mul_assoc, ← map_factor]
  exact hd.mul (.of_map ..)

end IsDR

namespace IsFrame

variable {B C : MIso ι ι (Mer p)} {i j k : ℤ}

variable (hC : X.IsFrame j C) (hi : i < j) (hb : DR.Adapted (K := base p) b w)

include hb in
lemma diagonal (R : MIso ι ι (BDR p)) (hR : R.Descends (incPlus p))
    {s : BDRPlus p} (hs : Associated s (BDRPlus.t p)) {u : (BDR p)ˣ} (hu : incPlus p s = u) :
    ∃ K : MIso κ ι (BDRPlus p),
      (C.map (Mer.eval p i)).symm * R =
        (hC.jetIso hi b).map (incPlus p) * factor u w * K.map (incPlus p) := by
  obtain ⟨K,hK⟩ := (hC.tests.isDR.lambda_factor_descends hb hs hu).symm.mul hR
  refine ⟨K, ?_⟩
  rw [hK, map_jetIso, MIso.mul_assoc _ _ (factor u w), MIso.mul_assoc, MIso.mul_symm_mul]

section Transition

variable (hB : X.IsFrame k B) (hk : k ≤ i) {T : Matrix ι ι (AInf p)}
  (hT : T.map (Mer.of p) = C.inv * B.val)

include hT in
lemma transition_map (n : ℤ) :
    (T.map (legPlus p n)).map (incPlus p) =
      ((C.map (Mer.eval p n)).symm * B.map (Mer.eval p n)).val := by
  rw [MIso.val_mul, MIso.val_symm, MIso.inv_map, MIso.val_map, ← Matrix.map_mul, ← hT]
  exact Matrix.ext fun _ _ => (Mer.eval_of ..).symm

include hb hB hk hT

/-- Divisibility on each adapted row, at an intervening leg. -/
lemma dvd_jet_transition (l : κ) (m : ι) :
    BDRPlus.t p ^ (w l).toNat ∣ ((hC.jetIso hi b).inv * T.map (legPlus p i)) l m := by
  rcases le_or_gt 0 (w l) with h|h
  · rw [← BDR.mem_fil_nat, Int.toNat_of_nonneg h]
    let N := ((hC.jetIso hi b).inv * T.map (legPlus p i)).map (incPlus p)
    refine (hC.tests.isDR.lambda_mul_descends hb N).mp ?_ l m
    unfold N
    rw [Matrix.map_mul, transition_map hT, ← MIso.inv_map, map_jetIso]
    rw [MIso.inv_mul, MIso.inv_symm, MIso.val_mul, MIso.val_symm,
      Matrix.mul_assoc, MIso.val_inv_mul, MIso.val_inv_mul]
    exact (hB.high hk).val
  · rw [Int.toNat_of_nonpos h.le, pow_zero]
    exact one_dvd _

/-- Diagonal form over B_dR⁺. -/
lemma jet_transition_diagonal (hw : ∀ l, 0 ≤ w l)
    {s : BDRPlus p} (hs : Associated s (BDRPlus.t p)) :
    ∃ K : MIso κ ι (BDRPlus p),
      T.map (legPlus p i) = (hC.jetIso hi b).val * weightDiag s w * K.val := by
  have sne : s ≠ 0 := hs.ne_zero_iff.mpr (BDRPlus.irreducible_t p).ne_zero
  let u := Units.mk0 (incPlus p s) ((map_ne_zero_iff _ (BDRPlus.inj p)).mpr sne)
  have hu : incPlus p s = u := rfl
  obtain ⟨K,e⟩ := hC.diagonal hi hb _ (hB.high hk) hs hu
  refine ⟨K, Matrix.map_injective (f := incPlus p) (BDRPlus.inj p) ?_⟩
  dsimp only
  rw [transition_map hT, e, Matrix.map_mul, Matrix.map_mul, map_weightDiag_eq_factor hu hw]
  rfl

end Transition

end IsFrame

/-- Family of diagonal descriptions with respect to a unit of Mer. -/
def EverywhereDiagonal (u : (Mer p)ˣ) (w : ι → ℤ) (A : MIso ι ι (Mer p)) : Prop :=
  ∀ i, DiagonalType (incPlus p) (Units.map (Mer.eval p i) u) w (A.map (Mer.eval p i))

namespace IsFrame

variable {B C : MIso ι ι (Mer p)} {k j : ℤ} (hC : X.IsFrame j C)
  {b : Basis ι ℚ_[p] (DR (base p) X.V)} {w : ι → ℤ} (hb : DR.Adapted (K := base p) b w)
include hC hb

lemma everywhere : EverywhereDiagonal (Mer.dUnit p j) w C.symm := by
  intro i
  rw [MIso.map_symm]
  have e : incPlus p (legPlus p i (AInf.d p j)) =
      ((Units.map (Mer.eval p i) (Mer.dUnit p j) : (BDR p)ˣ)).val := by
    rw [Units.coe_map, Mer.val_dUnit]
    exact (Mer.eval_of p i _).symm
  rcases lt_or_ge i j with h|h
  · obtain ⟨K,hK⟩ := hC.diagonal h hb 1 (.one _) (legPlus_d_assoc p h) e
    rw [MIso.mul_one] at hK
    exact ⟨⟨_,e⟩, _, K, hK⟩
  · exact .of_unit (hC.high h).symm (legPlus_d_unit p h) e

lemma everywhere_transition (hB : X.IsFrame k B) (hkj : k ≤ j) :
    EverywhereDiagonal (Mer.xiProdUnit p k j) w (C.symm * B) := by
  intro i
  rw [MIso.map_mul, MIso.map_symm]
  have e : incPlus p (legPlus p i (AInf.xiProd p k j)) =
      ((Units.map (Mer.eval p i) (Mer.xiProdUnit p k j) : (BDR p)ˣ)).val := by
    rw [Units.coe_map, Mer.val_xiProdUnit]
    exact (Mer.eval_of p i _).symm
  by_cases hm : i ∈ Finset.Ico k j
  · obtain ⟨hk,hj⟩ := Finset.mem_Ico.mp hm
    obtain ⟨K,hK⟩ := hC.diagonal hj hb _ (hB.high hk) (legPlus_xiProd_assoc p hk hj) e
    exact ⟨⟨_,e⟩, _, K, hK⟩
  refine .of_unit ?_ (legPlus_xiProd_unit p hm) e
  rcases lt_or_ge i k with h|h
  · have t := hC.tests.isDR.isPeriods b
    exact (hC.low t (h.trans_le hkj)).trans (hB.low t h).symm
  · have g : j ≤ i := le_of_not_gt (fun t => hm (Finset.mem_Ico.mpr ⟨h,t⟩))
    exact (hC.high g).symm.mul (hB.high h)

end IsFrame
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
