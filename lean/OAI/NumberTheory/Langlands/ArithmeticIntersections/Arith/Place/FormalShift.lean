module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsTail
public import OAI.NumberTheory.Langlands.FB.FBIso

/-!
# Trivializing shifts over formal completions

The formal bundle of a shift identifies canonically (given a central
parameter choice) with the original. Via these identifications,
transition maps are the central parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central] {a b c : ℝ}

/-- Trivialize a shift on one tail. -/
def tailTriv (a d : ℝ) (X : R.C) : IsoA (v.tail d (v.shift a X)) (v.tail d X) :=
  (v.isTail_cut d _).iso
    (((v.isTail_cut d X).tensor_right (v.line a)).post
      (v.triv a (v.isLocal_reduce _ _ _)).hom_isIso)

theorem cut_tailTriv (a d : ℝ) (X : R.C) :
    v.cutTail d (v.shift a X) ≫ₐ (v.tailTriv a d X).hom =
      (v.shift a).map (v.cutTail d X) ≫ₐ (v.triv a (v.isLocal_reduce _ _ _)).hom :=
  IsTail.iso_hom ..

variable {X Y : R.C} [IsBundle X] [IsBundle Y]

theorem tailTriv_drop (a : ℝ) {d e : ℝ} (h : d ≤ e) (X : R.C) :
    v.tailDrop h (v.shift a X) ≫ₐ (v.tailTriv a d X).hom =
      (v.tailTriv a e X).hom ≫ₐ v.tailDrop h X := by
  apply (v.cutTail_epic _ _).cancel.mp
  rw [← Mor.seq_assoc, v.cut_tailDrop, v.cut_tailTriv,
    raₐ% (v.cut_tailTriv _ _ _),
    ← v.triv_nat a _ (v.isLocal_reduce _ _ _), ← Mor.seq_assoc, ← AF.map_seq, v.cut_tailDrop]

def formalTriv (a : ℝ) (X : R.C) [IsBundle X] :
    IsoA (v.formalObj (v.shift a X)) (v.formalObj X) :=
  FB.mkIso (fun d => v.torsSub.liftIso (v.tailTriv a d X)) (fun h => v.tailTriv_drop a h X)

theorem formalTriv_nat (a : ℝ) (f : Mor X Y) :
    v.formalMap ((v.shift a).map f) ≫ₐ (v.formalTriv a Y).hom =
      (v.formalTriv a X).hom ≫ₐ v.formalMap f := by
  refine FB.ext fun d => ?_
  change (v.tail d).map _ ≫ₐ (v.tailTriv _ _ _).hom =
    (v.tailTriv _ _ _).hom ≫ₐ (v.tail d).map _
  apply (v.cutTail_epic _ _).cancel.mp
  rw [← raₐ% (v.cutTail_nat d _), v.cut_tailTriv, raₐ% (v.cut_tailTriv _ _ _),
    ← Mor.seq_assoc, ← AF.map_seq, v.cutTail_nat, AF.map_seq, Mor.seq_assoc,
    v.triv_nat _ (v.isLocal_reduce _ _ _)]

theorem formalTriv_zero (X : R.C) [IsBundle X] :
    (v.formalTriv 0 X).hom = v.formalMap (v.shiftUnit X).hom := by
  refine FB.ext fun d => ?_
  change (v.tailTriv _ _ _).hom = (v.tail d).map _
  apply (v.cutTail_epic _ _).cancel.mp
  rw [v.cut_tailTriv, ← v.cutTail_nat, v.triv_zero, v.shiftUnit_nat]

theorem formalTriv_mul (h : a + b = c) (X : R.C) [IsBundle X] :
    v.formalMap (v.shiftMul h X).hom ≫ₐ (v.formalTriv c X).hom =
      (v.formalTriv b (v.shift a X)).hom ≫ₐ (v.formalTriv a X).hom := by
  refine FB.ext fun d => ?_
  change (v.tail d).map _ ≫ₐ (v.tailTriv _ _ _).hom =
    (v.tailTriv _ _ _).hom ≫ₐ (v.tailTriv _ _ _).hom
  apply (v.cutTail_epic _ _).cancel.mp
  rw [← raₐ% (v.cutTail_nat d _), v.cut_tailTriv, raₐ% (v.cut_tailTriv _ _ _),
    ← v.triv_nat b _ (v.isLocal_reduce _ _ _)]
  rw [← raₐ% (v.shiftMul_nat h _), v.triv_mul,
    ← Mor.seq_assoc, ← AF.map_seq]
  rw [← Mor.seq_assoc, ← AF.map_seq, v.cut_tailTriv]

theorem formalTriv_trans (h : a ≤ b) (X : R.C) [IsBundle X] :
    v.formalMap (v.trans a b X) ≫ₐ (v.formalTriv b X).hom =
      (v.formalTriv a X).hom ≫ₐ tau (b-a) _ := by
  refine FB.ext fun d => ?_
  change (v.tail d).map _ ≫ₐ (v.tailTriv _ _ _).hom =
    (v.tailTriv _ _ _).hom ≫ₐ v.forget.map (tau _ (v.tailT d X))
  apply (v.cutTail_epic _ _).cancel.mp
  rw [v.forget_tau (sub_nonneg.mpr h), ← raₐ% (v.cutTail_nat d _), v.cut_tailTriv,
    raₐ% (v.cut_tailTriv _ _ _), ← raₐ% (v.trans_nat _ _ _)]
  rw (transparency := .instances) [v.triv_param (add_sub_cancel a b) (sub_nonneg.mpr h)]

theorem formalTriv_lower (h : 0 ≤ a) (X : R.C) [IsBundle X] :
    v.formalMap (v.lower (-a) X) = (v.formalTriv (-a) X).hom ≫ₐ tau a _ := by
  simpa only [lower, zero_sub, neg_neg, formalTriv_zero, ← formalMap_seq] using
    v.formalTriv_trans (neg_nonpos.mpr h) X

theorem formalTriv_raise (h : 0 ≤ a) (X : R.C) [IsBundle X] :
    v.formalMap (v.raise a X) ≫ₐ (v.formalTriv a X).hom = tau a _ := by
  rw [raise, formalMap_seq, Mor.seq_assoc, v.formalTriv_trans h,
    ← Mor.seq_assoc, formalTriv_zero, ← formalMap_seq]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
