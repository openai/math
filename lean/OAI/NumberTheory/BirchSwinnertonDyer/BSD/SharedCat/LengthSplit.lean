module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Split gaps

Given complemented subobjects A, B, any complement of A can be moved
to a complement of B, through distance at most the gap between A and B.
Consequently the set of complemented subobjects is closed in the complete
case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- Correct the idempotent p to have the image of q. -/
def adjustProj (p q : X ⟶ X) : X ⟶ X :=
  (p ≫ q) + (q ≫ (𝟙 X - p) ≫ q)

section

open Subobject

variable (p : X ⟶ X) {q : X ⟶ X} (hq : q ≫ q = q)
include hq

lemma comp_adjustProj : q ≫ adjustProj p q = q := by
  rw [adjustProj, Preadditive.comp_add, ← Category.assoc q q, hq,
    Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, hq,
    add_sub_cancel]

lemma adjustProj_comp : adjustProj p q ≫ q = adjustProj p q := by
  simp only [adjustProj, Preadditive.add_comp, Category.assoc, hq]

lemma adjustProj_idem : adjustProj p q ≫ adjustProj p q = adjustProj p q :=
  calc
    _ = (adjustProj p q ≫ q) ≫ adjustProj p q := by rw [adjustProj_comp p hq]
    _ = _ := by rw [Category.assoc, comp_adjustProj p hq, adjustProj_comp p hq]

lemma image_adjustProj : imageSubobject (adjustProj p q) = imageSubobject q :=
  le_antisymm
    ((image_le_image_idem_iff _ hq).mpr (adjustProj_comp p hq))
    ((image_le_image_idem_iff _ (adjustProj_idem p hq)).mpr (comp_adjustProj p hq))

end

lemma adjustProj_cross_left {p : X ⟶ X} (hp : p ≫ p = p) (q : X ⟶ X) :
    (𝟙 X - p) ≫ adjustProj p q = (𝟙 X - p) ≫ (q ≫ (𝟙 X - p)) ≫ q := by
  rw [adjustProj, Preadditive.comp_add, ← Category.assoc _ p,
    Preadditive.sub_comp, hp, Category.id_comp, sub_self, zero_comp, zero_add,
    Category.assoc]

lemma adjustProj_cross_right {p q : X ⟶ X} (hp : p ≫ p = p) (hq : q ≫ q = q) :
    (𝟙 X - adjustProj p q) ≫ p = (𝟙 X - q) ≫ (p ≫ (𝟙 X - q)) ≫ p := by
  have e : adjustProj p q = q + ((𝟙 X - q) ≫ p ≫ q) := by
    rw [adjustProj, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      hq, Preadditive.sub_comp, Category.id_comp]
    abel
  rw [e, ← sub_sub, Preadditive.sub_comp, Category.assoc, Category.assoc]
  conv_rhs =>
    rw [Category.assoc, Preadditive.sub_comp _ _ p, Category.id_comp,
      Preadditive.comp_sub, hp, Preadditive.comp_sub]

namespace Len

open Subobject

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len C M)
variable {p q : X ⟶ X}

/-- Rank gap of idempotents in terms of directed gaps of images and kernels. -/
lemma rk_sub_idem (hp : p ≫ p = p) (hq : q ≫ q = q) :
    L.rk (p - q) =
      L.defect (imageSubobject p) (imageSubobject q) +
      L.defect (kernelSubobject p) (kernelSubobject q) := by
  have e : imageSubobject (p - q) ⊓ kernelSubobject q =
      imageSubobject (p ≫ (𝟙 X - q)) := by
    apply le_antisymm
    · set S := imageSubobject (p - q) ⊓ kernelSubobject q
      have hS : S.push (𝟙 X - q) = S := by
        change imageSubobject (S.arrow ≫ (𝟙 X - q)) = S
        rw [Preadditive.comp_sub, Category.comp_id, le_kernel_iff.mp
          (show S ≤ kernelSubobject q from inf_le_right), sub_zero, image_arrow]
      rw [← hS]
      refine (push_mono _ inf_le_left).trans_eq ?_
      rw [← image_comp, Preadditive.sub_comp, Preadditive.comp_sub q, hq,
        Category.comp_id, sub_self, sub_zero]
    · refine le_inf ?_ ?_
      · have e' : p ≫ (𝟙 X - q) = p ≫ (p - q) := by
          rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, hp]
        rw [e', image_comp]
        exact push_le_image ..
      · rw [image_le_kernel_iff, Category.assoc, Preadditive.sub_comp, Category.id_comp,
          hq, sub_self, comp_zero]
  have e' : (p - q) ≫ q = -((𝟙 X - p) ≫ q) := by
    rw [Preadditive.sub_comp, hq, Preadditive.sub_comp, Category.id_comp, neg_sub]
  rw [← L.size_inf_add_rk_comp (p - q) q, e, size_imageSubobject, e', rk_neg,
    rk_comp_eq_defect, kernel_id_sub_of_idem hq, rk_comp_eq_defect, image_id_sub_of_idem hp]

lemma rk_sub_splitProj {A A' B B' : Subobject X} (ha : IsCompl A A') (hb : IsCompl B B') :
    L.rk (splitProj ha - splitProj hb) = L.defect A B + L.defect A' B' := by
  rw [rk_sub_idem _ (splitProj_idem ha) (splitProj_idem hb)]
  simp

variable [IsOrderedAddMonoid M]

lemma defect_kernel_adjustProj (hp : p ≫ p = p) (q : X ⟶ X) :
    L.defect (kernelSubobject p) (kernelSubobject (adjustProj p q)) ≤
      L.defect (imageSubobject q) (imageSubobject p) := by
  rw [← image_id_sub_of_idem hp, ← rk_comp_eq_defect, ← kernel_id_sub_of_idem hp,
    ← rk_comp_eq_defect, adjustProj_cross_left hp]
  exact (L.rk_comp_le_right ..).trans (L.rk_comp_le_left ..)

lemma defect_kernel_adjustProj_left (hp : p ≫ p = p) (hq : q ≫ q = q) :
    L.defect (kernelSubobject (adjustProj p q)) (kernelSubobject p) ≤
      L.defect (imageSubobject p) (imageSubobject q) := by
  rw [← image_id_sub_of_idem (adjustProj_idem p hq), ← rk_comp_eq_defect,
    ← kernel_id_sub_of_idem hq, ← rk_comp_eq_defect, adjustProj_cross_right hp hq]
  exact (L.rk_comp_le_right ..).trans (L.rk_comp_le_left ..)

lemma rk_sub_adjustProj (hp : p ≫ p = p) (hq : q ≫ q = q) :
    L.rk (p - adjustProj p q) ≤
      L.defect (imageSubobject p) (imageSubobject q) +
      L.defect (imageSubobject q) (imageSubobject p) := by
  rw [L.rk_sub_idem hp (adjustProj_idem p hq), image_adjustProj p hq]
  exact add_le_add le_rfl (L.defect_kernel_adjustProj hp q)

lemma exists_compl_close {A A' B : Subobject X} (ha : IsCompl A A') (hb : IsComplemented B) :
    ∃ B', IsCompl B B' ∧ L.defect A' B' ≤ L.defect B A ∧ L.defect B' A' ≤ L.defect A B := by
  obtain ⟨B', hb⟩ := hb
  have hp := splitProj_idem ha
  have hq := splitProj_idem hb
  refine ⟨kernelSubobject (adjustProj (splitProj ha) (splitProj hb)), ?_, ?_, ?_⟩
  · simpa only [image_adjustProj _ hq, image_splitProj] using
      isCompl_image_kernel (adjustProj_idem (splitProj ha) hq)
  · simpa only [kernel_splitProj, image_splitProj] using
      L.defect_kernel_adjustProj hp (splitProj hb)
  · simpa only [kernel_splitProj, image_splitProj] using L.defect_kernel_adjustProj_left hp hq

end Len

open Filter Topology
open scoped ENNReal

/-- If a closed relation admits a nonexpansive lifting property on its
domain, that domain is closed, provided the target is complete. -/
lemma isClosed_of_lift {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    [CompleteSpace β] (R : α → β → Prop) (hc : IsClosed {p : α × β | R p.1 p.2})
    (h : ∀ ⦃x x' y⦄, R x y → (∃ y', R x' y') → ∃ y', R x' y' ∧ edist y y' ≤ edist x x') :
    IsClosed {x | ∃ y, R x y} := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨φ, hφ, hdist⟩ := hx.cauchySeq.subseq_mem fun n =>
    edist_mem_uniformity (show (0 : ℝ≥0∞) < 1 / 2 ^ n by
      rw [ENNReal.div_pos_iff]; exact ⟨by simp, by finiteness⟩)
  let S n := { y // R (u (φ n)) y }
  have step (n) (y : S n) : ∃ y' : S (n + 1), edist y.val y'.val ≤ 1 / 2 ^ n := by
    obtain ⟨y', hy, hd⟩ := h y.property (hu (φ (n + 1)))
    rw [edist_comm (u _)] at hd
    exact ⟨⟨y', hy⟩, hd.trans (le_of_lt (hdist n))⟩
  obtain ⟨b, hb⟩ := hu (φ 0)
  let v : ∀ n, S n := Nat.rec ⟨b, hb⟩ fun n y => (step n y).choose
  have hv : CauchySeq (fun n => (v n).val) :=
    cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top fun n =>
      (step n (v n)).choose_spec
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨y, hc.mem_of_tendsto ((hx.comp hφ.tendsto_atTop).prodMk_nhds hy)
    (Eventually.of_forall fun n => (v n).property)⟩

lemma isClosed_isCompl {α : Type*} [TopologicalSpace α] [Lattice α] [BoundedOrder α]
    [TopologicalLattice α] [T2Space α] :
    IsClosed {p : α × α | IsCompl p.1 p.2} := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, _root_.Set.ofPred_and]
  exact (isClosed_eq continuous_inf continuous_const).inter
    (isClosed_eq continuous_sup continuous_const)

open Subobject

variable {p q : X ⟶ X} {A A' B B' : Subobject X}

section Real

variable [Length C]

lemma rk_sub_idem (hp : p ≫ p = p) (hq : q ≫ q = q) :
    rk (p - q) = dirDist (imageSubobject p) (imageSubobject q) +
      dirDist (kernelSubobject p) (kernelSubobject q) := by
  rw [dirDist_eq_defect, dirDist_eq_defect]
  exact (Length.std C).rk_sub_idem hp hq

lemma rk_sub_splitProj (ha : IsCompl A A') (hb : IsCompl B B') :
    rk (splitProj ha - splitProj hb) = dirDist A B + dirDist A' B' := by
  rw [dirDist_eq_defect, dirDist_eq_defect]
  exact (Length.std C).rk_sub_splitProj ha hb

lemma rk_sub_adjustProj (hp : p ≫ p = p) (hq : q ≫ q = q) :
    rk (p - adjustProj p q) ≤ dist (imageSubobject p) (imageSubobject q) := by
  rw [dist_eq_dirDist_add, dirDist_eq_defect, dirDist_eq_defect]
  exact (Length.std C).rk_sub_adjustProj hp hq

lemma exists_compl_dirDist_le (ha : IsCompl A A') (hb : IsComplemented B) :
    ∃ B', IsCompl B B' ∧ dirDist A' B' ≤ dirDist B A ∧ dirDist B' A' ≤ dirDist A B := by
  simp only [dirDist_eq_defect]
  exact (Length.std C).exists_compl_close ha hb

lemma exists_compl_dist_le (ha : IsCompl A A') (hb : IsComplemented B) :
    ∃ B', IsCompl B B' ∧ dist A' B' ≤ dist A B := by
  obtain ⟨B', hb, h, k⟩ := exists_compl_dirDist_le ha hb
  refine ⟨B', hb, ?_⟩
  rw [dist_comm A B, dist_eq_dirDist_add, dist_eq_dirDist_add]
  exact add_le_add h k

/-- With gap completeness, complemented subobjects form a closed set. -/
lemma isClosed_isComplemented [CompleteSpace (Subobject X)] :
    IsClosed {A : Subobject X | IsComplemented A} := by
  apply isClosed_of_lift IsCompl isClosed_isCompl
  intro A B A' ha hb
  obtain ⟨B', hb, h⟩ := exists_compl_dist_le ha hb
  exact ⟨B', hb, by rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal h⟩

end Real

section Extended

open scoped ERankMetric

variable [LengthInf C]

lemma erk_sub_idem (hp : p ≫ p = p) (hq : q ≫ q = q) :
    erk (p - q) = edefect (imageSubobject p) (imageSubobject q) +
      edefect (kernelSubobject p) (kernelSubobject q) :=
  (LengthInf.std C).rk_sub_idem hp hq

lemma erk_sub_splitProj (ha : IsCompl A A') (hb : IsCompl B B') :
    erk (splitProj ha - splitProj hb) = edefect A B + edefect A' B' :=
  (LengthInf.std C).rk_sub_splitProj ha hb

lemma erk_sub_adjustProj (hp : p ≫ p = p) (hq : q ≫ q = q) :
    erk (p - adjustProj p q) ≤ edist (imageSubobject p) (imageSubobject q) := by
  rw [edist_eq_edefect_add]
  exact (LengthInf.std C).rk_sub_adjustProj hp hq

lemma exists_compl_edefect_le (ha : IsCompl A A') (hb : IsComplemented B) :
    ∃ B', IsCompl B B' ∧ edefect A' B' ≤ edefect B A ∧ edefect B' A' ≤ edefect A B :=
  (LengthInf.std C).exists_compl_close ha hb

lemma exists_compl_edist_le (ha : IsCompl A A') (hb : IsComplemented B) :
    ∃ B', IsCompl B B' ∧ edist A' B' ≤ edist A B := by
  obtain ⟨B', hb, h, k⟩ := exists_compl_edefect_le ha hb
  refine ⟨B', hb, ?_⟩
  rw [edist_comm A B, edist_eq_edefect_add, edist_eq_edefect_add]
  exact add_le_add h k

lemma LengthInf.isClosed_isComplemented [CompleteSpace (Subobject X)] :
    IsClosed {A : Subobject X | IsComplemented A} :=
  isClosed_of_lift IsCompl isClosed_isCompl fun _ _ _ ha hb => exists_compl_edist_le ha hb

end Extended

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
