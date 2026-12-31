module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Split

/-!
## Color cell decompositions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open _root_.MeasureTheory

namespace Color.Valid

open MeasureTheory.Langlands

variable {F : GField} {c : t.Color F} {B C : Box L} {w : ℝ} {s r : Set F.G} (hc : c.Valid)
include hc

lemma rk_cell : rk (c.cell B w s) = (t.S B w).rank * (haarProb F.G).real s := hc.rank ..

lemma mono_cell : Monotone (c.cell B w) := fun s r h =>
  sup_eq_right.mp (by rw [← hc.union, Set.union_eq_self_of_subset_left h])

lemma cell_empty : c.cell B w ∅ = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [hc.rk_cell, Sb.rk_bot, measureReal_empty, mul_zero]

lemma cell_univ : c.cell B w Set.univ = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  simp [hc.rk_cell, Bundle.rank, R.rank_eq_len]

lemma cell_inter : c.cell B w (s ∩ r) = c.cell B w s ⊓ c.cell B w r := by
  apply eq_of_le_of_rk_ge (le_inf (hc.mono_cell Set.inter_subset_left)
    (hc.mono_cell Set.inter_subset_right))
  apply le_of_eq
  rw [← add_right_inj (rk (c.cell B w s ⊔ c.cell B w r)), rk_sup_add_rk_inf, ← hc.union]
  simp only [hc.rk_cell, ← mul_add, measureReal_union_add_inter (μ := haarProb F.G) (s := s)
    r.toFinite.measurableSet]

lemma cell_disjoint (h : Disjoint s r) : Disjoint (c.cell B w s) (c.cell B w r) := by
  rw [disjoint_iff, ← hc.cell_inter, Set.disjoint_iff_inter_eq_empty.mp h, hc.cell_empty]

lemma cell_compl : IsCompl (c.cell B w s) (c.cell B w sᶜ) := by
  refine ⟨hc.cell_disjoint disjoint_compl_right, ?_⟩
  rw [codisjoint_iff, ← hc.union, Set.union_compl_self, hc.cell_univ]

lemma res_pull (ht : t.Valid) (h : C ≤ B) :
    (t.resG B C w).pull (c.cell B w s) = c.cell C w s := by
  have le (r) := Mor.push_le_iff.mp (hc.res w r h)
  have d : Disjoint (c.cell C w sᶜ) ((t.resG B C w).pull (c.cell B w s)) := by
    refine Disjoint.mono_left (le sᶜ) ?_
    rw [disjoint_iff, inf_comm, ← Mor.pull_inf, hc.cell_compl.inf_eq_bot]
    simpa using (ht.resG_monic h w).pull_push ⊥
  have eq := sup_inf_assoc_of_le (c.cell C w sᶜ) (le s)
  rwa [hc.cell_compl.sup_eq_top, top_inf_eq, d.eq_bot, sup_bot_eq] at eq

lemma cell_partition (ht : t.Valid) {a : Finset (FBand L)}
    (hs : FBand.Partition a B.band.lo B.band.hi) :
    a.sup (fun I => (t.resG B (B.withBand I) w).push (c.cell (B.withBand I) w s)) = c.cell B w s := by
  apply eq_of_le_of_rk_ge (Finset.sup_le fun _ hi => hc.res w s (subdiv_le hs hi))
  rw [hc.rk_cell, ht.rankS]
  change _ ≤ R.rank (_ : (t.S B w).Cut).obj
  rw [ht.subdiv_rank hs]
  simp only [hc.rank, ht.rankS, ← Finset.sum_mul, ← Finset.mul_sum, subdiv_mass hs, le_refl]

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
