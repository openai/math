module

public import OAI.CategoryTheory.Langlands.Prolongation.ProlongBasic
import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Embedded copy of the original category

In case of subobject completeness, `inc` is a full subcategory closed under
subobjects (hence also quotients).
-/

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal
open Filter

universe u

variable {C : Ac.{u}} [Abel C] [Measured C]


namespace SeqA

private theorem factor_const [LengthComplete C] {A : C} {X : SeqA C}
    (f : Mor X (const C A)) (hf : f.Monic) :
    ∃ (T : Sb A) (g : Mor X (const C T.obj)),
      g ≫ₐ (const C).map T.incl = f ∧ ENNReal.ofReal ((len C).sb T) ≤ length C X := by
  let u i : Mor (ev i X) A := (ev i).map f
  have hu i : (u i).Monic := shape.monic_iff.mp hf i
  have hu' {i j} (h : i ≤ j) : tr X h ≫ₐ u j = u i := by
    rw [← natural h f]
    simp [u]
  let S i := (u i).range
  have hS : Monotone S := by
    intro i j h
    change (u i).range ≤ _
    rw [← hu' h]
    exact Mor.range_seq_le _ _
  let T := ⨆ i, S i
  let v i := T.lift (u i) (le_iSup S i)
  have hv i : v i ≫ₐ T.incl = u i := T.lift_incl ..
  let g : Mor X (const C T.obj) := shape.hom v fun i => by
    apply T.incl_monic.cancel.mp
    change (v i ≫ₐ aid _) ≫ₐ _ = (step X i ≫ₐ v (i+1)) ≫ₐ _
    rw [Mor.seq_aid, hv, Mor.seq_assoc, hv, ← hu' (Nat.le_succ i), tr_step]
  refine ⟨T,g,shape.ext hv,?_⟩
  have stage i : ENNReal.ofReal (rk (S i)) ≤ length C X := by
    refine le_trans ?_ (live_le_length X i)
    refine le_live X fun j h => ?_
    have hm : (tr X h).Monic := .of_seq (g := u j) (by rw [hu']; exact hu i)
    change ENNReal.ofReal ((len C).rk (u i)) ≤ _
    rw [(len C).rk_monic (hu i), (len C).rk_monic hm]
  have := RankMetric.supConvergenceClass (Sb A)
  exact le_of_tendsto
    (((ENNReal.continuous_ofReal.comp continuous_rk).tendsto T).comp (tendsto_atTop_iSup hS))
    (Eventually.of_forall stage)

end SeqA

namespace Prolongation

variable [Serre.Available.{u}]

theorem iso_of_monic {X Y : Prolongation C} {f : Mor X Y} (hf : f.Monic)
    (hfin : length C Y ≠ ∞) (h : length C Y ≤ length C X) : f.IsIso := by
  have he := (length C).add ⟨hf,f.exact_range,f.range.proj_epic⟩
  have eq := h.antisymm ((length C).monic_le hf)
  have hl : length C f.range.quot = 0 := by
    apply le_antisymm _ zero_le
    rw [← ENNReal.add_le_add_iff_left hfin,eq,add_zero,← he]
    exact h
  have hz := (faithful C).eq_zero.mp hl
  exact hf.isIso (f.exact_range.epic_iff.mpr (hz.eq_to _))

theorem inc_sub_surj [LengthComplete C] {A : C} :
    Function.Surjective ((inc C).sub (X := A)) := by
  intro U
  change Sb (Q C (SeqA.const C A)) at U
  obtain ⟨V,rfl⟩ := (quotient C).sub_surj U
  obtain ⟨T,g,hg,hl⟩ := SeqA.factor_const V.incl V.incl_monic
  have hm : g.Monic := .of_seq (g := (SeqA.const C).map T.incl)
    (by rw [hg]; exact V.incl_monic)
  have h : ((Q C).map g).IsIso := iso_of_monic ((Q_exact C).map_monic hm)
    (by rw [length_Q, SeqA.length_const]; exact ENNReal.ofReal_ne_top)
    (by rw [length_Q, SeqA.length_const,length_Q]; exact hl)
  refine ⟨T,?_⟩
  change _ = ((Q C).map V.incl).range
  rw [← hg, AF.map_seq, h.epic.range_seq]
  rfl

theorem actual_of_monic [LengthComplete C] {A : C} {X : Prolongation C}
    (f : Mor X (inc C A)) (hf : f.Monic) :
    ∃ B, Nonempty (IsoA X (inc C B)) := by
  obtain ⟨T,hT⟩ := inc_sub_surj f.range
  exact ⟨T.obj,⟨hf.iso ((inc_exact C).map_monic T.incl_monic) hT.symm⟩⟩

theorem actual_of_epic [LengthComplete C] {A : C} {X : Prolongation C}
    (f : Mor (inc C A) X) (hf : f.Epic) :
    ∃ B, Nonempty (IsoA X (inc C B)) := by
  obtain ⟨T,hT⟩ := inc_sub_surj f.ker
  have h := inc_exact C T.short
  exact ⟨T.quot,⟨hf.iso h.epic (hT.symm.trans h.exact.range)⟩⟩

end Prolongation
end OAI.CategoryTheory.Langlands
