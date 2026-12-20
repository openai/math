module
public import OAI.NumberTheory.BSD.AG.Pos.PDD
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# PDD and PD

For a PSD real width in scope J, PDD is equivalent to PD on
the divided part of J. Each PD valid width has a diagonal
valid PD minorant with PDD difference. (For PDD widths, one
can analogously extract a diagonal valid PDD minorant.)
-/

public section
namespace OAI.NumberTheory.BSD
open scoped ComplexOrder

variable {I J : Scope} {W V : Width}

theorem FMat.PD.exists_rat_smul_proj_le (h : W.PD J) :
    ∃ ε : ℚ, 0 < ε ∧ ε • projW J ≤ W := by
  obtain ⟨δ, hd, hl⟩ := h.exists_smul_proj_le
  obtain ⟨ε, he, he'⟩ := exists_rat_btwn hd
  refine ⟨ε, by exact_mod_cast he, le_trans ?_ hl⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr he'.le) (FMat.proj_nonneg _)

theorem FMat.PD.pdd_of_subset (h : W.PD I) (hs : divPart J ⊆ I) : PDD J W := by
  obtain ⟨ε, he, hl⟩ := h.exists_rat_smul_proj_le
  refine ⟨ε, he, le_trans ?_ hl⟩
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_le_smul_of_nonneg_left (FMat.proj_le_proj hs) (by positivity)

theorem FMat.PD.pdd (h : W.PD J) : PDD J W :=
  h.pdd_of_subset (divPart_subset J)

private theorem pd_qproj (J : Scope) {ε : ℚ} (he : 0 < ε) :
    (ε • projW J).PD J := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact FMat.PD.proj.smul (by positivity)

namespace PDD

theorem nonneg (h : PDD J W) : 0 ≤ W :=
  let ⟨_, he, hl⟩ := h
  (pd_qproj _ he).nonneg.trans hl

theorem pd_divPart (h : PDD J W) :
    (W.restrict (divPart J) (divPart J)).PD (divPart J) :=
  let ⟨_, he, hl⟩ := h
  (pd_qproj _ he).restrict_of_le hl

theorem pd (h : PDD J W) (hw : W.In J) (hd : AllDiv J) : W.PD J := by
  simpa only [hd.divPart_eq, hw.restrict_eq] using h.pd_divPart

theorem add_nonneg (h : PDD J W) (hv : 0 ≤ V) : PDD J (W+V) :=
  h.mono (le_add_of_nonneg_right hv)

theorem add (h : PDD J W) (hv : PDD J V) : PDD J (W+V) :=
  h.add_nonneg hv.nonneg

theorem of_subset (h : PDD I W) (hs : divPart J ⊆ divPart I) : PDD J W :=
  let ⟨_, he, hl⟩ := h
  ((pd_qproj _ he).pdd_of_subset hs).mono hl

end PDD

theorem pdd_iff_pd (hw : W.In J) (hd : AllDiv J) :
    PDD J W ↔ W.PD J :=
  ⟨fun h => h.pd hw hd, FMat.PD.pdd⟩

private theorem ordinary_of_mem_sdiff {i : Axis} (hs : divPart J ⊆ I)
    (hj : i ∈ J) (hi : i ∉ I) : i.div = false :=
  Bool.eq_false_iff.mpr fun hd => hi (hs (mem_divPart.mpr ⟨hj, hd⟩))

theorem RealWidthIn.split_ordinary (hw : RealWidthIn J W) (hd : divPart J ⊆ I) :
    W.restrict I I + W.restrict (J \ I) (J \ I) = W := by
  ext i j : 2
  rw [FMat.add_apply, FMat.restrict_apply, FMat.restrict_apply]
  by_cases hz : W i j = 0
  · simp [hz]
  have hi : i ∈ J := by_contradiction fun h => hz (hw.2.1 h)
  have hj : j ∈ J := by_contradiction fun h => hz (hw.2.2 h)
  have he : i ∈ I ↔ j ∈ I := by
    constructor
    · intro him
      by_contra hjm
      apply hz
      rw [← hw.1.herm, FMat.star_apply, hw.1.ordinary (ordinary_of_mem_sdiff hd hj hjm)
        (fun e => hjm (e.symm ▸ him)), star_zero]
    · intro hjm
      by_contra him
      exact hz (hw.1.ordinary (ordinary_of_mem_sdiff hd hi him) (fun e => him (e.symm ▸ hjm)))
  by_cases hjm : j ∈ I <;> simp [he, hjm, hi, hj]

theorem RealWidthIn.pdd_iff (hw : RealWidthIn J W) :
    PDD J W ↔ 0 ≤ W ∧ (W.restrict (divPart J) (divPart J)).PD (divPart J) := by
  refine ⟨fun h => ⟨h.nonneg, h.pd_divPart⟩, fun ⟨hn, hp⟩ => ?_⟩
  rw [← hw.split_ordinary (Finset.Subset.refl _)]
  exact (hp.pdd_of_subset (Finset.Subset.refl _)).add_nonneg
    ((FMat.nonneg_iff.mp hn).restrict _).nonneg

theorem GoodWidth.diagonal_sdiff (h : GoodWidth W) (hn : 0 ≤ W) (hd : divPart J ⊆ I) :
    DiagonalWidth (W.restrict (J \ I) (J \ I)) := by
  refine ⟨h.restrict _, ?_, ((FMat.nonneg_iff.mp hn).restrict _).nonneg⟩
  intro i j he
  rw [FMat.restrict_apply]
  split
  · rename_i hm
    obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp hm.1
    exact h.ordinary (ordinary_of_mem_sdiff hd hi hi') he
  · rfl

theorem PDD.exists_diagonal (h : PDD J W) :
    ∃ D : Width, DiagonalWidth D ∧ D.PD (divPart J) ∧ PDD J (W-D) := by
  obtain ⟨q, hq, hl⟩ := h
  have hh := half_pos hq
  have hd := allDiv_divPart J
  have hp := pd_qproj (divPart J) hh
  refine ⟨_, ⟨((GoodWidthIn.proj hd).qsmul hd _).1, ?_, hp.nonneg⟩, hp, _, hh, ?_⟩
  · intro i j hij
    simp [projW, FMat.proj_apply, hij]
  · rwa [le_sub_iff_add_le, ← add_smul, add_halves]

theorem GoodWidth.exists_diagonal_pd (h : GoodWidth W) (hp : W.PD J) :
    ∃ D : Width, DiagonalWidth D ∧ D.PD J ∧ PDD J (W-D) := by
  let I := divPart J
  let H := W.restrict I I
  let K := W.restrict (J \ I) (J \ I)
  have hw : H + K = W :=
    RealWidthIn.split_ordinary ⟨h.toRealWidth, hp.supp⟩ (Finset.Subset.refl _)
  have hh : PDD J H :=
    (hp.restrict (divPart_subset J)).pdd_of_subset (Finset.Subset.refl _)
  obtain ⟨D, hd, hpd, he⟩ := hh.exists_diagonal
  have hk : K.PD (J \ I) := hp.restrict Finset.sdiff_subset
  refine ⟨D + K, hd.add (h.diagonal_sdiff hp.nonneg (Finset.Subset.refl _)), ?_, ?_⟩
  · simpa only [I, Finset.union_sdiff_of_subset (divPart_subset J)] using hpd.add_union hk
  · rwa [← hw, add_sub_add_right_eq_sub]

end OAI.NumberTheory.BSD
