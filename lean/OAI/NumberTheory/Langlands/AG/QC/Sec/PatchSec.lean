module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.SpacePatch
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-!
# Vanishing is finitely tested
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

lemma QC.Sec.patch_nonvanishing {M : QC X} (h : M.IsBundle) (s : M.Sec) (x : X A) :
    PatchClosed (point x ⁻¹' s.nonvanishing) := by
  apply PatchClosed.of_basic ((s.isOpen_nonvanishing h).preimage (continuous_point _))
  obtain ⟨n,v,d,hd⟩ := (h x).exists_dual_basis
  have : point x ⁻¹' s.nonvanishing =
      ⋃ i, (PrimeSpectrum.basicOpen (d i (s.eval x)) : Set _) := by
    ext p
    rw [Set.mem_preimage,s.point_mem_nonvanishing h,Set.mem_iUnion]
    change _ ↔ ∃ i, d i (s.eval x) ∉ p.asIdeal
    constructor
    · rintro ⟨t,ht⟩
      by_contra! hx
      apply ht
      rw [← hd (s.eval x),map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact Ideal.mul_mem_right _ _ (hx i)
    · rintro ⟨i,hi⟩
      exact ⟨d i,hi⟩
  rw [this]
  exact isCompact_iUnion fun i => PrimeSpectrum.isCompact_basicOpen _

end OAI.NumberTheory.Langlands.AG
