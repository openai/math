module

public import OAI.NumberTheory.Langlands.FRep.Germ
public import OAI.NumberTheory.Langlands.FRep.SelmerTransfer
import OAI.NumberTheory.Langlands.SelmerRestriction
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Embedding and descent in a common germ space
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalRing k]

open Topology Filter

variable (X : FRep k G) [IsTopologicalGroup G] {H : Type} [Group H] [TopologicalSpace H]

private theorem coboundary_of_eventually [CompactSpace G] [CharZero k]
    (c : X.Z1) (x : X) (hx : ∀ᶠ g in 𝓝 1, c g = X.ρ g x - x) :
    ∃ y, ∀ g, c g = X.ρ g y - y := by
  let U : Subgroup G :=
    { carrier := {g | c g = X.ρ g x - x}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        simp only [Set.mem_ofPred] at *
        rw [c.map_mul, hg, hh, map_mul, Module.End.mul_apply, map_sub]
        abel
      inv_mem' := by
        intro g hg
        simp only [Set.mem_ofPred] at *
        rw [c.map_inv, hg, map_sub, ← Module.End.mul_apply, ← map_mul]
        simp }
  have hu : IsOpen (U : Set G) := U.isOpen_of_mem_nhds hx
  have := U.quotient_finite_of_isOpen hu
  have : U.subtype.range.FiniteIndex := by
    simpa [Subgroup.finiteIndex_iff_finite_quotient]
  exact coboundary_of_restrict X.ρ c c.map_mul U.subtype x (fun g => g.2)

lemma germH1_injective [CompactSpace G] [CharZero k] : Function.Injective X.germH1 := by
  rw [injective_iff_map_eq_zero]
  intro z
  induction z using H1.inductionOn with
  | mk c =>
    rw [germH1_mkH1, germ_eq_zero, mkH1_eq_zero]
    rintro ⟨x,hx⟩
    exact X.coboundary_of_eventually c x hx

omit [IsTopologicalGroup G] in
lemma atGerm_injective [CompactSpace H] [IsTopologicalGroup H] [CharZero k]
    (i : H →* G) (hi : IsOpenEmbedding i) :
    Function.Injective (X.atGerm i hi) :=
  (X.locGerm i hi).symm.injective.comp (X.comp i).germH1_injective

/-- In the common germ space, corestriction is the trace (sum over cosets). -/
lemma germH1_cor (i : H →* G) (hi : IsOpenEmbedding i) [i.range.FiniteIndex]
    (z : (X.comp i).H1) :
    X.germH1 (X.corH1 i hi z) =
      ∑ᶠ r : G ⧸ i.range, X.germRep r.out (X.atGerm i hi z) := by
  induction z using H1.inductionOn with
  | mk c =>
    obtain ⟨j,hj⟩ := hi.injective.hasLeftInverse
    let c' : G → X := c ∘ j
    have hg : X.atGerm i hi ((X.comp i).mkH1 c) = X.germ c' := by
      apply (X.bijective_resGerm i hi).1
      rw [resGerm_atGerm, germH1_mkH1, resGerm_germ]
      congr 1
      funext h
      change c h = c (j (i h))
      rw [hj]
    let := Fintype.ofFinite (G ⧸ i.range)
    have hsum : (X.corZ1 i hi c : G → X) =
        ∑ r : G ⧸ i.range, fun g => corTerm i X c g r := by
      funext g
      rw [corZ1_apply, finsum_eq_sum_of_fintype, Finset.sum_apply]

    rw [corH1_mkH1, germH1_mkH1, hsum, map_sum, hg, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [germRep_germ]
    apply X.germ_congr
    filter_upwards [eventually_smul_coset i hi r 1] with g he
    rw [one_smul] at he
    have hs := step_spec i g r
    rw [he, ← mul_assoc] at hs
    change corTerm i X c g r = _
    rw [← hs]
    change X.ρ _ (c _) = X.ρ _ (c (j _))
    rw [he, hj]

lemma descends_of_fixed [IsTopologicalGroup H] [CompactSpace H] [CharZero k]
    (i : H →* G) (hi : IsOpenEmbedding i) [i.range.FiniteIndex]
    (z : (X.comp i).H1)
    (hz : ∀ g, X.germRep g (X.atGerm i hi z) = X.atGerm i hi z) :
    ∃ b, X.resH1 i hi.continuous b = z := by
  let := Fintype.ofFinite (G ⧸ i.range)
  let n : k := Fintype.card (G ⧸ i.range)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨n⁻¹ • X.corH1 i hi z, ?_⟩
  apply X.atGerm_injective i hi
  rw [atGerm_res, map_smul, germH1_cor, finsum_eq_sum_of_fintype]
  simp_rw [hz]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  exact inv_smul_smul₀ hn _

end OAI.NumberTheory.Langlands.FRep
