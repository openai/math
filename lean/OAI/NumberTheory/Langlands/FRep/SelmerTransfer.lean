module

public import OAI.NumberTheory.Langlands.FRep.SelmerMap
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Corestriction for open finite-index subgroups
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Topology Filter

variable {G H : Type} [Group G] [Group H] (i : H →* G)

/-- Transition cocycle for a transversal `r ↦ r.out`. -/
def step (g : G) (r : G ⧸ i.range) : H :=
  Function.invFun i ((g • r).out⁻¹ * (g * r.out))

lemma step_spec (g) (r) : i (step i g r) = (g • r).out⁻¹ * (g * r.out) := by
  apply Function.invFun_eq
  change _ ∈ i.range
  apply QuotientGroup.eq.mp
  exact (Quotient.out_eq _).trans
    (congrArg (fun s : G ⧸ i.range => g • s) (Quotient.out_eq r).symm)

lemma step_spec' (g) (r) : (g • r).out * i (step i g r) = g * r.out := by
  simp [step_spec]

lemma step_mul (hi : Function.Injective i) (g h) (r) :
    step i (g*h) r = step i g (h • r) * step i h r := by
  apply hi
  rw [map_mul, step_spec, step_spec, step_spec, mul_smul]
  group

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]

lemma continuous_step (hi : IsOpenEmbedding i) (r) :
    Continuous (fun g => step i g r) := by
  apply hi.isInducing.continuous_iff.mpr
  change Continuous (fun g => i (step i g r))
  simp_rw [step_spec]
  have : DiscreteTopology (G ⧸ i.range) :=
    QuotientGroup.discreteTopology_iff.mpr hi.isOpen_range
  have hr : Continuous (fun g : G => (g • r).out) :=
    continuous_of_discreteTopology.comp (continuous_id.smul continuous_const)
  exact hr.inv.mul (continuous_id.mul continuous_const)

lemma eventually_smul_coset (hi : IsOpenEmbedding i) (r : G ⧸ i.range) (g : G) :
    ∀ᶠ g' : G in 𝓝 g, g' • r = g • r := by
  have : DiscreteTopology (G ⧸ i.range) :=
    QuotientGroup.discreteTopology_iff.mpr hi.isOpen_range
  have hr : Continuous (fun g : G => g • r) :=
    continuous_id.smul continuous_const
  exact (hr.tendsto g).eventually (show ∀ᶠ s in 𝓝 (g • r), s = g • r by simp)

variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
  (X : FRep k G)

def corTerm (c : (X.comp i).Z1) (g : G) (r : G ⧸ i.range) : X :=
  X.ρ (g • r).out (c (step i g r))

omit [IsTopologicalGroup G] in
lemma corTerm_mul (hi : IsOpenEmbedding i) (c : (X.comp i).Z1) (g h) (r) :
    corTerm i X c (g*h) r =
    corTerm i X c g (h • r) + X.ρ g (corTerm i X c h r) := by
  unfold corTerm

  rw [mul_smul, step_mul i hi.injective, c.map_mul, map_add]
  congr 1
  change X.ρ _ (X.ρ (i _) _) = _
  rw [← Module.End.mul_apply, ← map_mul, step_spec', map_mul, Module.End.mul_apply]

lemma continuous_corTerm (hi : IsOpenEmbedding i) (c : (X.comp i).Z1)
    (r) (f : X →ₗ[k] k) :
    Continuous (fun g => f (corTerm i X c g r)) := by
  rw [continuous_iff_continuousAt]
  intro g
  have h := (c.continuous (f ∘ₗ X.ρ (g • r).out)).comp (continuous_step i hi r)
  refine h.continuousAt.congr ?_
  filter_upwards [eventually_smul_coset i hi r g] with g' hg'
  dsimp [corTerm]
  rw [hg']

variable [i.range.FiniteIndex]

/-- Transfer on cocycles using the transversal from Quotient.out. -/
def corZ1 (hi : IsOpenEmbedding i) : (X.comp i).Z1 →ₗ[k] X.Z1 :=
  letI := Fintype.ofFinite (G ⧸ i.range)
  { toFun := fun c => .mk (fun g => ∑ r, corTerm i X c g r)
      (by
        intro g h
        simp_rw [corTerm_mul i X hi c]
        rw [Finset.sum_add_distrib, map_sum]
        congr 1
        exact Equiv.sum_comp (MulAction.toPerm h) _)
      (by
        intro f
        simp_rw [map_sum]
        exact continuous_finsetSum _ (fun r _ => continuous_corTerm i X hi c r f))
    map_add' := by
      intro c d
      ext g
      simp [corTerm, Finset.sum_add_distrib]
    map_smul' := by
      intro a c
      ext g
      simp [corTerm, Finset.smul_sum] }

lemma corZ1_apply (hi : IsOpenEmbedding i) (c) (g) :
    X.corZ1 i hi c g = ∑ᶠ r, corTerm i X c g r := by
  let := Fintype.ofFinite (G ⧸ i.range)
  rw [finsum_eq_sum_of_fintype]; rfl

/-- Transfer on cohomology. -/
def corH1 (hi : IsOpenEmbedding i) : (X.comp i).H1 →ₗ[k] X.H1 :=
  H1.lift (X.mkH1 ∘ₗ X.corZ1 i hi) (by
    intro c x hx
    let := Fintype.ofFinite (G ⧸ i.range)
    rw [LinearMap.comp_apply, mkH1_eq_zero]
    let S (r : G ⧸ i.range) := X.ρ r.out x
    refine ⟨∑ r, S r, fun g => ?_⟩
    have hs (r) : corTerm i X c g r = X.ρ g (S r) - S (g • r) := by
      rw [corTerm, hx, map_sub]
      congr 1
      change X.ρ _ (X.ρ (i _) _) = _
      rw [← Module.End.mul_apply, ← map_mul, step_spec', map_mul, Module.End.mul_apply]
    rw [corZ1_apply, finsum_eq_sum_of_fintype]
    simp_rw [hs]
    have he : (∑ r, S (g • r)) = ∑ r, S r :=
      Equiv.sum_comp (MulAction.toPerm g) S
    rw [Finset.sum_sub_distrib, he, map_sum])

@[simp] lemma corH1_mkH1 (hi : IsOpenEmbedding i) (c) :
    X.corH1 i hi ((X.comp i).mkH1 c) = X.mkH1 (X.corZ1 i hi c) := rfl

end OAI.NumberTheory.Langlands.FRep
