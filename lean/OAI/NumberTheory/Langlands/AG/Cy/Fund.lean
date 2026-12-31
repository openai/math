module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.ChowModel

import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Fundamental cycles

Flat-pull fundamental cycle and transport to perfections.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Cy
open Space

variable {k : Type} [Field k] [ChowBM k]
variable {X Y : Space k}

section
variable [Biv (Space k)] [Orientation k]

/-- Fundamental cycle, for absolutely flat (BFlat) spaces. -/
def fund (X : Space k) : Cy X :=
  pull (toPt X) (gen (basePt k))

variable [Good (pt k)] [Good X] [FlatCyclesAPI k] {d : ℕ}

lemma classMap_fund :
    classMap X (fund X) = fundamental X := by
  rw [fund,classMap_pull,classMap_gen]
  rfl

lemma fund_nonneg (h : BFlat (toPt X) d) : 0 ≤ fund X :=
  pull_nonneg h (gen_nonneg _)

lemma carrier_fund (h : BFlat (toPt X) d) : carrier (fund X) = Set.univ := by
  rw [fund,carrier_pull h,carrier_gen]
  exact Set.eq_univ_of_forall (fun _ => subset_closure (eq_basePt _))

lemma fund_graded (h : BFlat (toPt X) d) :
    fund X ∈ graded X d := by
  simpa only [fund,zero_add] using
    pull_graded h (gen_mem_graded.mpr (iDim_pt (basePt _)))

lemma pull_fund [Good Y] {f : Y ⟶ X} {e : ℕ}
    (hf : BFlat f e) (hx : BFlat (toPt X) d) :
    pull f (fund X) = fund Y := by
  rw [fund,← pull_comp hx hf]
  rfl

end

section Emb

variable [Biv (Space k)] [CycleAPI k] [Good X] [Good Y]
  {f : X ⟶ Y} (hf : BProper f) (hi : Function.Injective (ptMap f))

include hf hi

omit [Good X] in
private lemma dimEq (x : X.Pt) : iDim (ptMap f x) = iDim x :=
  iDim_eq_of_dimCl (dimCl_of_closedEmbedding (hf.embedding_of_injective hi) x)

lemma push_nonneg_iff (z : Cy X) : 0 ≤ push f z ↔ 0 ≤ z := by
  refine ⟨fun hz x => ?_, push_nonneg hf⟩
  have hp := hz (ptMap f x)
  rw [push_apply hi] at hp
  exact nonneg_of_mul_nonneg_right hp (pushWeight_pos hf (dimEq hf hi x))

lemma push_graded_iff (z : Cy X) (d : ℤ) :
    push f z ∈ graded Y d ↔ z ∈ graded X d := by
  refine ⟨fun hz => mem_graded.mpr (fun x hx => ?_), push_graded hf⟩
  rw [←dimEq hf hi]
  apply mem_graded.mp hz
  rw [Finsupp.mem_support_iff,push_apply hi]
  exact mul_ne_zero (pushWeight_pos hf (dimEq hf hi x)).ne' (Finsupp.mem_support_iff.mp hx)

lemma carrier_eq_push (z : Cy X) : carrier z = ptMap f ⁻¹' carrier (push f z) := by
  refine Set.Subset.antisymm ((carrier_subset ((closed_carrier _).preimage
    (continuous_ptMap f))).mpr ?_) ?_
  · intro x hx
    apply supported_carrier
    change _ ∈ (push f z).support
    rw [Finsupp.mem_support_iff,push_apply hi]
    exact mul_ne_zero (pushWeight_pos hf (dimEq hf hi x)).ne' (Finsupp.mem_support_iff.mp hx)
  · exact (Set.preimage_mono (carrier_push hf z)).trans ((Set.preimage_image_eq _ hi).le)

end Emb

section Perf

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
open perfection

open Classical in
/-- Canonical transport of cycles to perfections. -/
def perfect : Cy X →ₗ[ℚ] Cy (X.perfection p) :=
  if h : Function.Bijective (push (proj p X)) then
    (LinearEquiv.ofBijective _ h).symm.toLinearMap else 0

variable [Biv (Space k)]

section

variable [CycleAPI k] [ChowModelAPI k] [Good X]

lemma push_proj_bijective :
    Function.Bijective (push (proj p X)) := by
  have hp := (bequiv_of_model (PerfectEquiv.proj p X)).proper
  have hi := (PerfectEquiv.proj p X).isHomeomorph
  refine ⟨push_injective hp hi.injective, fun z => ?_⟩
  have hz : z ∈ (supported Set.univ).map (push (proj p X)) := by
    rw [push_supported_eq hp hi.injective,Set.image_univ,hi.surjective.range_eq]
    exact supported_univ
  exact ⟨_,hz.choose_spec.2⟩

lemma push_perfect (z : Cy X) :
    push (proj p X) (perfect p z) = z := by
  rw [perfect, dite_eq_left (push_proj_bijective p)]
  exact (LinearEquiv.ofBijective _ (push_proj_bijective p)).apply_symm_apply z

lemma perfect_nonneg (z : Cy X) : 0 ≤ perfect p z ↔ 0 ≤ z := by
  have he := PerfectEquiv.proj p X
  rw [← push_nonneg_iff (bequiv_of_model he).proper he.isHomeomorph.injective, push_perfect]

lemma perfect_graded (z : Cy X) (d : ℤ) :
    perfect p z ∈ graded _ d ↔ z ∈ graded X d := by
  have he := PerfectEquiv.proj p X
  rw [← push_graded_iff (bequiv_of_model he).proper he.isHomeomorph.injective, push_perfect]

lemma carrier_perfect (z : Cy X) :
    carrier (perfect p z) = ptMap (proj p X) ⁻¹' carrier z := by
  have he := PerfectEquiv.proj p X
  rw [carrier_eq_push (bequiv_of_model he).proper he.isHomeomorph.injective, push_perfect]

end

variable [Orientation k]

/-- Fundamental cycle of a flat model, on its perfection. -/
def fundPerf (X : Space k) : Cy (X.perfection p) := perfect p (fund X)

variable [FlatCyclesAPI k] [ChowModelAPI k] [Good X] {d : ℕ}

lemma push_fundPerf :
    push (proj p X) (fundPerf p X) = fund X := push_perfect p _

lemma fundPerf_nonneg (h : BFlat (toPt X) d) : 0 ≤ fundPerf p X :=
  (perfect_nonneg ..).mpr (fund_nonneg h)

lemma fundPerf_graded (h : BFlat (toPt X) d) :
    fundPerf p X ∈ graded _ d := (perfect_graded ..).mpr (fund_graded h)

lemma carrier_fundPerf (h : BFlat (toPt X) d) :
    carrier (fundPerf p X) = Set.univ := by
  rw [fundPerf,carrier_perfect,carrier_fund h]
  rfl

end Perf
end OAI.NumberTheory.Langlands.AG.Cy
