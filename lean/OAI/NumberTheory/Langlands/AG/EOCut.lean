module

public import OAI.NumberTheory.Langlands.AG.EO.FullyFaithful
public import OAI.NumberTheory.Langlands.AG.KoszETensor
public import OAI.NumberTheory.Langlands.AG.Locus
public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-!
# Transporting EO on closed loci to closed cuts
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y}

namespace EO

variable {i : Y ⟶ X} {t : Set X.Pt}

abbrev atLocus (G : GD X) (h : ∀ y, ptMap i y ∈ t) :
    GD.Map (G.restrict i) (G.restrict (incl t)) (locus.lift i h) :=
  (G.restrictMap i).lift _ rfl

lemma pre_lift (h : ∀ y, ptMap i y ∈ t) (s : Set X.Pt) :
    ptMap (locus.lift i h) ⁻¹' (ptMap (incl t) ⁻¹' s) = ptMap i ⁻¹' s := by
  ext y
  rw [Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
  rfl

variable [ChowBM k] [Biv (Space k)]

/-- Restrict a locus coefficient to a carrier. -/
def restrictLocus (h : ∀ y, ptMap i y ∈ t) (s : Set X.Pt) :
    EO (G.restrict (incl t)) (ptMap (incl t) ⁻¹' s) →ₗ[ℚ] EO (G.restrict i) (ptMap i ⁻¹' s) :=
  pull (atLocus G h) (pre_lift h s)

variable [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
include p

lemma restrictLocus_bijective (hi : ClosedImm i) (e : Set.range (ptMap i) = t)
    (h : ∀ y, ptMap i y ∈ t) {s : Set X.Pt} (hs : Support G s) :
    Function.Bijective (restrictLocus (G := G) h s) :=
  pull_ff (atLocus G h)
    (GD.Map.FF.of_trans (U := G.restrictMap _) (by exact G.ff_restrict _) (G.ff_restrict _))
    (Dense.of_perfect (hi.perfect_locus p e)) (hs.preimage (G.restrictMap _)) _

end EO

namespace EStamp

variable (s : EStamp G)

lemma support : EO.Support G s.supp := by
  refine ⟨s.closed_supp, fun a => ?_⟩
  have h := congrArg QIdeal.good s.invariant
  rw [QIdeal.good_pull,QIdeal.good_pull] at h
  exact not_congr (Set.ext_iff.mp h a)

lemma range_inc : Set.range (ptMap s.inc) = s.supp := by
  have e : s.ideal.zeros = s.stamp.sec.zeros := by
    ext A x
    exact s.stamp.zeros_mem_iff x
  exact (congrArg (fun D => Set.range (ptMap (Subsp.ι D))) e).trans s.zero_sec

lemma closedImm_inc : ClosedImm s.inc := s.ideal.closedImm_zeros

lemma cut_mem (x) : ptMap s.inc x ∈ s.supp := s.range_inc ▸ (show _ ∈ Set.range _ from ⟨x,rfl⟩)

end EStamp

end OAI.NumberTheory.Langlands.AG
