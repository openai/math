module

public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.LineCut
public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-! # From line cuts to positivity on étale cycles -/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y : Space k} [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
  {f : Y ⟶ X} {E : QC X} {i : ℤ}

namespace Cy
variable [Good X] [Good Y]

lemma push_cut_eulerAt {S : Set X.Pt} (hf : Carries f S) {r : ℕ} (he : E.HasRank r)
    (s : E.Sec) (hs : s.zeroSet ⊆ S)
    {z : Cy X} (hz : z ∈ graded X i) (hd : S ⊆ dimLE X (i-r)) :
    push f (cut (eulerAt s f) z) = eCut s z := by
  have h := locus.proper hf.closed
  have := locus.good hf.closed
  have := (s.zeros_proper he).rep.source
  have hd' : ptMap (locus.incl S) ⁻¹' carrier z ⊆ dimLE _ (i-r) := by
    intro x _
    change iDim x ≤ _
    rw [← h.iDim]
    exact hd (locus.mem x)
  have Z := s.zerosIn_proper he hs
  calc
    _ = push _ (push hf.map _) :=
      push_comp hf.bequiv.proper h (cut (eulerAt s f) z)
    _ = _ := by
      rw [push_cut hf.bequiv.proper hf.map_incl (eulerAt_degree he s hf hs) hz hd',
        eulerAt_map he s hf hs, eulerOn_of s hs, ← push_cut Z _ (euler_degree he s) hz hd',
        ← push_comp Z h]
      rfl

lemma cut_eulerAt_nonneg [LineCutAPI k] (hf : Carries f (Set.range (ptMap f)))
    (hi : Function.Injective (ptMap f)) (he : E.HasRank 1)
    (s : E.Sec) (hs : s.zeroSet ⊆ Set.range (ptMap f))
    {z : Cy X} (hz : z ∈ graded X i) (h : 0 ≤ z) (hd : DimLE Y (i-1)) :
    0 ≤ cut (eulerAt s f) z := by
  have eqd (y : Y.Pt) : iDim (ptMap f y) = iDim y :=
    iDim_eq_of_dimCl (dimCl_of_closedEmbedding (hf.proper.embedding_of_injective hi) y)
  have hd' : Set.range (ptMap f) ⊆ dimLE X (i-1) := by
    rintro - ⟨y, rfl⟩
    exact (eqd y).le.trans (hd.iDim_le y)
  intro y
  apply nonneg_of_mul_nonneg_right _ (pushWeight_pos hf.proper (eqd y))
  rw [← push_apply hi, push_cut_eulerAt hf he s hs hz hd']
  exact eCut_nonneg he ((regular_iff hz).mpr fun _ a => hd' (hs a.2)) h _

end Cy

variable (k) [CarrierAPI k] [LineCutAPI k] [ChartDimAPI k]
  [ChartChow k] [ChartNormalization k] [ECyAPI k]

open ECy

lemma eCyEulerAPI : ECyEulerAPI k where
  effective {X Y} hx hy {n} dx dy {f} hf {_} he s hs {z} hz := by
    have d : (eulerAt s f).HasDegree (n+1-n) := by
      simpa using eulerAt_degree he s hf.carries hs
    have hfr := (PQPProper.of_closedImm hy hx hf).rep
    obtain ⟨U, u, hu, hsur⟩ := hx.atlas
    have := hu.good
    obtain ⟨V, v, g, r⟩ : ∃ V, ∃ v : V ⟶ Y, ∃ g, IsPullback v g f u :=
      ⟨_, _, _, pb.isPullback f u⟩
    have hv := hu.base hfr r
    have := hv.good
    have had : Hits v n := by
      intro y _
      rw [r.range_ptMap]
      exact hsur _
    refine Effective.of_eval hy dy hv had fun y hyd => ?_
    obtain ⟨w, hw, eq⟩ := Cy.classMap_surj (eval_grade u z)
    rw [eval_cap hx hy hfr dy d hu r, ← Op.base_eval, eulerAt_base he s hf.carries hs r,
      ← eq, ← Cy.classMap_cut]
    have du := hu.dimLE hx dx
    have dv := hv.dimLE hy dy
    have hw' : 0 ≤ w := by
      intro x
      by_cases hn : w x = 0
      · exact ge_of_eq hn
      have hxd := (du.hasDim_iff x _).mpr
        (Cy.mem_graded.mp hw x (Finsupp.mem_support_iff.mpr hn))
      rw [← topCoeff_class hu.domain du x hxd hw, eq]
      exact hz.eval hx dx hu x hxd
    have hg := ChartedAPI.closed_base hf r
    have hi := ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion hg)
    have hs' : (s.pull u).zeroSet ⊆ Set.range (ptMap g) := by
      rw [s.zeroSet_pull, r.flip.range_ptMap]
      exact Set.preimage_mono hs
    rw [topCoeff_class hv.domain dv y hyd]
    · exact Cy.cut_eulerAt_nonneg hg.carries hi (he.pull _) _ hs' hw hw' (by simpa) y
    · simpa using Cy.cut_graded (eulerAt_degree (he.pull _) _ hg.carries hs') hw

end OAI.NumberTheory.Langlands.AG
