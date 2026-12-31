module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Local positivity over a point

First step towards local positivity over affine space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space Cy

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] {X Y : Space k}

/-- Locally effective (coefficients on generizations are nonnegative). -/
def Cy.NonnegAt (x : X.Pt) (z : Cy X) : Prop :=
  ∀ p ≤ x, 0 ≤ z p

/-- Dimension and positivity bounds at isolates over the indicated point. -/
def PosOver (n : ℕ) (y : pt k ⟶ Y) : Prop :=
  ∀ ⦃X : Space k⦄ [Good X] (f : X ⟶ Y) (x : pt k ⟶ X),
    x ≫ f = y → IsolatedAt f x →
    (∀ p ≤ bpt x, iDim p ≤ n) ∧
    ∀ z ∈ graded X n, z.NonnegAt (bpt x) →
      let d := localDegree f x (classMap X z) (fundamental _)
      0 ≤ d ∧ (0 < d ↔ bpt x ∈ carrier z)

variable [FlatCyclesAPI k] [ChowModelAPI k]

lemma massPos [Good X] (x : pt k ⟶ X) (hx : IsOpen ({bpt x} : Set X.Pt))
    {z : Cy X} (hd : z ∈ graded X 0) (hz : z.NonnegAt (bpt x)) :
    0 ≤ massAt (bpt x) (classMap X z) ∧
      (0 < massAt (bpt x) (classMap X z) ↔ bpt x ∈ carrier z) := by
  let i := locus.incl {bpt x}
  have hi : OpenImm i := openImm_onSet hx
  have hf := hi.bsmooth.flat
  have := hf.rep.source
  let t : pt k ⟶ locus {bpt x} := locus.lift x fun p => by rw [eq_basePt p]; rfl
  have hy (y : (locus {bpt x}).Pt) : ptMap i y = bpt x := locus.mem y
  have hp : BProper (toPt (locus {bpt x})) := by
    refine UniversallyClosed.bproper (.of_surjective (f := t) ?_ ?_) (.of_good _)
    · rw [Subsingleton.elim (t ≫ _) (𝟙 _)]
      exact ClosedImm.universallyClosed (.of_isIso _)
    · intro y
      exact ⟨basePt k, hi.injective ((hy _).trans (hy y).symm)⟩
  rw [massAt_eq, ← classMap_pull]
  have hn : 0 ≤ pull i z := by
    intro y
    rw [pull_apply hf, hy y]
    exact mul_nonneg (hz _ le_rfl) (pull_nonneg hf (gen_nonneg _) y)
  refine ⟨chDeg_classMap_nonneg hp hn, ?_, ?_⟩
  · intro h
    have ne : pull i z ≠ 0 := fun e => by simp [show locus.incl _ = i from rfl, e] at h
    obtain ⟨y, hy'⟩ := Finsupp.support_nonempty_iff.mpr ne
    have := supported_carrier _ hy'
    rwa [carrier_pull hf, Set.mem_preimage, hy] at this
  · intro h
    refine chDeg_classMap_pos hp (hn.lt_of_ne' ?_) (by simpa using pull_graded hf hd)
    intro e
    have : bpt t ∈ carrier (pull i z) := by rw [carrier_pull hf, Set.mem_preimage, hy]; exact h
    simp [e, carrier] at this

variable [LocalDegreeAPI k] [ChowPointAPI k]

lemma PosOver.pt (y : Space.pt k ⟶ Space.pt k) : PosOver 0 y := by
  intro X _ f x hxy h
  have hx : IsOpen ({bpt x} : Set X.Pt) := by
    obtain ⟨s,ho,hx,h⟩ := h
    have : s = {bpt x} := Set.Subset.antisymm
      (fun p hp => h p hp ((eq_basePt _).trans (eq_basePt _).symm))
      (Set.singleton_subset_iff.mpr hx)
    exact this ▸ ho
  constructor
  · intro p hp
    have : p = bpt x :=
      (specializes_iff_mem_closure.mpr (pt_le_iff.mp hp)).mem_open hx (by rfl)
    rw [this, bpt]
    simpa [iDim_pt] using CycleAPI.ptMap_le x (basePt k)
  intro z hz hn
  have hy : IsOpen ({bpt (x ≫ f)} : Set (Space.pt k).Pt) := by
    have : ({bpt (x ≫ f)} : Set (Space.pt k).Pt) = Set.univ :=
      Set.eq_univ_of_forall fun p => (eq_basePt _).trans (eq_basePt _).symm
    rw [this]
    exact isOpen_univ
  have hm : 0 < massAt (bpt (x ≫ f)) (ptClass k) := by
    rw [show ptClass k = _ by exact (classMap_gen (basePt k)).symm]
    apply (massPos _ hy (gen_mem_graded.mpr (iDim_pt _))
      (fun p _ => gen_nonneg _ p)).2.mpr
    rw [carrier_gen]
    exact subset_closure (eq_basePt _)
  have fund : fundamental (Space.pt k) = ptClass k := by
    rw [fundamental, Subsingleton.elim (toPt _) (𝟙 _), flatOp_id]
    simp
  obtain ⟨a,ha⟩ := (pt_duality k).surj f (classMap X z)
  have := massPos x hx hz hn
  rw [← ha, LocalDegreeAPI.mass_eval _ hx hy, mul_nonneg_iff_of_pos_right hm,
      mul_pos_iff_of_pos_right hm] at this
  rw [fund, ← ha, localDegree_eval (pt_duality k)]
  exact this

end OAI.NumberTheory.Langlands.AG
