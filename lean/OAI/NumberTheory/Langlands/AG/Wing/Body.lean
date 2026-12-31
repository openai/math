module
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

public import OAI.NumberTheory.Langlands.AG.Wing.Clean
public import OAI.NumberTheory.Langlands.AG.Projective
public import OAI.NumberTheory.Langlands.AG.Ample
public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Ordinary smooth pure spaces for wing constructions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {d e : ℕ}

/-- Smooth, pure, and quasi-projective. -/
structure Body (X : Space k) (d : ℕ) : Prop where
  qp : QP X
  smooth : Smooth (toPt X)
  dim : FibersPureDim (toPt X) d

lemma open_qp [AmpleAPI] {i : X ⟶ Y} (hi : OpenImm i) (hy : QP Y) : QP X := by
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  have := (QP.finiteType Y).noetherian
  have := hi.noetherian
  exact (hi.immersion.quasiProjMap (quasiCompact_of_noetherian _)).qp_of_target

private lemma lfe (h : QP X) : LocallyFiniteExpansion (toPt X) :=
  (QP.finiteType X).locallyFiniteType.locallyFiniteExpansion

namespace Body

lemma pure (h : Body X d) : PureDim X d :=
  (fibersPureDim_toPt_iff (lfe h.qp) _).mp h.dim

lemma cover (hx : QP X) (h : ∀ x : X.Pt, ∃ (U : Space k) (i : U ⟶ X),
    OpenImm i ∧ x ∈ Set.range (ptMap i) ∧ Body U d) : Body X d := by
  refine ⟨hx, Locally.of_local (QP.finiteType X).representable ?_,
    FibersPureDim.of_etale_cover (lfe hx) ?_⟩ <;>
    intro x <;> obtain ⟨U, i, hi, mem, hU⟩ := h x
  · exact ⟨U, i, hi, mem, hU.smooth⟩
  · exact ⟨U, i, hi.etale, hU.dim, mem⟩

variable [AmpleAPI]

lemma shrink (hy : Body Y d) {i : X ⟶ Y} (hi : OpenImm i) : Body X d :=
  ⟨open_qp hi hy.qp, hi.etale.smooth.comp hy.smooth, hy.dim.etale (lfe hy.qp) hi.etale⟩

lemma point (k : Type) [Field k] : Body (pt k) 0 :=
  ⟨(ProjMap.of_isIso (𝟙 (pt k))).qp, (OpenImm.of_isIso (𝟙 (pt k))).etale.smooth,
    (OpenImm.of_isIso (𝟙 (pt k))).etale.fibersPureDim⟩

lemma lift (hy : Body Y d) {f : X ⟶ Y} (hf : QuasiProjMap f) (hs : Smooth f)
    (he : FibersPureDim f e) : Body X (d+e) := by
  rw [Nat.add_comm]
  have := hy.qp
  exact ⟨hf.qp_of_target, hs.comp hy.smooth,
    he.comp hy.dim hf.finiteType.locallyFiniteType.locallyFiniteExpansion (lfe hy.qp) hs.flat⟩

lemma aff (h : Body X d) (ι : Type) [Finite ι] :
    Body (AffSpace X ι) (d + Nat.card ι) := by
  have hs := AffSpace.smooth_π X ι
  have ha := AffSpace.affine_π X ι
  exact h.lift ⟨⟨hs.locallyFinitePresentation.locallyFiniteType, ha.quasiCompact⟩,
    _, ha.quasiAffine.relAmple_one⟩ hs (AffSpace.fibersPureDim_π _ _)

variable [Grass.API]


lemma projB (h : Body X d) {M : QC X} (hM : M.HasRank e) :
    Body (ProjB M) (d + (e - 1)) := by
  apply h.lift (Grass.projMap hM.isBundle.isFinite 1).quasiProjMap
    (Grass.smooth_π hM.isBundle 1)
  simpa only [one_mul] using Grass.fibersPureDim_π hM 1

lemma proj (h : Body X d) (ι : Type) [Finite ι] :
    Body (ProjSpace X ι) (d + (Nat.card ι - 1)) :=
  h.projB (free_hasRank X ι)

lemma total [ProjB.CellAPI] (h : Body X d) {M : QC X} (hM : M.HasRank e) :
    Body M.total (d + e) := by
  obtain ⟨E, hE, _, _, _, _, hj, _⟩ := ProjB.CellAPI.cell_totalProj hM
  simpa using (h.projB hE).shrink hj

end Body

lemma Plain.body [AmpleAPI] (h : Plain X d) : Body X d := by
  obtain ⟨ι, hι, rfl, _, hi⟩ := h
  simpa using ((Body.point k).aff ι).shrink hi

namespace Plain

open AffSpace

lemma preirr (h : Plain X d) : PreirreducibleSpace X.Pt := by
  obtain ⟨ι, _, _, f, hf⟩ := h
  let A := CommAlgCat.of k k
  have : IsDomain (Poly A ι) := inferInstanceAs (IsDomain (MvPolynomial ι k))
  have := hf.comp ((OpenImm.of_isIso (ptIso k).hom).base (isPullback _ ι).flip)
  exact ((ptSpec (Poly A ι)).isOpenEmbedding.comp
    (this.comp (.of_isIso (inv (ofSpec A ι)))).pt).preirreducibleSpace

lemma aff (h : Plain X d) (ι : Type) [Finite ι] : Plain (AffSpace X ι) (d+Nat.card ι) := by
  obtain ⟨κ, hκ, rfl, f, hf⟩ := h
  let j : AffSpace (AffSpace (pt k) κ) ι ⟶ AffSpace (pt k) (κ ⊕ ι) :=
    lift (toPt _) <| Sum.elim (fun i => (coord _ i).pull (π _ _)) (coord _)
  have : IsIso j := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y e
      have e' := congrArg Prod.snd e
      exact Prod.ext (Prod.ext rfl (funext fun i => congrFun e' (.inl i)))
        (funext fun i => congrFun e' (.inr i))
    · intro y
      exact ⟨((y.1, y.2 ∘ Sum.inl), y.2 ∘ Sum.inr),
        Prod.ext rfl (funext fun i => by cases i <;> rfl)⟩
  exact ⟨_, inferInstance, Nat.card_sum, _, (hf.base (isPullback _ _).flip).comp (.of_isIso j)⟩

end Plain
end OAI.NumberTheory.Langlands.AG.Wing
