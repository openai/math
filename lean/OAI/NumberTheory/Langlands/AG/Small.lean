module

public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.QC.PushSpec
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Small fpqc covers, local smallness of QC, existence of small sections
-/

public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k}

/-- X has a small fpqc-dense family of affine points. -/
class HasSmallCover (X : Space k) : Prop where
  cover : ∃ (ι : Type) (A : ι → CommAlgCat.{0} k) (f : ∀ i, Spec (A i) ⟶ X), FpqcJoint f

lemma IsScheme.small_cover (X : Space k) [IsScheme X] :
    ∃ (ι : Type) (c : ι → Chart X), ZarJoint (fun i => (c i).ι) := by
  choose c hc using Chart.cover (X := X)
  let e := (equivShrink.{0} X.Pt)
  refine ⟨_, c ∘ e.symm, ZarJoint.of_open (fun i => (c (e.symm i)).openImm) ?_⟩
  exact fun p => ⟨e p, by simpa only [Function.comp_apply, Chart.range_ptMap,
    Equiv.symm_apply_apply] using hc p⟩

instance [IsScheme X] : HasSmallCover X := by
  obtain ⟨ι, c, h⟩ := IsScheme.small_cover X
  exact ⟨_, _, _, h.fpqc⟩

variable [HasSmallCover X]

instance : LocallySmall.{0} (QC X) where
  hom_small M N := by
    obtain ⟨ι, A, a, h⟩ := HasSmallCover.cover (X := X)
    let x i := (a i).app (𝟙 _)
    let F (f : M ⟶ N) (i) := f.app (x i)
    exact small_of_injective (f := F) fun _ _ e => h.qc_ext fun i =>
      QC.spec_hom_ext fun m => congrFun (congrFun e i) m

instance (M : QC X) : Small.{0} M.Sec :=
  small_of_injective (QC.Sec.ofHomEquiv M).symm.injective

instance : QC.HasPush (toPt X) :=
  QC.hasPush_toPt (fun _ => inferInstance)

instance {A} (f : X ⟶ Spec A) : QC.HasPush f :=
  QC.hasPush_spec f (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.AG
