module

public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.Partition
import OAI.NumberTheory.Langlands.AG.ChartFin

/-!
# Affine flat atlas for a quasi-compact scheme
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [CommRing k] {X Y : Space k}

lemma IsAffine.affine_to (hx : IsAffine X) [QcSepScheme Y] (f : X ⟶ Y) : Affine f :=
  Affine.of_comp (hx.affine .pt _) (QcSepScheme.sep Y)

/-- Pack a finite affine open cover as an affine flat atlas. -/
lemma affine_flat_atlas (X : Space k) [IsScheme X] [CompactSpace X.Pt] :
    ∃ (U : Space k) (j : U ⟶ X), IsAffine U ∧ Flat j ∧ FpqcSurj j := by
  obtain ⟨n,c,hc⟩ := Chart.fin_cover X
  have p := OpenPartition.specPi (fun i => (c i).A)
  obtain ⟨j,hj⟩ := p.exists_desc (fun i => (c i).ι)
  refine ⟨_,j,.spec _,?_,?_⟩
  · apply Locally.of_local (representable _)
    intro x
    obtain ⟨i,hx⟩ := p.cover x
    exact ⟨_,_,p.openImm i,hx, hj i ▸ (c i).openImm.locally _⟩
  · have h : FpqcJoint (fun i => (c i).ι) :=
      (ZarJoint.of_open (fun i => (c i).openImm)
        (by simpa only [Chart.range_ptMap] using hc)).fpqc
    intro A x
    refine (h x).mono ?_
    rintro B φ ⟨i,y,hy⟩
    change (c i).ι.app _ = _ at hy
    rw [← hj i] at hy
    exact ⟨_,hy⟩

end OAI.NumberTheory.Langlands.AG
