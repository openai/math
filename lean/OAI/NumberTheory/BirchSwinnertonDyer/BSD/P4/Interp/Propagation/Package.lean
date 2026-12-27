module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Sync

/-!
Conclusion of the propagation package proof.
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2



namespace Propagation
open AlgebraicGeometry
open scoped BSD.Common.Analytic

public theorem package_impl {T : Tower} (S : DivTable T) {ι : Type} [Finite ι] (U : ι → DivTable T)
    {Y : Sch ℚ} [LocallyOfFiniteType Y.scheme.hom] [QuasiCompact Y.scheme.hom]
    (f : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))) :
    Nonempty (Package S U f) := by
  obtain ⟨w,fw,⟨s,hf,e⟩,_,hw⟩ := venues S U f (fun _ => ∅) (fun _ => isCompact_empty)
  have := fw.to_subtype
  choose L hl hv ha using hw
  choose src hsrc using fun σ =>
    Aligned.correct ⟨(w σ).stadium.radial,hl σ⟩ S
  choose dst hdst using fun σ i =>
    Aligned.correct ⟨(w σ).goal i,hv σ i⟩ S
  obtain ⟨K,hK,hall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_all.mpr fun x : range w =>
      (((price x.val.stadium.radial S).and (recovers x.val.stadium.radial)).and
        (spins x.val)).and
        (eventually_all.mpr fun i =>
          (price (x.val.goal i) S).and
            (deep_ev x.val.cov x.val.stadium.radial (x.val.goal i))))).exists
  let w' := rangeFactorization w
  let P : Package S U f := {
    K := K
    ge := hK
    back := Venue.toBackdrop ∘ w
    back_finite := by rw [range_comp]; exact fw.image _
    back_dep := ⟨s,hf,fun σ τ h => congrArg Venue.toBackdrop (e σ τ h)⟩
    access := fun σ => (L σ).access (w σ).scene
    agree := fun σ _ => ha σ _
    visits_src := fun σ => Link.visits (hl σ) _
    visits := fun σ i => Link.visits (hv σ i) _
    src := src
    dst := dst
    price_src := fun σ => (hall (w' σ)).1.1.1 σ _ (hl σ) _ (hsrc σ)
    recovers := fun σ => (hall (w' σ)).1.1.2 σ _ _ (hsrc σ)
    spins := fun σ => (hall (w' σ)).1.2 σ _ _ _ (hsrc σ) (hdst σ)
    price := fun σ i => ((hall (w' σ)).2 i).1 σ _ (hl σ) _ (hdst σ i)
    deep := fun σ i => ((hall (w' σ)).2 i).2 σ _ (hl σ) _ (hdst σ i)
  }
  exact ⟨P⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
