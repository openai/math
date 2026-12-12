module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.FaceModel
import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Finding the model

*Arithmetic estimates* root facet and marking as in ReturnBounds.Bolts.
For the projection to the instrument base, obvious from
Nullstellensatz; combining ReturnBounds.Arrive and GeometricPeriods.Voyage.Bases techniques.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Period Set

variable {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}

open MvPolynomial in
private theorem arrive (good : X.Good) {Y : Hall} (le : X.H.E ≤ Y.E)
    (u : i → Y.A) (land : ∀ p : Y.Pt, p ∘ u ∈ X.base) :
    ∃ f : Hom Y X.H, f.ψ ∘ X.coord = u := by
  let := Algebra.compHom Y.A (IntermediateField.inclusion le).toRingHom
  have surj := good.adjoin
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at surj
  have ker : RingHom.ker (aeval (R := X.H.E) X.coord) ≤ RingHom.ker (aeval u) := by
    intro P hp
    change aeval u P = 0
    refine Sol.eq_of_forall (algebraMap Y.E ℂ) fun p => ?_
    obtain ⟨z,e⟩ := land p
    let t : Y.A →ₐ[X.H.E] ℂ := ⟨p.toRingHom, fun c => p.commutes (IntermediateField.inclusion le c)⟩
    change Sol.equivAlgHom z ∘ X.coord = t ∘ u at e
    change aeval X.coord P = 0 at hp
    change t (aeval u P) = t 0
    simp only [Function.comp_def] at e
    rw [comp_aeval_apply,← e,← comp_aeval_apply,hp,map_zero,map_zero]
  have : ∃ f : X.H.A →ₐ[X.H.E] Y.A, f.comp (aeval X.coord) = aeval u :=
    ⟨_,AlgHom.liftOfSurjective_comp _ surj _ ker⟩
  obtain ⟨f,hf⟩ := this
  refine ⟨⟨f.toRingHom,le,f.commutes⟩,funext fun k => ?_⟩
  have e := DFunLike.congr_fun hf (MvPolynomial.X k)
  rw [AlgHom.comp_apply,aeval_X,aeval_X] at e
  exact e

theorem InArea.dock {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ}
    (h : InArea X π j r x) (good : X.Good)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (le : X.H.E ≤ L) :
    ∃ D : RootModel ι X, L ≤ D.Y.E ∧
      Module.finrank ℚ D.Y.E ≤ Module.finrank ℚ L * r.e.degree ∧
      Faced D.Y D.cc r ∧ D.Aligned π j r x := by
  obtain ⟨s,z,sub,cost,e,-⟩ := ReturnBounds.Equations.Solves.skin L h.mem
  let := Algebra.compHom s.Z.A (algebraMap ℚ s.E)
  let Y : Hall := ⟨_,_,s.Z.face.geometric,Sol.equivAlgHom.symm z⟩
  let cc : ι → Y.A := s.Z.b
  have F : Faced Y cc r := s.Z.face
  have eq : display Y cc (Y.loc Y.zero) = x := by rw [Y.loc_zero]; exact e
  obtain ⟨f,coords⟩ := arrive (Y := Y) good (le.trans sub) (cc ∘ π)
    (fun p => h.projects (F.lands ⟨_,eq⟩ ⟨p,rfl⟩))
  obtain ⟨g,rfl,hit⟩ := f.through Y.zero (X.lift j (x ∘ π)) (by
    apply good.isEmbedding_coords.injective
    change Y.loc Y.zero ∘ (f.ψ ∘ X.coord) = X.place _
    rw [coords, good.section_lift _ _ h.sector]
    exact congrArg (· ∘ π) eq)
  let D : RootModel ι X := ⟨Y,cc,g⟩
  change D.place Y.zero = x at eq
  refine ⟨D,sub,cost,F,RootModel.aligned coords good F h Y.zero ⟨?_,?_⟩ eq⟩
  · rw [eq]; exact h.self
  · rw [eq]; exact hit

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
