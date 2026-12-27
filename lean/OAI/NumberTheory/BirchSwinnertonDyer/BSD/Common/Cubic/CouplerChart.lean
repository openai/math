module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FieldNat

/-! # API: chart versus geometric language -/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

open CategoryTheory BSDSpec.Abelian
open scoped Classical

variable {K : Type} [Field K]

theorem chart_exists (E : WeierstrassCurve K) [E.IsElliptic] :
    Nonempty ((ec E).spec.CubicChart E) := by
  refine ⟨⟨fun F => (ofPt E (algebraMap K F)).symm, ?_⟩⟩
  intro F L _ _ _ _ g x
  apply (ofPt E _).injective
  erw [← map_ofPt, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

variable {A B : AV K} {E : WeierstrassCurve K}

private theorem exists_hom [CharZero K] (s : A.spec.CubicChart E) (t : B.spec.CubicChart E) :
    ∃ u : A.toGS ⟶ B.toGS, ∀ (F : Type) [Field F] [Algebra K F] (x : A.pts F),
      t.equiv F (u.onPts F x) = s.equiv F x := by
  let c (F : Type) [Field F] [Algebra K F] : A.pts F ≃+ B.pts F :=
    (s.equiv F).trans (t.equiv F).symm
  have e (F : Type) [Field F] [Algebra K F] (x : A.pts F) :
      t.equiv F (c F x) = s.equiv F x :=
    AddEquiv.apply_symm_apply ..
  obtain ⟨u, h, _⟩ := GS.of_field_pts (G := A.toGS) (H := B.toGS)
    (fun F => (c F).toAddMonoidHom) (by
      intro F L _ _ _ _ g x
      apply (t.equiv L).injective
      change t.equiv L (B.spec.map g.toRingHom g.comp_algebraMap (c F x)) =
        t.equiv L (c L (A.spec.map g.toRingHom g.comp_algebraMap x))
      erw [t.natural, e, e, s.natural])
  exact ⟨u, fun F _ _ x => by rw [h]; exact e F x⟩

theorem chart_unique [CharZero K] (s : A.spec.CubicChart E) (t : B.spec.CubicChart E) :
    ∃! u : A.toGS ≅ B.toGS, ∀ (F : Type) [Field F] [Algebra K F] (x : A.pts F),
      t.equiv F (u.hom.onPts F x) = s.equiv F x := by
  obtain ⟨u, hu⟩ := exists_hom s t
  obtain ⟨v, hv⟩ := exists_hom t s
  refine ⟨⟨u, v, GS.ext_field' fun F _ _ x =>
      (s.equiv F).injective ((hv F _).trans (hu F x)),
    GS.ext_field' fun F _ _ x => (t.equiv F).injective ((hu F _).trans (hv F x))⟩,
    hu, fun g hg => Iso.ext (GS.ext_field' fun F _ _ x =>
      (t.equiv F).injective ((hg _ _).trans (hu F x).symm))⟩

theorem chart_iff [CharZero K] (A : AV K) (E : WeierstrassCurve K) [E.IsElliptic] :
    Nonempty (A.spec.CubicChart E) ↔ Nonempty (grp E ≅ A.toGS) := by
  obtain ⟨s⟩ := chart_exists E
  constructor
  · rintro ⟨t⟩
    exact ⟨(chart_unique s t).exists.choose⟩
  · rintro ⟨u⟩
    refine ⟨⟨fun F => (GS.isoPt u.symm _).trans (s.equiv F), ?_⟩⟩
    intro F L _ _ _ _ g x
    exact (congrArg (s.equiv L) (u.inv.naturality _ _ x)).trans (s.natural g _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
