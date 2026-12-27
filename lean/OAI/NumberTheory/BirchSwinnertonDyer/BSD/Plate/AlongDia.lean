module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.TotalDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.FiberedOps

/-!
# Diagram families along other schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false

namespace Plate

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {Y Z : QP k}
  {B : Type} [TopologicalSpace B]

namespace QP

variable (p : Y.space.PointMap R) (σ : Param k B)

/-- Reassociate total spaces. -/
@[instance_reducible]
def alongTotal : alongFunctor p ⋙ totalFunctor σ ≅ totalFunctor (p.paramTotal σ) where
  hom :=
    { app := fun X => TopCat.ofHom ⟨_, (X.space.alongTotal p σ).continuous⟩
      naturality := by intros; rfl }
  inv :=
    { app := fun X => TopCat.ofHom ⟨_, (X.space.alongTotal p σ).symm.continuous⟩
      naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Fiber inclusion varying over a family of bases. -/
@[instance_reducible]
def alongFamily : family (p.paramTotal σ) ⟶
    alongFunctor p ⋙ family σ ⋙ TopFam.pullFunctor _ (Y.space.continuous_projTotal σ) where
  app X :=
    ⟨fun y x => ⟨y.2, x⟩,
      (((family σ).obj (X.along p)).topPB_back _ _).continuous
        (X.space.alongTotal p σ).symm.continuous
        (X.space.continuous_projTotal _)⟩
  naturality _ _ _ := rfl

end QP

namespace Dia

variable {D E : Dia (QP R)} {n : ℤ}

abbrev along (D : Dia (QP R)) (p : Y.space.PointMap R) : Dia (QP k) :=
  D.map (QP.alongFunctor p)

abbrev Hom.along (f : D.Hom E n) (p : Y.space.PointMap R) :
    (D.along p).Hom (E.along p) n :=
  f.map (QP.alongFunctor p)

abbrev Iso.along (e : D.Iso E) (p : Y.space.PointMap R) :
    (D.along p).Iso (E.along p) :=
  e.map (QP.alongFunctor p)

abbrev restrict (D : Dia (QP R)) (a : k →+* R) (ha : a.Smooth) : Dia (QP k) :=
  D.map (QP.restrictFunctor a ha)

abbrev Hom.restrict (f : D.Hom E n) (a : k →+* R) (ha : a.Smooth) :
    (D.restrict a ha).Hom (E.restrict a ha) n :=
  f.map (QP.restrictFunctor a ha)

abbrev Iso.restrict (e : D.Iso E) (a : k →+* R) (ha : a.Smooth) :
    (D.restrict a ha).Iso (E.restrict a ha) :=
  e.map (QP.restrictFunctor a ha)

section

variable (D) (p : Y.space.PointMap R)

abbrev alongCmp (D E : Dia (QP R)) (p : Y.space.PointMap R) :
    (D.tensor E).along p ⟶ᵈ (D.along p).tensor (E.along p) :=
  D.tensorCmp E (QP.alongFunctor p)

lemma pt_along (q : k →+* ℂ) :
    (D.along p).pt q = D.total (p.param q) :=
  rfl

abbrev pullAlong (g : Z ⟶ Y) :
    D.along (p.pull g.hom) ⟶ᵈ D.along p :=
  D.nat (QP.pullAlongNat p g)

/-- Include fiber after base change. -/
abbrev fiberAlong {q : k →+* S} (y : Y.space.pt q) :
    D.bc (p.app q y) ⟶ᵈ (D.along p).bc q :=
  D.nat (QP.fiberAlongNat (QP.paramBC p q) y)

/- (D.fiberAlong p y).pt t is definitionally
`D.ptIncl' (p.param (t.comp q)) (Y.space.map t rfl y) (p.naturality t rfl y)`. -/

lemma ptIncl'_of_eq (σ : Param R B) (b c : B) (e : b = c) :
    D.ptIncl' σ b (congrArg σ e.symm) = D.ptIncl σ c := by
  subst c
  exact ptIncl'_rfl ..

lemma pt_fiberAlong {q : k →+* ℂ} (y : Y.space.pt q) :
    (D.fiberAlong p y).pt (.id ℂ) = D.ptIncl (p.param q) y :=
  D.ptIncl'_of_eq (p.param q) _ _ (Y.space.map_id y)

variable (σ : Param k B)

abbrev alongTotal :
    ((D.along p).total σ).Iso (D.total (p.paramTotal σ)) :=
  D.natIso (QP.alongTotal p σ)

abbrev alongFamily :
    D.family (p.paramTotal σ) ⟶ᵈ
      ((D.along p).family σ).pullT _ (Y.space.continuous_projTotal σ) :=
  D.nat (QP.alongFamily p σ)

/- (D.alongFamily p σ).fiber z is definitionally
`D.ptIncl (p.param (σ z.1)) z.2`. -/

end

section Restrict

variable (D) (a : k →+* R) (ha : a.Smooth)

abbrev restrictIncl : D ⟶ᵈ (D.restrict a ha).bc a :=
  D.nat (QP.restrictInclNat a ha)

abbrev restrictCounit (G : Dia (QP k)) (a : k →+* R) (ha : a.Smooth) :
    (G.bc a).restrict a ha ⟶ᵈ G :=
  G.nat (QP.restrictCounitNat a ha)

abbrev fiberRestrict {q : k →+* S} (b : (Sch.spec a).pt q) :
    D.bc b.1 ⟶ᵈ (D.restrict a ha).bc q :=
  D.nat (QP.fiberRestrictNat a ha b)

/- (D.fiberRestrict a ha b).pt t is definitionally
`D.ptIncl (Param.spec a (t.comp q)) ((Sch.spec a).map t rfl b)`. -/

lemma pt_fiberRestrict {q : k →+* ℂ} (b : (Sch.spec a).pt q) :
    (D.fiberRestrict a ha b).pt (.id ℂ) = D.ptIncl (Param.spec a q) b :=
  rfl

lemma fiberRestrict_eq {q : k →+* S} (b : (Sch.spec a).pt q) :
    D.fiberRestrict a ha b =
      (D.restrictIncl a ha).bc b.1 ≫ᵈ ((D.restrict a ha).bcTransport b.2).hom := by
  obtain ⟨b,rfl⟩ := b
  rw [bcTransport_rfl]
  rfl

end Restrict

lemma fiberAlong_natural (f : D.Hom E n) (p : Y.space.PointMap R)
    {q : k →+* S} (y : Y.space.pt q) :
    f.bc _ ≫ᵈ E.fiberAlong p y = ((f.along p).bc q).pre (D.fiberAlong p y) :=
  naturality ..

lemma restrictIncl_natural (f : D.Hom E n) (a : k →+* R) (ha : a.Smooth) :
    f ≫ᵈ E.restrictIncl a ha = ((f.restrict a ha).bc a).pre (D.restrictIncl a ha) :=
  naturality f (QP.restrictInclNat a ha)

lemma fiberRestrict_natural (f : D.Hom E n) (a : k →+* R) (ha : a.Smooth)
    {q : k →+* S} (b : (Sch.spec a).pt q) :
    f.bc _ ≫ᵈ E.fiberRestrict a ha b =
      ((f.restrict a ha).bc q).pre (D.fiberRestrict a ha b) :=
  naturality ..

lemma Threaded.along (p : Y.space.PointMap R) {σ : Param k B}
    (h : D.Threaded (p.paramTotal σ)) (hy : Y.Threaded σ) :
    (D.along p).Threaded σ :=
  fun i => (h i).along p hy

lemma Woven.along (p : Y.space.PointMap R) (h : D.Woven) (hy : Y.Woven) :
    (D.along p).Woven :=
  fun i => (h i).along p hy

lemma Woven.restrict (h : D.Woven) (a : k →+* R) (ha : a.Smooth)
    (hay : (QP.spec a ha).Woven) :
    (D.restrict a ha).Woven :=
  h.along _ hay

end Dia
end Plate
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
