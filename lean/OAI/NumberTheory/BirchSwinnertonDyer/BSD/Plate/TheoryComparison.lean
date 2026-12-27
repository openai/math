module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.MayerCover

/-!
# Comparison theorems for algebraic theory

Flat base change; GAGA; derived restriction to the interior.
For restriction we use pole reduction on affine plaques, affine computation
of derived sections there, then finite Mayer-Vietoris.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic
variable {R S : Type} [CommRing R] [CommRing S]

namespace Sheaf.Map

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Sheaf X} {B : Sheaf Y}
  {f : CMap Y X} {u : A.Map f B} {s : A.Sub} {t : B.Sub}

lemma Maps.RΓ_restrict (h : u.Maps s t) (x) :
    t.RΓComparison ((u.subMap s t h).RΓ x) =
    u.RΓ.restrict s.RΓ t.RΓ h.RΓ (s.RΓComparison x) :=
  Subtype.ext (Γ.ext fun y => h.R_subMap y _)

lemma Maps.qi_RΓ_restrict (h : u.Maps s t) (q : (u.subMap s t h).RΓ.QI) :
    (u.RΓ.restrict s.RΓ t.RΓ h.RΓ).QI := by
  apply (DG.Hom.qi_of_bijective _ s.RΓComparison_bijective).comp_right_iff.mp
  rw [← show t.RΓComparison.comp (u.subMap s t h).RΓ =
    (u.RΓ.restrict _ _ h.RΓ).comp s.RΓComparison from DG.Hom.ext h.RΓ_restrict]
  exact (DG.Hom.qi_of_bijective _ t.RΓComparison_bijective).comp q

lemma Maps.qbc_RΓ_restrict
    [∀ x, Module R (A.stalk x)] [A.Linear R] [s.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S] [t.Linear S]
    (h : u.Maps s t) {a : R →+* S} (hu : u.Semilinear a)
    (q : (u.subMap s t h).RΓ.QBC a) :
    (u.RΓ.restrict s.RΓ t.RΓ h.RΓ).QBC a :=
  q.transport (hu.RΓ.restrict _ _ h.RΓ)
    (s.RΓComparison_linear _) (t.RΓComparison_linear _)
    (DG.Hom.qi_of_bijective _ s.RΓComparison_bijective)
    (DG.Hom.qi_of_bijective _ t.RΓComparison_bijective)
    h.RΓ_restrict

end Sheaf.Map

section Flat
variable [GoodBase R] [GoodBase S] (a : R →+* S)

namespace Alg

lemma bc_qbc (ha : a.Flat) (X) : ((bc a).app X).QBC a :=
  (Boundary.none X).formsBC_QBC a ha

end Alg

namespace AlgLog

lemma bc_qbc (ha : a.Flat) (K) : ((bc a).app K).QBC a :=
  K.D.formsBC_QBC a ha

lemma bc_F_qbc (ha : a.Flat) (p K) :
    (((bc a).restrict _ _ (bc_F a p)).app K).QBC a :=
  ((K.D.formsBC a).maps_tail₀ p).qbc_RΓ_restrict
    (K.D.formsBC_semilinear a) (K.D.formsBC_tail_QBC a ha p)

end AlgLog
end Flat

namespace Alg

lemma toHol_qi (X : QP ℂ) (h : X.Proj) : (toHol.app X).QI :=
  (Boundary.none X).formsHol_QI h

end Alg

namespace AlgLog

lemma toHol_qi (K) : (toHol.app K).QI :=
  K.D.formsHol_QI K.proj

lemma toHol_F_qi (p K) :
    ((toHol.restrict _ _ (toHol_F p)).app K).QI :=
  ((K.D.formsHol (.id ℂ)).maps_tail₀ p).qi_RΓ_restrict
    (K.D.formsHol_tail_QI K.proj p)

end AlgLog

/-! ## Logarithmic comparison -/

namespace Sheaf

private lemma restrict_step
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Sheaf X} {B : Sheaf Y}
    {f : CMap Y X} (u : A.Map f B) (qi : u.QI) (hf : IsOpenEmbedding f)
    {U : Set X} (hu : IsOpen U)
    (q : (A.R.resOn (V := U ∩ Set.range f) Set.inter_subset_left).QI) :
    (u.RΓOn (Set.mapsTo_preimage f U)).QI := by
  have m : Set.MapsTo f (f ⁻¹' U) (U ∩ Set.range f) := fun y hy => ⟨hy,y,rfl⟩
  have e : IsInducing (f.restrict m) :=
    IsInducing.subtypeVal.of_comp_iff.mp (hf.isInducing.comp IsInducing.subtypeVal)
  have p := u.RΓOn_qi_of_inducing
    (hu.inter hf.isOpen_range) (hu.preimage hf.continuous)
    m (fun y _ => qi y) e (by rintro _ ⟨hx,y,rfl⟩; exact ⟨y,hx,rfl⟩)
  have eq : u.RΓOn (Set.mapsTo_preimage f U) =
      (u.RΓOn m).comp (A.R.resOn Set.inter_subset_left) :=
    DG.Hom.ext fun _ => Γ.ext fun _ => rfl
  rw [eq]
  exact p.comp q

private lemma resolved
    {X : Type} [TopologicalSpace X] {A : Sheaf X} {U V : Set X}
    (k : V ⊆ U) (h : (A.resOn k).QI)
    (hu : (A.η.on U).QI) (hv : (A.η.on V).QI) :
    (A.R.resOn k).QI := by
  apply hu.comp_right_iff.mp
  have e : (A.R.resOn k).comp (A.η.on U) = (A.η.on V).comp (A.resOn k) :=
    DG.Hom.ext fun _ => Γ.ext fun _ => rfl
  rw [e]
  exact hv.comp h

end Sheaf

variable [GoodBase R]
variable {X Y : QP R}

namespace Boundary.Complement
variable {D : Boundary X} {u : Y ⟶ X}

private lemma comparison_plaque (h : D.Complement u) (p : D.Plaque) :
    (((none Y).formsPull D .alg u h.mapsTo).RΓOn
      (Set.mapsTo_preimage _ p.c.region)).QI := by
  have := h.isOpen
  refine Sheaf.restrict_step _ (h.formsPull_bijective .alg).qi
    (View.alg.isOpenEmbedding_map u) p.c.isOpen_region ?_
  have e : D.Inner = Set.range (View.alg.map u) := h.inner_eq
  obtain ⟨a,q⟩ := p.interior_comparison
  have g := Sheaf.resolved _ q (D.qi_η_on ⟨p.c,rfl⟩) (D.qi_η_on a)
  exact e ▸ g

/-- Algebraic log comparison. -/
lemma comparison (h : D.Complement u) :
    ((none Y).formsPull D .alg u h.mapsTo).RΓ.QI := by
  let g := (none Y).formsPull D .alg u h.mapsTo
  apply g.qi_RΓ_iff_univ.mpr
  refine Sch.All.univ_induction (X := X.space)
    (fun U => (g.RΓOn (Set.mapsTo_preimage _ U)).QI) ?_ ?_ ?_
  · apply DG.Hom.qi_of_bijective
    exact ⟨fun _ _ _ => Sheaf.Γ.ext (fun x => x.2.elim),
      fun _ => ⟨0, Sheaf.Γ.ext (fun x => x.2.elim)⟩⟩
  · intro x
    obtain ⟨p,hp⟩ := D.exists_plaque x
    refine ⟨p.c.region, p.c.region_mem hp.mem, ?_⟩
    rintro _ ⟨c,rfl⟩ k
    exact comparison_plaque h (p.shrink ((c.region_subset_iff _).mp k))
  · intro U V hu hv
    exact g.qi_RΓOn_union hu hv

end Boundary.Complement

lemma AlgLog.restrict_qi (K : SNC R) :
    ((AlgLog.restrict R).app K).QI :=
  K.good.comparison

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
