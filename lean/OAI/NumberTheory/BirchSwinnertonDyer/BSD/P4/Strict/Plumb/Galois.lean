module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact

/-!
# Arithmetic localization diagrams over ℚ

These use all finite places indexed over `S` together with all (the one)
archimedean places. There is no Tate modification. The ordinary
and ambient compact complexes in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common` use a single product;
`galCover` and `ambientCover` realize the regrouping isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace Plumb
open BSD.Common

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable (S : Finset Nat.Primes) (R : Type) [CommRing R] (r : Ref ℚ)

abbrev gal : CRep R (GalS ℚ S) ⥤ Plumb S (ModuleCat R) where
  obj M :=
    { G := M.cochains
      B := (M.loc r (SPlace.arch S)).cochains
      L := fun q => (M.loc r (SPlace.rat q q.prop)).cochains
      arch := M.locAt r _
      fin := fun q => M.locAt r _ }
  map {M N} f :=
    { G := f.cochains
      B := (f.loc r _).cochains
      L := fun q => (f.loc r _).cochains
      arch := by
        apply Common.Nonneg.hom_ext CRep.cochains_isZero_neg
        intro; rfl
      fin := by
        intro q
        apply Common.Nonneg.hom_ext CRep.cochains_isZero_neg
        intro; rfl }
  map_id M := by
    apply hom_ext
    all_goals try intro q
    all_goals exact Common.Nonneg.hom_ext CRep.cochains_isZero_neg (fun _ => rfl)
  map_comp f g := by
    apply hom_ext
    all_goals try intro q
    all_goals exact Common.Nonneg.hom_ext CRep.cochains_isZero_neg (fun _ => rfl)


variable {S R} in
abbrev galCover (M : CRep R (GalS ℚ S)) : Cover ((gal S R r).obj M) where
  T := M.localCochains r
  b := piComplex.π _ (SPlace.arch S)
  l := fun q => piComplex.π _ (SPlace.rat q q.prop)
  f := M.locMap r
  fb := rfl
  fl _ := rfl
  split := Cover.isIso_split (SPlace.ratEquiv S) _ _ (piComplex.isLimit _)

/-- Recover the compact port from the compact complex. -/
def galRegroup : CRep.compactFunctor R S r ≅ gal S R r ⋙ port _ .C :=
  NatIso.ofComponents (fun M => (galCover r M).regroup) (by
    intro M N f
    exact Cover.natural (galCover r M) (galCover r N) ((gal S R r).map f) (f.localCochains r)
      (CRep.locMap_naturality r f) rfl (fun _ => rfl))


abbrev ambient : CRep R (GalS ℚ S) ⥤ Plumb S (ModuleCat R) where
  obj M :=
    { G := M.homogeneous
      B := (M.loc r (SPlace.arch S)).ambient (r.loc _)
      L := fun q => (M.loc r (SPlace.rat q q.prop)).ambient (r.loc _)
      arch := M.ambientLocAt r _
      fin := fun _ => M.ambientLocAt r _ }
  map f :=
    { G := f.ambient _
      B := (f.loc r _).ambient _
      L := fun _ => (f.loc r _).ambient _
      arch := Common.Nonneg.hom_ext CRep.ambient_isZero_neg (fun _ => rfl)
      fin := fun _ => Common.Nonneg.hom_ext CRep.ambient_isZero_neg (fun _ => rfl) }
  map_id M := by
    apply hom_ext
    all_goals try intro q
    all_goals exact Common.Nonneg.hom_ext CRep.ambient_isZero_neg (fun _ => rfl)
  map_comp f g := by
    apply hom_ext
    all_goals try intro q
    all_goals exact Common.Nonneg.hom_ext CRep.ambient_isZero_neg (fun _ => rfl)

variable {S R} in
abbrev ambientCover (M : CRep R (GalS ℚ S)) : Cover ((ambient S R r).obj M) where
  T := M.ambientLocal r
  b := piComplex.π _ (SPlace.arch S)
  l := fun q => piComplex.π _ (SPlace.rat q q.prop)
  f := M.ambientLocMap r
  fb := rfl
  fl _ := rfl
  split := Cover.isIso_split (SPlace.ratEquiv S) _ _ (piComplex.isLimit _)


def ambientRegroup :
    CRep.ambientCompactFunctor R S r ≅ ambient S R r ⋙ port _ .C :=
  NatIso.ofComponents (fun M => (ambientCover r M).regroup) (by
    intro M N f
    exact Cover.natural (ambientCover r M) (ambientCover r N)
      ((ambient S R r).map f) (f.ambientLocal r)
      (CRep.ambientLocMap_naturality r f) rfl (fun _ => rfl))

/-- Passing from the ambient to the ordinary presentation. -/
abbrev ambientRes : ambient S R r ⟶ gal S R r where
  app M :=
    { G := M.ambientRes _
      B := (M.loc r _).ambientRes _
      L := fun _ => (M.loc r _).ambientRes _
      arch := CRep.ambientRes_locAt r _
      fin := fun _ => CRep.ambientRes_locAt r _ }
  naturality M N f := by
    apply hom_ext
    · exact CRep.ambientRes_naturality f
    · exact CRep.ambientRes_naturality (f.loc r (SPlace.arch S))
    · intro q
      exact CRep.ambientRes_naturality (f.loc r (SPlace.rat q q.prop))

lemma port_add {ι : Type} [Finite ι] {A : Type*} [Category* A] [Abelian A]
    {X Y : Plumb ι A} (f g h : X ⟶ Y)
    (hg : f.G = g.G + h.G) (hb : f.B = g.B + h.B)
    (hl : ∀ v, f.L v = g.L v + h.L v) (x : Port ι) :
    (port A x).map f = (port A x).map g + (port A x).map h := by
  have hd : f.D = g.D + h.D := by
    rw [← mappingFiber.map_add]
    unfold Hom.D
    congr 1
  have hp : f.P = g.P + h.P := by
    apply biproduct.hom_ext; intro v
    rw [Preadditive.add_comp, biproduct.map_π, biproduct.map_π, biproduct.map_π,
      hl, Preadditive.comp_add]
  cases x with
  | G => exact hg
  | B => exact hb
  | L v => exact hl v
  | D => exact hd
  | P => exact hp
  | C =>
    change f.C = g.C + h.C
    rw [← mappingFiber.map_add]
    unfold Hom.C
    congr 1

lemma gal_port_additive (x : Port S) : (gal S R r ⋙ port _ x).Additive where
  map_add {M N f g} := by
    refine port_add _ _ _ ?_ ?_ ?_ x
    · exact (CRep.cochainsFunctor R _).map_add (f := f) (g := g)
    · exact (CRep.cochainsFunctor R _).map_add
        (f := f.loc r (SPlace.arch S)) (g := g.loc r (SPlace.arch S))
    · intro v
      exact (CRep.cochainsFunctor R _).map_add
        (f := f.loc r (SPlace.rat v v.prop)) (g := g.loc r (SPlace.rat v v.prop))

end Plumb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
