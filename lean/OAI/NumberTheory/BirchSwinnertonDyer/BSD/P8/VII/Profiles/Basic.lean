module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles

open BSD.Common AlgebraicGeometry CategoryTheory

/-- Test field for geometric points over the base. -/
structure Spark (R : Type) [CommRing R] where
  K : Type
  [field : Field K]
  [ac : IsAlgClosed K]
  ι : R →+* K

attribute [instance] Spark.field Spark.ac

/-- Test for specialization of geometric points. -/
structure Place (R : Type) [CommRing R] where
  gen : Spark R
  special : Spark R
  O : ValuationSubring gen.K
  ι : R →+* O
  π : O →+* special.K
  [localHom : IsLocalHom π]
  generic : O.subtype.comp ι = gen.ι
  residue : π.comp ι = special.ι

attribute [instance] Place.localHom

universe u

/-- Abstract geometric-point data for the group scheme we want to build. -/
structure Profile (R : Type) [CommRing R] where
  pt : Spark R → Type u
  [add (s : Spark R) : AddCommGroup (pt s)]
  map {s t : Spark R} (i : s.K →+* t.K) : i.comp s.ι = t.ι → pt s →+ pt t
  injective {s t : Spark R} (i : s.K →+* t.K) (h : i.comp s.ι = t.ι) :
    Function.Injective (map i h)
  sp (b : Place R) : pt b.gen →+ pt b.special

attribute [instance] Profile.add

variable {R : Type} [CommRing R]

/-- Map from a scheme into the geometric-point data. -/
structure Mark (P : Profile R) (X : Sch R) where
  app (s : Spark R) : X.pt s.ι → P.pt s
  natural {s t : Spark R} (i : s.K →+* t.K) (h : i.comp s.ι = t.ι) (x : X.pt s.ι) :
    app t (X.map i h x) = P.map i h (app s x)
  specialize (b : Place R) (x : X.pt b.ι) :
    P.sp b (app _ (X.map _ b.generic x)) = app _ (X.map _ b.residue x)

/-- A chart, with criterion to ensure it will embed as an open. -/
structure Chart (P : Profile R) where
  X : Sch R
  aff : X.Aff
  smooth : Smooth X.scheme.hom
  mark : Mark P X
  injective (s : Spark R) : Function.Injective (mark.app s)
  reflect {s t : Spark R} (i : s.K →+* t.K) (h : i.comp s.ι = t.ι) (z : P.pt s) :
    P.map i h z ∈ Set.range (mark.app t) → z ∈ Set.range (mark.app s)
  lift (b : Place R) (z : P.pt b.gen) :
    P.sp b z ∈ Set.range (mark.app b.special) →
      ∃ x : X.pt b.ι, mark.app _ (X.map _ b.generic x) = z

attribute [instance] Chart.aff Chart.smooth

def HasCharts (P : Profile R) : Prop :=
  ∃ (I : Type) (_ : Finite I) (c : I → Chart P),
    ∀ (s : Spark R) (z : P.pt s), ∃ i, z ∈ Set.range ((c i).mark.app s)

variable {P : Profile R} {X Y : Sch R}

@[simps] def Mark.pull (n : Mark P Y) (u : X ⟶ Y) : Mark P X where
  app s x := n.app s (u.app _ x)
  natural i h x := by rw [u.naturality, n.natural]
  specialize b x := by rw [u.naturality, n.specialize, u.naturality]

def Realizes (m : Mark P X) (n : Mark P Y) (u : X ⟶ Y) : Prop :=
  ∀ (s : Spark R) (x : X.pt s.ι), n.app s (u.app _ x) = m.app s x

/-- The result. -/
structure Model (P : Profile R) where
  G : GS R
  smooth : Smooth G.scheme.hom
  proper : IsProper G.scheme.hom
  mark : Mark P G.space
  bijective (s : Spark R) : Function.Bijective (mark.app s)
  add (s : Spark R) (x y : G.pt s.ι) : mark.app s (x + y) = mark.app s x + mark.app s y
  represents {X : Sch R} [Smooth X.scheme.hom] (m : Mark P X) :
    ∃ u, Realizes m mark u
  charts (c : Chart P) : ∃ u, Realizes c.mark mark u ∧ IsOpenImmersion u.scheme.left

attribute [instance] Model.smooth Model.proper

def Model.iso (M : Model P) (s : Spark R) : M.G.pt s.ι ≃+ P.pt s where
  toEquiv := Equiv.ofBijective _ (M.bijective s)
  map_add' := M.add s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles
