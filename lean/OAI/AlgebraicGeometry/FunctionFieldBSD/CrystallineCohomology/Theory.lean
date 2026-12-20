module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Package
/-!
# The crystal specification

Models admit packages, compatibly: for a fixed good test ring,
one can choose comparison matrices making the modules functorial
in the abelian scheme fibre mod p, even across different models.
These realize the matrices V for Verschiebung.
This is used for the local Euler factors.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open DualNumber
open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open AGp

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}

/-- A model base point on a test ring, specifying also the reduction point. -/
@[ext] structure Model.Pt (m : Model p π U) {T S : Type} [CommRing T] [CommRing S]
    (ρ : T →+* S) where
  s : R →+* T
  r : k →+* S
  comm : ρ.comp s = r.comp π

/-- Simultaneous package choices. -/
structure FamilyData where
  package {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} (m : Model p π U) : Package m

/-- Comparison at one test. -/
structure Comparison (C : FamilyData) (p : ℕ)
    {T S : Type} [CommRing T] [CommRing S] (ρ : T →+* S) where
  map
    {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
    {R' k' : Type} [CommRing R'] [CommRing k'] {π' : R' →+* k'}
    {A' : AGp (Sp k')} {U' : A'.UVE} {m' : Model p π' U'}
    (x : m.Pt ρ) (y : m'.Pt ρ) :
    HomOver A x.r A' y.r →+ Matrix m'.Idx m.Idx T
  map_id
    {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
    (x : m.Pt ρ) :
    map x x (.id A x.r) = 1
  map_comp
    {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
    {R' k' : Type} [CommRing R'] [CommRing k'] {π' : R' →+* k'}
    {A' : AGp (Sp k')} {U' : A'.UVE} {m' : Model p π' U'}
    {R'' k'' : Type} [CommRing R''] [CommRing k''] {π'' : R'' →+* k''}
    {A'' : AGp (Sp k'')} {U'' : A''.UVE} {m'' : Model p π'' U''}
    (x : m.Pt ρ) (y : m'.Pt ρ) (z : m''.Pt ρ)
    (f : HomOver A x.r A' y.r) (g : HomOver A' y.r A'' z.r) :
    map x z (g.comp f) = map y z g * map x y f
  reduction
    {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
    {R' k' : Type} [CommRing R'] [CommRing k'] {π' : R' →+* k'}
    {A' : AGp (Sp k')} {U' : A'.UVE} {m' : Model p π' U'}
    (x : m.Pt ρ) (y : m'.Pt ρ) (f : HomOver A x.r A' y.r)
    (v : U.E.TanAt x.r) :
    (map x y f).map ρ *ᵥ ((C.package m).eBasis.coord x.r v) =
      (C.package m').eBasis.coord y.r ((U.mapOver U' f).tanPt v)
  map_versch [Fact p.Prime]
    {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
    {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
    (x y : m.Pt ρ) {σ : T →+* T} (hσ : FrobLift p σ) (hs : σ.comp x.s = y.s)
    {h : (p : S) = 0} (e : (fro p h).comp x.r = y.r) :
    map y x (.versch A p h e) = (C.package m).V x.s σ

/-- The crystal. -/
class Theory where
  data : FamilyData
  comparison {p : ℕ} {T S : Type} [CommRing T] [CommRing S]
    (g : GoodTest p T) {ρ : T →+* S} (hr : Reduction p ρ) :
    Comparison data p ρ

abbrev Model.C [Theory] (m : Model p π U) : Package m :=
  Theory.data.package m

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
