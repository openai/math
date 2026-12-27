module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie

/-!
# Néron models, identity components and Tamagawa numbers

Definitions used in formulating headline theorems. See subsequent API files for properties.
All choices in the definitions are made via epsilon from defining universal properties; we
handle non-existence via default values (which do not occur, given the classical existence
theorems).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open AlgebraicGeometry CategoryTheory Function

variable {K : Type} [Field K]

/-- An `R`-group scheme with a morphism from its generic fiber. -/
structure GroupModel (R : Type) [CommRing R] [Algebra R K] (G : GS K) where
  scheme : GS R
  generic : scheme.bc (algebraMap R K) ⟶ G

namespace GroupModel

variable {R : Type} [CommRing R] [Algebra R K] {G : GS K} (M : GroupModel R G)

/-- Néron mapping property (lft version). -/
structure IsNeron : Prop where
  smooth : M.scheme.IsSmooth
  separated : M.scheme.Separated
  iso : IsIso M.generic
  ump : ∀ (X : Sch R), (∃ m : X.Model, Smooth m.obj.hom) →
    Bijective (fun f : X ⟶ M.scheme.space => f.bc (algebraMap R K))

/-- The map on integral points. -/
def points : M.scheme.pts R →+ G.pts K :=
  (M.generic.app (.id K)).comp (M.scheme.map (algebraMap R K) rfl)

/-- The map on Lie algebras from the integral Lie algebra. -/
def lie : M.scheme.Lie →ₗ[R] G.Lie :=
  (M.generic.lie.restrictScalars R).comp (M.scheme.lieExtend K)


instance : Nonempty (GroupModel R G) := by
  -- fallback trivial group
  let unit : GS R := {
    pt := fun _ => Unit
    map := fun _ _ => 0
    representable := ⟨{
      obj := Over.mk (𝟙 _)
      equiv := fun _ => ⟨fun _ => Over.mkIdTerminal.from _, fun _ => (),
        fun _ => rfl, fun _ => Over.mkIdTerminal.hom_ext _ _⟩
      naturality := fun _ _ _ => Over.mkIdTerminal.hom_ext _ _
    }⟩
  }
  exact ⟨⟨unit,0⟩⟩

end GroupModel

namespace GS

/-- The Néron model (lft version), when it exists. -/
def neron (G : GS K) (R : Type) [CommRing R] [Algebra R K] : GroupModel R G :=
  Classical.epsilon GroupModel.IsNeron

theorem neron_spec {R : Type} [CommRing R] [Algebra R K] {G : GS K}
    (h : ∃ M : GroupModel R G, M.IsNeron) : (G.neron R).IsNeron :=
  Classical.epsilon_spec h


/-- Characterization of the identity component, for `G` smooth of finite type:
universal target of morphisms into `G` from smooth finite type geometrically connected
groups. -/
structure IsNeutral {G H : GS K} (i : H ⟶ G) : Prop where
  smooth : H.IsSmooth
  finiteType : H.FiniteType
  geomConnected : H.GeomConnected
  ump : ∀ (X : GS K), X.IsSmooth → X.FiniteType → X.GeomConnected →
    Bijective (fun f : X ⟶ H => f ≫ i)

def neutralPair (G : GS K) : Σ H : GS K, H ⟶ G :=
  letI : Nonempty (Σ H : GS K, H ⟶ G) := ⟨⟨G, 𝟙 G⟩⟩
  Classical.epsilon (fun p => IsNeutral p.2)

/-- The identity component (for smooth groups of finite type over fields). -/
def neutral (G : GS K) : GS K := G.neutralPair.1

/-- Its inclusion morphism. -/
def neutralι (G : GS K) : G.neutral ⟶ G := G.neutralPair.2

end GS

section Local

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace AV

variable (A : AV F)

abbrev localNeron := A.toGS.neron (LocalInt F)

/-- Special fiber of the Néron model. -/
def special : GS (LocalRes F) :=
  A.localNeron.scheme.bc (IsLocalRing.residue (LocalInt F))

/-- Good reduction at the local field. -/
structure Good : Prop where
  isAV : A.special.IsAV
  proper : IsProper A.localNeron.scheme.scheme.hom

/-- Local Tamagawa number, i.e. number of cosets of rational points of
the identity component among all rational points of the special fiber.
Equivalently this counts rational points of the component group, by Lang's theorem.
-/
def localTamagawa : ℕ :=
  Nat.card ((A.special.pts (LocalRes F)) ⧸
    (A.special.neutralι.app (algebraMap (LocalRes F) (LocalRes F))).range)

/-- Integral Lie lattice at the local field. -/
def localLie : Submodule (LocalInt F) A.toGS.Lie := A.localNeron.lie.range

end AV

end Local

section Global

open NumberField

namespace AV

variable [NumberField K] [Places K] (A : AV K)

/-- Convenience abbreviation for the base change to the completion at a finite place. -/
abbrev locAV (v : FPlace K) : AV v.Completion :=
  A.bc (algebraMap K v.Completion)

/-- The integral Néron Lie lattice, as a ℤ-lattice in the Lie algebra over K.
Defined by the local lattices at all finite places, so no global model is needed.
(This is also the lattice in P8's intrinsic period definition:
by compatibility of Néron models with completion, the global Néron model, when
used, has local Lie lattices these ones.) -/
def integralLieZ : Submodule ℤ A.toGS.Lie :=
  ⨅ v : FPlace K, ((A.locAV v).localLie.restrictScalars ℤ).comap
    ((A.toGS.lieExtend v.Completion).restrictScalars ℤ)

lemma mem_integralLieZ (x : A.toGS.Lie) : x ∈ A.integralLieZ ↔
    ∀ v : FPlace K, A.toGS.lieExtend v.Completion x ∈ (A.locAV v).localLie :=
  Submodule.mem_iInf _

/-- Predicate for an integral basis of the Néron Lie algebra. Used over ℚ. -/
def IsNeronBasis {ι : Type*} (b : Module.Basis ι ℚ A.toGS.Lie) : Prop :=
  Submodule.span ℤ (Set.range b) = A.integralLieZ

/-- Good reduction at a finite place. -/
def GoodAt (v : FPlace K) : Prop := (A.locAV v).Good

/-- Local Tamagawa number `c_v(A)` at a finite place. -/
def tamagawa (v : FPlace K) : ℕ := (A.locAV v).localTamagawa

end AV

end Global
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
