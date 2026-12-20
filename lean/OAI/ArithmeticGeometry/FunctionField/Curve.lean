module

public import OAI.ArithmeticGeometry.FunctionField.LineBundles
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Base curve and normalizations for BSD
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

structure Curve where
  k : Type
  [field : Field k]
  [finite : Finite k]
  X : Scheme.{0}
  π : X ⟶ Spec (.of k)
  smooth : Smooth π
  projective : Projective π
  connected : GeometricallyConnected π
  dim : Order.krullDim X = 1

attribute [instance] Curve.field Curve.finite

namespace Curve

variable (B : Curve)

def q := Nat.card B.k

structure Place where
  x : B.X
  closed : IsClosed ({x} : Set B.X)

variable {B}

def Place.q (v : B.Place) := Nat.card (B.X.residueField v.x)

abbrev Place.stalk (v : B.Place) := B.X.presheaf.stalk v.x

variable (B)

/-- Some facts about the base needed for statements. Also proved! -/
class Good : Prop where
  integral : IsIntegral B.X
  noetherian : IsLocallyNoetherian B.X
  codim (v : B.Place) : Order.coheight v.x = 1
  finite (v : B.Place) : Finite (B.X.residueField v.x)

attribute [instance] Good.integral Good.noetherian

section
variable {B} [B.Good]

/-- Order at v of the given rational section (a times the generic frame). -/
def orderAt (L : Line B.X) (a : B.X.functionFieldˣ) (v : B.Place) : ℤ :=
  let η := genericPoint B.X
  have h : η ∈ L.U v.x :=
    ((genericPoint_spec B.X).specializes (show v.x ∈ Set.univ from trivial)).mem_open
      (L.U v.x).isOpen (L.mem _)
  B.X.ord ((a : B.X.functionField) * (germ (L.g v.x η) η ⟨h, L.mem _⟩).val) v.x

variable (B)

structure Degrees (P : Picard) where
  degree : P.Pic B.X → ℝ
  support (L : Line B.X) (a : B.X.functionFieldˣ) : {v : B.Place | orderAt L a v ≠ 0}.Finite
  log_normalization (L : Line B.X) (a : B.X.functionFieldˣ) :
    degree (P.cl L) = ∑ᶠ v : B.Place, Real.log v.q * (orderAt L a v : ℝ)

end

/-- Function field data for apprehending the statement.
Used at `canonical` below. -/
class Generic extends Good B where
  K : Type
  [fieldK : Field K]
  η : Spec (.of K) ⟶ B.X
  incl (v : B.Place) : v.stalk →+* K

attribute [implicit_reducible, instance] Generic.fieldK

export Generic (K η)

/-- The function field and structure maps. -/
abbrev canonical [Good B] : Generic B where
  K := B.X.functionField
  η := B.X.fromSpecStalk (genericPoint B.X)
  incl _ := algebraMap _ _

variable [Generic B]

open IsLocalRing

/-- Completions: fraction fields of adic completions. -/
class Completions where
  Ohat (v : B.Place) : Type
  [ring (v : B.Place) : CommRing (Ohat v)]
  domain (v : B.Place) : IsDomain (Ohat v)
  completeIso (v : B.Place) :
    AdicCompletion (maximalIdeal v.stalk) v.stalk ≃+* Ohat v
  Kv (v : B.Place) : Type
  [field (v : B.Place) : Field (Kv v)]
  [algebra (v : B.Place) : Algebra (Ohat v) (Kv v)]
  fraction (v : B.Place) : IsFractionRing (Ohat v) (Kv v)
  localization (v : B.Place) : B.K →+* Kv v
  compatible (v : B.Place) (a : v.stalk) :
    localization v (Generic.incl v a) =
      algebraMap (Ohat v) (Kv v) (completeIso v (algebraMap _ _ a))

attribute [implicit_reducible, instance] Completions.ring Completions.field Completions.algebra

namespace Place

export Completions (Ohat localization)

variable {B} [B.Completions]

abbrev K (v : B.Place) := Completions.Kv v

end Place
end Curve
end OAI.ArithmeticGeometry.FunctionField
