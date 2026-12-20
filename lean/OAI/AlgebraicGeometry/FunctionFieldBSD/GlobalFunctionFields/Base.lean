module

public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Base curves

Data for a global function field. We wrap stalks, residue fields and
function fields for elaborator performance. These are Mathlib types
and structures underneath.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Base curve. `p` records the characteristic. -/
structure Base where
  k : Type
  [field : Field k]
  [finite : Finite k]
  p : ℕ
  [char : CharP k p]
  X : Scheme.{0}
  π : X ⟶ Sp k
  [projective : IsProjective π]
  [smoothDim : SmoothOfRelativeDimension 1 π]
  [geomConn : GeometricallyConnected π]

attribute [instance] Base.field Base.finite Base.char
  Base.projective Base.smoothDim Base.geomConn

namespace Base
variable (B : Base)

/-- Constant field size -/
def q := Nat.card B.k

lemma prime : B.p.Prime := CharP.char_is_prime B.k _
instance : Fact B.p.Prime := ⟨B.prime⟩

instance : Smooth B.π := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp B.smoothDim).1

theorem rdim (x : B.X) : B.π.rdim x = 1 :=
  (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp B.smoothDim).2 x

instance : IsProper B.π := IsProjective.isProper _
instance : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.π
instance : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.π
instance : JacobsonSpace B.X := LocallyOfFiniteType.jacobsonSpace B.π

instance : IsIntegral B.X :=
  have : ConnectedSpace B.X := GeometricallyConnected.connectedSpace_of_subsingleton B.π
  B.π.isIntegral_of_smooth

/-- Function field -/
def K : Type := B.X.functionField
instance : Field B.K := inferInstanceAs (Field B.X.functionField)

/-- Generic point -/
def η : B.X.pt B.K := B.X.ptOs (genericPoint B.X)
def const : B.k →+* B.K := (B.π.pt B.η).toRingHom
instance : CharP B.K B.p := charP_of_injective_ringHom B.const.injective _

/-- Closed points / places -/
@[ext] structure V where
  x : B.X
  closed : IsClosed ({x} : Set B.X)

namespace V
variable {B} (v : B.V)

def O : Type := B.X.Os v.x
instance : CommRing v.O := inferInstanceAs (CommRing (B.X.Os v.x))
instance : Algebra v.O B.K := stalkFunctionFieldAlgebra _ v.x
instance : IsFractionRing v.O B.K :=
  inferInstanceAs (IsFractionRing (B.X.presheaf.stalk v.x) B.X.functionField)
instance : IsRegularLocalRing v.O := (B.π.smoothAt v.x).isRegularLocalRing
instance : IsDomain v.O := (B.π.smoothAt v.x).isDomain

def k : Type := B.X.residueField v.x
instance : Field v.k := inferInstanceAs (Field (B.X.residueField v.x))

def incl : v.O →+* B.K := algebraMap _ _
def res : v.O →+* v.k := B.X.res v.x
def localPt : B.X.pt v.O := B.X.ptOs v.x
def pt : B.X.pt v.k := B.X.ptRes v.x
def constO : B.k →+* v.O := (B.π.pt v.localPt).toRingHom
def const : B.k →+* v.k := (B.π.pt v.pt).toRingHom

instance : CharP v.O B.p := charP_of_injective_ringHom v.constO.injective _
instance : CharP v.k B.p := charP_of_injective_ringHom v.const.injective _

instance : LocallyOfFiniteType v.pt.hom :=
  isClosed_singleton_iff_locallyOfFiniteType.mp v.closed

instance : Finite v.k := by
  let := v.const.toAlgebra
  have h : Sp.map v.const = v.pt.hom ≫ B.π :=
    congrArg Scheme.pt.hom (Sp.pt_toRingHom (B.π.pt v.pt))
  have h : IsFinite (Sp.map v.const) := by
    rw [h]; exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : Module.Finite B.k v.k := (IsFinite.SpecMap_iff _).mp h
  exact Module.finite_of_finite B.k

lemma coheight : Order.coheight v.x = 1 := by
  have hm : IsMin v.x := by
    intro y h
    have hz : y = v.x := (show v.x ⤳ y from h).mem_closed v.closed rfl
    exact hz.ge
  simpa [B.rdim, Order.height_eq_zero.mpr hm] using (B.π.rdim_eq v.x).symm

instance : IsDiscreteValuationRing v.O := by
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  change IsLocalRing.embeddingDim (B.X.Os v.x) = 1
  have : IsRegularLocalRing (B.X.Os v.x) := inferInstanceAs (IsRegularLocalRing v.O)
  rw [← Nat.cast_inj (R := ℕ∞), ← Scheme.coheight_of_regular v.x, coheight, Nat.cast_one]

theorem localPt_incl : v.localPt.map v.incl = B.η := by
  apply Scheme.pt.ext
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk (show _ ⤳ v.x from (genericPoint_spec B.X).specializes trivial)

/-- Absolute residue degree -/
def deg : ℕ := Nat.log B.p (Nat.card v.k)
def q : ℕ := Nat.card v.k

end V

/-- Degree over the prime field -/
def deg : ℕ := Nat.log B.p B.q

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
