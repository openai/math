module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Strict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Auxiliary structure to construct a Coh over a fixed generic
category. Use via `O.coh`, not directly. Note `O.coh.C` is only defeq
`O.C` at default transparency. -/
structure Coh.Over (G : Sheet) [G.Tensor] [G.Length] where
  C : Sheet
  [ab : C.Ab]
  [tensor : C.Tensor]
  [rightExact : C.RightExact]
  [rectangle : C.Rectangle]
  η : C.Map G
  [total : η.Total]
  [pp : η.PP]
  [sym : η.Sym]
  charge : C.Charge
  Bundle : C.Ob → Prop
  bundle_iff (A) : Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → η.cut U = ⊥ → U = ⊥
  pos (A) : (η.ob A).rk = 0 → A.full ≠ ⊥ → 0 < charge.obj A
  torsion (A : C.Ob) : ∃ U, U ≤ A.full ∧ η.cut U = ⊥ ∧ Bundle (A.quot U)
  cover (A) : ∃ p : C.Arr, p.tgt = A ∧ Bundle p.src ∧ p.Epi
  one : Bundle 1
  mul {A B} : Bundle A → Bundle B → Bundle (A * B)
  flat {A} : Bundle A → A.Flat
  d_mul {A} (h : Bundle A) (B) :
    charge.obj (A * B) = (η.ob A).rk * charge.obj B + charge.obj A * (η.ob B).rk

/-- Coherent arithmetic category (algebraic core). -/
structure Coh where
  G : Sheet
  [gAb : G.Ab]
  [gTensor : G.Tensor]
  [gBiexact : G.Biexact]
  [gRectangle : G.Rectangle]
  [gStrictZero : G.StrictZero]
  [gTag : G.Tag]
  [gLength : G.Length]
  [gRanked : G.Ranked]
  [gProductLength : G.ProductLength]
  over : OAI.NumberTheory.BSD.RADCOM.Coh.Over G

namespace Coh

attribute [instance] gAb gTensor gBiexact gRectangle gStrictZero gTag gLength gRanked
  gProductLength

abbrev Over.coh {G : Sheet} [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero]
    [G.Tag] [G.Length] [G.Ranked] [G.ProductLength]
    (O : Over G) : Coh := ⟨G, O⟩

variable (W : Coh)

/-- The underlying abelian category. Semireducible so typeclass
indexing sees `Coh.C`, even with `Over.coh`. -/
def C : Sheet := W.over.C

instance : W.C.Ab := W.over.ab
instance : W.C.Tensor := W.over.tensor
instance : W.C.RightExact := W.over.rightExact
instance : W.C.Rectangle := W.over.rectangle

/-- Generic fiber functor. -/
def η : W.C.Map W.G := W.over.η

instance : W.η.Total := W.over.total
instance : W.η.PP := W.over.pp
instance : W.η.Sym := W.over.sym

def charge : W.C.Charge := W.over.charge
def Bundle : W.C.Ob → Prop := W.over.Bundle

def d (A : W.C.Ob) : ℝ := W.charge A.full
def r (A : W.C.Ob) : ℝ := (W.η.ob A).rk

/-- Torsion objects. -/
def Tor (A : W.C.Ob) : Prop := W.r A = 0

theorem bundle_iff (A) :
    W.Bundle A ↔ ∀ ⦃U⦄, U ≤ A.full → W.η.cut U = ⊥ → U = ⊥ :=
  W.over.bundle_iff A

theorem tor_pos {A} (h : W.Tor A) : A.full ≠ ⊥ → 0 < W.d A :=
  W.over.pos A h

theorem exists_torsion (A : W.C.Ob) :
    ∃ U, U ≤ A.full ∧ W.η.cut U = ⊥ ∧ W.Bundle (A.quot U) :=
  W.over.torsion A

theorem exists_cover (A) : ∃ p : W.C.Arr, p.tgt = A ∧ W.Bundle p.src ∧ p.Epi :=
  W.over.cover A

theorem bundle_one : W.Bundle 1 := W.over.one

theorem Bundle.mul {W : Coh} {A B} (hA : W.Bundle A) (hB : W.Bundle B) :
    W.Bundle (A * B) :=
  W.over.mul hA hB

theorem Bundle.flat {W : Coh} {A} (h : W.Bundle A) : A.Flat :=
  W.over.flat h

theorem d_mul {A} (hA : W.Bundle A) (B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B :=
  W.over.d_mul hA B

/-- Subobject has bundle quotient. Does not require bundle ambient. -/
structure Saturated (A : W.C.Ob) (U : W.C.Cut) : Prop where
  le : U ≤ A.full
  bundle : W.Bundle (A.quot U)

/-- Saturated lift of a rational cut. -/
def sat (A : W.C.Ob) (X : W.G.Cut) : W.C.Cut :=
  Classical.epsilon fun U => W.Saturated A U ∧ W.η.cut U = X

/-- Prefix, i.e., object of the saturation. -/
def pre (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.sub (W.sat A X)

/-- Quotient by the saturation. -/
def post (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob := A.quot (W.sat A X)

/-- Inclusion of the saturation. -/
def inc (A : W.C.Ob) (X : W.G.Cut) : W.C.Arr := A.incl (W.sat A X)

/-- Projection from the saturation sequence. -/
def proj (A : W.C.Ob) (X : W.G.Cut) : W.C.Arr := A.proj (W.sat A X)

/-- Cut on a bundle. -/
structure Host (A : W.C.Ob) (X : W.G.Cut) : Prop where
  bundle : W.Bundle A
  le : X ≤ (W.η.ob A).full

/-- Rational cut. -/
structure Reg (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Host A X where
  lift : ∃ U, U ≤ A.full ∧ W.η.cut U = X

/-- Rank-closure of rational cuts. -/
structure Visible (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Host A X where
  mem_closure : X ∈ closure {Y | W.Reg A Y}

/-- Cut degree (use on rational cuts only). -/
def deg (A : W.C.Ob) (X : W.G.Cut) : ℝ := W.charge (W.sat A X)

/-- Generic arrow admitting integral lift. -/
structure Integral (A B : W.C.Ob) (g : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : g :ₒ W.η.ob A ⟶ W.η.ob B
  lift : ∃ f, (f :ₒ A ⟶ B) ∧ W.η.arr f = g

open Classical in
/-- The lift, when integral. -/
def lift (A B : W.C.Ob) (g : W.G.Arr) : W.C.Arr :=
  if h : W.Integral A B g then h.lift.choose else A.zero B

/-- Bundle inclusion over literal generic identity. -/
structure Below (A B : W.C.Ob) : Prop
    extends W.Integral A B (W.η.ob A).id

/-- Inclusion arrow for `Below`. -/
def incl (A B : W.C.Ob) : W.C.Arr := W.lift A B (W.η.ob A).id

/-- Form over the unit. Not asserting invertibility. -/
structure Line (L : W.C.Ob) : Prop where
  bundle : W.Bundle L
  eta : W.η.ob L = 1

/-- Transport a bundle along a generic isomorphism. -/
def transport (A : W.C.Ob) (g : W.G.Arr) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨0⟩
  Classical.epsilon fun B => ∃ f, (f :ₒ A ⟶ B) ∧ f.Iso ∧ W.η.arr f = g

/-- Rank completeness and degree regularity. -/
class Metric : Prop where
  complete : W.G.Complete
  closed {A} : W.Bundle A →
    IsClosed {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1}
  bdd {A} : W.Bundle A → ∃ c, ∀ ⦃X⦄, W.Reg A X → W.deg A X ≤ c

attribute [instance] Metric.complete

class Dense : Prop where
  visible {A X} : W.Host A X → W.Visible A X

class TorComplete : Prop where
  completeOn {A} : W.Tor A → W.charge.CompleteOn A.full

class Strict where
  [tag : W.C.Tag]
  [zero : W.C.StrictZero]
  [strict : W.η.Strict]
  roof : W.C.Ob → W.C.Arr
  roof_tgt (A) : (roof A).tgt = A
  roof_src (A) : W.Bundle (roof A).src
  roof_epi (A) : (roof A).Epi
  roof_id {A} : W.Bundle A → roof A = A.id
  rename {p : W.C.Arr} {i : W.G.Arr} :
    p.Epi → W.Bundle p.src → i.Iso → i.src = W.η.ob p.tgt →
    ∃ f : W.C.Arr, f.src = p.tgt ∧ f.Iso ∧ W.η.arr f = i ∧
      (¬ W.Bundle p.tgt → f ⊚ p = roof f.tgt)
  compare {f : W.C.Arr} :
    f.Iso → W.η.arr f = (W.η.ob f.src).id →
    (¬ W.Bundle f.src → f ⊚ roof f.src = roof f.tgt) →
    f = f.src.id
  roof_mul {A B} :
    ¬ W.Bundle (A * B) → roof (A * B) = roof A * roof B
  roof_plus (A B) : roof (A ⊞ B) = roof A ⊞ roof B
  roof_tag (A r) :
    (roof (A.tag r)).src = (roof A).src.tag r ∧
      roof (A.tag r) ⊚ (roof A).src.enter r = A.enter r ⊚ roof A
  roof_quot {A : W.C.Ob} {U} :
    U ≤ A.full → ¬ W.Bundle (A.quot U) → roof (A.quot U) = A.proj U ⊚ roof A
  roof_sub {A : W.C.Ob} {U} :
    U ≤ A.full → ¬ W.Bundle (A.sub U) →
    A.incl U ⊚ roof (A.sub U) = roof A ⊚ (roof A).src.incl ((roof A).comap U)

attribute [instance_reducible] Strict.tag
attribute [instance] Strict.tag Strict.zero Strict.strict

def roof [W.Strict] : W.C.Ob → W.C.Arr := Strict.roof

end Coh
end OAI.NumberTheory.BSD.RADCOM
