module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.QField
public import OAI.NumberTheory.BSD.RADCOM.RatReal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A wall label and thickness. Usually `J = ℤ`. -/
@[ext] structure Wall (J : Type) where
  v : QRow ℕ
  j : J
  t : ℝ

namespace Wall

variable {J : Type}

/-- Matrix grade. -/
def wt (p : Wall J) : HMat ℕ := p.t • p.v.sq

/-- Same label. -/
def Same (p q : Wall J) : Prop := p.v = q.v ∧ p.j = q.j

/-- Two distinct labels on the same row. -/
def Alt (p q : Wall J) : Prop := p.v = q.v ∧ p.j ≠ q.j

/-- Keep label and change thickness. -/
def setT (p : Wall J) (t : ℝ) : Wall J := { p with t := t }

/-- Add thicknesses, keeping left label. -/
instance : Add (Wall J) := ⟨fun p q => p.setT (p.t + q.t)⟩

/-- Subtract thicknesses, keeping left label. -/
instance : Sub (Wall J) := ⟨fun p q => p.setT (p.t - q.t)⟩

/-- Scale thickness. -/
instance {R : Type} [SMul R ℝ] : SMul R (Wall J) := ⟨fun r p => p.setT (r • p.t)⟩

end Wall

/-- Domain parameters for walls. Does not restrict site indices. -/
structure WallDom where
  Valid : HMat ℕ → Prop
  Ray : QRow ℕ → Prop
  Scalar : ℝ → Prop

namespace WallDom

/-- Allowed wall with thickness. -/
structure Step {J : Type} (D : WallDom) (p : Wall J) : Prop where
  ray : D.Ray p.v
  scalar : D.Scalar p.t
  nonneg : 0 ≤ p.t

/-- Domain closed under shifts along allowed rays, with scalars
forming an additive group containing the rationals. -/
structure Closed (D : WallDom) : Prop where
  rat {s} : RatReal s → D.Scalar s
  add {s t} : D.Scalar s → D.Scalar t → D.Scalar (s + t)
  neg {s} : D.Scalar s → D.Scalar (-s)
  step' {A v t} : D.Valid A → D.Ray v → D.Scalar t → D.Valid (A + t • v.sq)

/-- Domain inclusion. -/
structure Subdom (D D' : WallDom) : Prop where
  valid {A} : D.Valid A → D'.Valid A
  ray {v} : D.Ray v → D'.Ray v
  scalar {t} : D.Scalar t → D'.Scalar t

instance : LE WallDom := ⟨Subdom⟩

/-- Scalars: all real (`true`) or rational (`false`). -/
def scalar : Bool → ℝ → Prop
  | true => fun _ => True
  | false => RatReal

/-- Width entry field: real (`true`) or rational (`false`). -/
def field : Bool → QField
  | true => qReal
  | false => qRat

/-- Standard domain on a finite set of axes.
Wall rows remain rational also in real width systems. -/
def axes (s : Finset ℕ) (rw : Bool) : WallDom where
  Valid A := A.On s ∧ A.EntriesIn (field rw)
  Ray v := v.Cols s ∧ v.EntriesIn qRat ∧ v ≠ 0
  Scalar := scalar rw

/-- Rational widths and thicknesses. -/
abbrev rat (s : Finset ℕ) : WallDom := axes s false

/-- Real widths and thicknesses. -/
abbrev real (s : Finset ℕ) : WallDom := axes s true

end WallDom

/-- A width-graded system with wall action.
No properties in the data: laws are stated on various domains.
The width argument of `d` is the **source** width. -/
@[ext] structure WallRep (C : Sheet) (J : Type) where
  X : HMat ℕ → C.Ob
  d : Wall J → HMat ℕ → C.Arr

namespace WallRep

open Sheet
variable {C : Sheet} {J : Type}

variable (W : WallRep C J)

/-- Same action, specified by **target** width. -/
def into (p : Wall J) (A : HMat ℕ) : C.Arr :=
  W.d p (A - p.wt)

/-- Image at given target width. -/
def im (p : Wall J) (A : HMat ℕ) : C.Cut :=
  (W.into p A).im

/-- Translate the Width parameter. -/
def shift (B : HMat ℕ) : WallRep C J where
  X A := W.X (B + A)
  d p A := W.d p (B + A)

/-- Algebraic laws at valid starting widths. -/
structure Laws (D : WallDom) : Prop where
  on {A} {p : Wall J} : D.Valid A → D.Step p →
    W.d p A :ₒ W.X A ⟶ W.X (A + p.wt)
  zero {A} {p : Wall J} : D.Valid A → D.Step p → p.t = 0 →
    W.d p A = (W.X A).id
  add {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q → p.Same q →
    W.d (p + q) A = W.d q (A + p.wt) ⊚ W.d p A
  comm {A} {p q : Wall J} : D.Valid A → D.Step p → D.Step q →
    W.d q (A + p.wt) ⊚ W.d p A = W.d p (A + q.wt) ⊚ W.d q A

/-- Cover condition. Require the final two arrows of the Koszul square
to be jointly epi, if the first object is nonzero. -/
def Cover (D : WallDom) : Prop :=
  ∀ ⦃A⦄ ⦃p q : Wall J⦄, D.Valid A → D.Step p → D.Step q → p.Alt q →
    (W.X A).full ≠ ⊥ →
    (W.d q (A + p.wt)).im ⊔ (W.d p (A + q.wt)).im = (W.X (A + p.wt + q.wt)).full

/-- Morphism of wall systems on a domain. -/
structure Hom (D : WallDom) (W' : WallRep C J) (f : HMat ℕ → C.Arr) : Prop where
  on {A} : D.Valid A → f A :ₒ W.X A ⟶ W'.X A
  comm {A} {p : Wall J} : D.Valid A → D.Step p →
    f (A + p.wt) ⊚ W.d p A = W'.d p A ⊚ f A

/-- Isomorphism of wall systems on a domain. -/
structure Iso (D : WallDom) (W' : WallRep C J) (f : HMat ℕ → C.Arr) : Prop
    extends W.Hom D W' f where
  iso {A} : D.Valid A → (f A).Iso

/-- Strict equality on a domain. -/
structure Agree (D : WallDom) (W' : WallRep C J) : Prop where
  X {A} : D.Valid A → W.X A = W'.X A
  d {A} {p : Wall J} : D.Valid A → D.Step p → W.d p A = W'.d p A

end WallRep

end OAI.NumberTheory.BSD.RADCOM
