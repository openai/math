module

public import OAI.NumberTheory.Langlands.ED.Torsion.Period
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Cap geometry API

Quartic embedding by four coordinates. Package of the point-**line**
functor on algebras and degree control using arbitrary **caps**,
projector matrices onto these lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

abbrev Vec := Fin 4
abbrev Mat (R : Type) := Matrix Vec Vec R
abbrev Vars := Vec × Vec

/-- Coordinates for a quartic embedding. -/
class Quartic where
  coords : P → Vec → K0
  coords_ne (x) : coords x ≠ 0
  proj_iff {x y} : (∃ c : K0, c • coords x = coords y) ↔ red x = red y

export Quartic (coords coords_ne proj_iff)

variable [Quartic]
variable {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]

/-- Compatibility with torsion evaluations. -/
class QuarticLaws [Division] [TorsionData] : Prop where
  basis : ∃ b : Module.Basis Vec K0 (sectionSpace 4), ∀ x i, coords x i = (b i).val x
  coords_section (i) : (fun x => coords x i) ∈ sectionSpace 4

export QuarticLaws (coords_section)

/-- Projector onto a unimodular column line. -/
def Projects (Q : Mat R) (v : Vec → R) : Prop :=
  ∃ r : Vec → R, v ⬝ᵥ r = 1 ∧ Q = Matrix.vecMulVec v r

/-- A scalar reference cap. -/
def IsRef (x : P) (Q : Mat K0) : Prop := Projects Q (coords x)

abbrev eval (Q : Mat R) : MvPolynomial Vars K0 →ₐ[K0] R :=
  MvPolynomial.aeval (fun ij => Q ij.1 ij.2)

/-- Equations of the reference family, imposed over algebras. -/
def Valid (Q : Mat R) : Prop :=
  ∀ p, (∀ x Q₀, IsRef x Q₀ → eval Q₀ p = 0) → eval Q p = 0

def entries (Q : Mat R) : Set R := {x | ∃ i j, x = Q i j}

/-- Built from a set of inputs by polynomials of bounded degree. -/
inductive Built (s : Set R) : ℕ → R → Prop
  | const (d : ℕ) (a : K0) : Built s d (algebraMap K0 R a)
  | var {a : R} (ha : a ∈ s) : Built s 1 a
  | add {d : ℕ} {a b : R} : Built s d a → Built s d b → Built s d (a+b)
  | mul {d e : ℕ} {a b : R} : Built s d a → Built s e b → Built s (d+e) (a*b)

/-- Scalar polynomial operation on ι matrices. -/
abbrev Poly (ι : Type) := MvPolynomial (ι × Vars) K0

def subst {ι : Type} (Q : ι → Mat R) : Poly ι →ₐ[K0] R :=
  MvPolynomial.aeval (fun a => Q a.1 a.2.1 a.2.2)

def op {ι : Type} (p : Mat (Poly ι)) (Q : ι → Mat R) : Mat R :=
  p.map (subst Q)

open scoped Classical in
class Package where
  Line (R : Type) [CommRing R] [Algebra K0 R] : Type
  [lineGroup (R : Type) [CommRing R] [Algebra K0 R] : AddCommGroup (Line R)]
  Caps {R : Type} [CommRing R] [Algebra K0 R] : Mat R → Line R → Prop
  tor (R : Type) [CommRing R] [Algebra K0 R] : DeckMod →+ Line R
  map {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S] :
    (R →ₐ[K0] S) → (Line R →+ Line S)
  exists_caps {R : Type} [CommRing R] [Algebra K0 R] (x : Line R) : ∃ Q, Caps Q x
  valid_iff {R : Type} [CommRing R] [Algebra K0 R] (Q : Mat R) : Valid Q ↔ ∃ x, Caps Q x
  caps_iff {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {x} (h : Caps Q x) (Q') :
    Caps Q' x ↔ Q * Q' = Q' ∧ Q' * Q = Q
  unique {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {x y} :
    Caps Q x → Caps Q y → x = y
  map_caps {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]
    {Q : Mat R} {x} (h : Caps Q x) (f : R →ₐ[K0] S) : Caps (Q.map f) (map f x)
  ref_caps {R : Type} [CommRing R] [Algebra K0 R]
    {x Q} (h : IsRef x Q) : Caps (Q.map (algebraMap K0 R)) (tor R (red x))
  trace_eq {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {x}
    (h : Caps Q x) : Matrix.trace Q = 1
  sandwich {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {x}
    (h : Caps Q x) (A) : Q * A * Q = Matrix.trace (Q * A) • Q

  plusPoly : Mat (Poly Bool)
  mulPoly (n : ℤ) : Mat (Poly Unit)
  indPoly (n : ℕ) (x : DeckMod) : Poly Unit
  plus_caps {R : Type} [CommRing R] [Algebra K0 R] {Q Q' : Mat R} {x y} :
    Caps Q x → Caps Q' y → Caps (op plusPoly (fun b => if b then Q' else Q)) (x+y)
  plus_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Bool → Mat R) (i j) :
    Built (entries (Q false) ∪ entries (Q true)) 10 (op plusPoly Q i j)
  mul_caps {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {x} (h : Caps Q x) (n : ℤ) :
    Caps (op (mulPoly n) (fun _ => Q)) (n • x)
  mul_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Mat R) (n : ℤ) (i j) :
    Built (entries Q) (2*n.natAbs^2 + 1) (op (mulPoly n) (fun _ => Q) i j)
  ind_eq {R : Type} [CommRing R] [Algebra K0 R] {Q : Mat R} {n : ℕ} (hn : 0 < n)
    {x : DeckMod} (hx : n • x = 0) (h : Caps Q (tor R x)) (y) :
    subst (fun _ => Q) (indPoly n y) = if x = y then 1 else 0
  ind_deg {R : Type} [CommRing R] [Algebra K0 R] (Q : Mat R) (n : ℕ) (y) :
    Built (entries Q) (n^2) (subst (fun _ => Q) (indPoly n y))

attribute [instance_reducible, instance] Package.lineGroup
export Package (Line Caps tor map exists_caps valid_iff caps_iff plusPoly mulPoly indPoly)

variable [Package]

def plus (Q Q' : Mat R) : Mat R :=
  op plusPoly (fun b => if b then Q' else Q)

def times (n : ℤ) (Q : Mat R) : Mat R :=
  op (mulPoly n) (fun _ => Q)

def indicator (n : ℕ) (y : DeckMod) (Q : Mat R) : R :=
  subst (fun _ => Q) (indPoly n y)

lemma plus_built (Q Q' : Mat R) (i j) :
    Built (entries Q ∪ entries Q') 10 (plus Q Q' i j) :=
  Package.plus_deg (fun b => if b then Q' else Q) i j

lemma times_built (Q : Mat R) (n : ℤ) (i j) :
    Built (entries Q) (2*n.natAbs^2+1) (times n Q i j) := Package.mul_deg ..

lemma indicator_built (Q : Mat R) (n : ℕ) (y) :
    Built (entries Q) (n^2) (indicator n y Q) := Package.ind_deg ..

namespace Package.Caps

variable {Q : Mat R} {x : Line R}

lemma valid (h : Caps Q x) : Valid Q := (valid_iff _).mpr ⟨_,h⟩

lemma unique (h : Caps Q x) {y} (hy : Caps Q y) : x = y := Package.unique h hy

lemma idem (h : Caps Q x) : Q * Q = Q := ((caps_iff h _).mp h).1

lemma trace_eq (h : Caps Q x) : Matrix.trace Q = 1 := Package.trace_eq h

lemma sandwich (h : Caps Q x) (A) : Q*A*Q = Matrix.trace (Q*A) • Q := Package.sandwich h A

lemma map (h : Caps Q x) (f : R →ₐ[K0] S) : Caps (Q.map f) (Package.map f x) :=
  map_caps h f

lemma plus (h : Caps Q x) {Q' y} (hy : Caps Q' y) : Caps (Cap.plus Q Q') (x+y) :=
  plus_caps h hy

lemma times (h : Caps Q x) (n : ℤ) : Caps (Cap.times n Q) (n • x) := mul_caps h n

end Package.Caps

open scoped Classical in
lemma indicator_eq {n : ℕ} (hn : 0 < n) {x : DeckMod} (hx : n • x = 0)
    {Q : Mat R} (h : Caps Q (tor R x)) (y) :
    indicator n y Q = if x = y then 1 else 0 :=
  Package.ind_eq hn hx h y

lemma IsRef.caps {x Q} (h : IsRef x Q) (R : Type) [CommRing R] [Algebra K0 R] :
    Caps (Q.map (algebraMap K0 R)) (tor R (red x)) := Package.ref_caps h

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
