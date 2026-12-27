module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Check

/-!
# The projective certificate

* group laws;
* standard smooth affine charts;
* generic primary test.

Quantifying over rings, fields, or characteristic-zero fields means:
quantifying over rings/fields/... AND tuples there. We'll recognize
these universal conditions with explicit polynomial identities.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

variable (M : Data)

/-- Variables 0 through n. -/
abbrev Vec (n : ℕ) (R : Type) := Fin (n+1) → R

def var (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩
@[simp] lemma var_val {n} (i : Fin (n+1)) : var n i = i :=
  Fin.ext (min_eq_left (by omega))

/-- Coefficient in ℤ[Z], Z intended for 1/N. -/
abbrev Ink := ℤ × ℕ

abbrev Script := Terms Ink ℕ

section

variable {R : Type} [CommRing R] (z : R) {n m : ℕ}

def ink (a : Ink) : R := a.1 * z ^ a.2

def mark (s : Script) (x : Vec n R) : R :=
  evalTerms (ink z) (x ∘ var n) s

def marks (s : List Script) (x : Vec n R) : Vec m R :=
  fun j => mark z (s.getD j.val []) x

end

/-! ## Operation -
The syntax records bihomogeneous subtraction charts as in the
specification, but over the level ring.
-/

abbrev LC := List (Terms Ink (ℕ × ℕ))

abbrev Table := List Ink × List LC

def chartQ (N : ℕ) (c : LC) : Chart :=
  c.map fun s => s.map fun t => (ink (N : ℚ)⁻¹ t.1,t.2)

def Printed (N : ℕ) (T : Table) : Prop :=
  M.origin = T.1.map (ink (N : ℚ)⁻¹) ∧ M.charts = T.2.map (chartQ N)

section group

variable (T : Table)
variable {R : Type} [CommRing R] (z : R)

def start : M.Tuple R :=
  fun i => ink z (T.1.getD i.val (0,0))

def formula (c : LC) (x y : M.Tuple R) : M.Tuple R :=
  fun j => evalTerms (ink z)
    (fun p => x (M.idx p.1) * y (M.idx p.2))
    (ofDegree M.d (c.getD j.val []))

def OK (x : M.Tuple R) : Prop := x ≠ 0 ∧ M.Lies x

def Gives (x y v : M.Tuple R) : Prop :=
  M.OK x ∧ M.OK y ∧ v ≠ 0 ∧ ∃ c ∈ T.2, M.formula z c x y = v

/-- The operation is well defined. Check over all fields on the base. -/
def Coherent (x y a b : M.Tuple R) : Prop :=
  M.OK (M.start T z) ∧
  (M.OK x → M.OK y → ∃ c ∈ T.2, M.formula z c x y ≠ 0) ∧
  (M.Gives T z x y a → M.Gives T z x y b → M.OK a ∧ M.Align a b)

/-- x−e=x; x−x=e; e−(e−x)=x; (x−y)−t=(x−t)−y. -/
def Laws (x y t a b u v : M.Tuple R) : Prop :=
  let e := M.start T z
  (M.Gives T z x e a → M.Align a x) ∧
  (M.Gives T z x x a → M.Align a e) ∧
  (M.Gives T z e x a → M.Gives T z e a b → M.Align b x) ∧
  (M.Gives T z x y a → M.Gives T z a t u →
   M.Gives T z x t b → M.Gives T z b y v → M.Align u v)

def GroupTest (N : ℕ) (T : Table) : Prop :=
  M.Printed N T ∧
    ∀ (F : Type) [Field F] (z : F), z*N=1 →
     (∀ x y a b, M.Coherent T z x y a b) ∧
     ∀ x y t a b u v, M.Laws T z x y t a b u v

end group

/-! ## Smooth chart -/

/-- Monic in variable zero, positive degree. -/
abbrev Root := ℕ × Script

def headTerms (n : ℕ) (r : Root) : Script :=
  ((1,0),List.replicate (r.1+1) 0) ::
    r.2.filter (fun t => t.2.countP (fun i => min i n == 0) ≤ r.1)

/-- Hypersurface: single equation in variables 0 through g, and
single function required invertible. -/
abbrev Surface := Root × Script

/-- Chart data: domain (an additional basic open, inside a
standard affine patch), surface, polynomial maps between them.
The enlarged tuple in either chart has **one extra first
variable**, the inverse. -/
abbrev Page := Script × Surface × List Script × List Script

def pageSurface (p : Page) : Surface := p.2.1

section

variable {R : Type} [CommRing R] (z : R) {n : ℕ}

def rowTail (x : Vec (n+1) R) : Vec n R := fun j => x j.succ

def root (r : Root) (x : Vec n R) : R := mark z (headTerms n r) x

def Patch (i : M.Ix) (x : M.Tuple R) : Prop := x i = 1 ∧ M.Lies x

def OnPatch (i : M.Ix) (h : Script) (x : Vec (M.n+1) R) : Prop :=
  M.Patch i (rowTail x) ∧ mark z h (rowTail x) * x 0 = 1

def OnSurface (s : Surface) (x : Vec (n+1) R) : Prop :=
  root z s.1 (rowTail x) = 0 ∧ mark z s.2 (rowTail x) * x 0 = 1

def send (p : Page) (x : Vec (M.n+1) R) : Vec (M.g+1) R := marks z p.2.2.1 x
def recv (p : Page) (y : Vec (M.g+1) R) : Vec (M.n+1) R := marks z p.2.2.2 y

def Travel (i : M.Ix) (p : Page) (x : Vec (M.n+1) R) (y : Vec (M.g+1) R) : Prop :=
  (M.OnPatch z i p.1 x →
    OnSurface z (pageSurface p) (M.send z p x) ∧ M.recv z p (M.send z p x) = x) ∧
  (OnSurface z (pageSurface p) y →
    M.OnPatch z i p.1 (M.recv z p y) ∧ M.send z p (M.recv z p y) = y)

/-- Simple roots on the open (with a square-zero perturbation). -/
def Simple (s : Surface) (x : Vec (n+1) R) (y : Vec n R) : Prop :=
  OnSurface z s x → root z s.1 y = 0 →
  (∀ j : Fin n, y j.succ = rowTail x j.succ) →
  (y 0 - rowTail x 0)^2 = 0 → y 0 = rowTail x 0

end

def SoundPage (N : ℕ) (i : M.Ix) (p : Page) : Prop :=
  ∀ (R : Type) [CommRing R] (z : R), z*N=1 →
  (∀ x y, M.Travel z i p x y) ∧ ∀ x y, Simple z (n := M.g) (pageSurface p) x y

def Atlas (N : ℕ) (i : M.Ix) (ps : List Page) : Prop :=
  (∀ p ∈ ps, M.SoundPage N i p) ∧
  ∀ (F : Type) [Field F] (z : F), z*N=1 →
    ∀ x, M.Patch i x → ∃ p ∈ ps, mark z p.1 x ≠ 0

/-! ## Generic fiber test -/

def words (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => [] :: (List.range q).flatMap (fun j => (words q d).map (j :: ·))

def reach (n : ℕ) (s : Surface) : ℕ :=
  ((headTerms n s.1).map (fun t => t.2.length)).sum

def support (n : ℕ) (s : Surface) : List (List ℕ) :=
  words (n+1) (reach n s)

def grid (n : ℕ) (s : Surface) : List (List ℕ) :=
  words (2 * reach n s + 1) (n+1)

section

variable {R : Type} [CommRing R] {n : ℕ}

def node (xs : List ℕ) : Vec n R := fun j => xs.getD j.val 0

/-- All possible factors of the monic polynomial fit in
this bounded-degree template. -/
def factorTerms (n : ℕ) (s : Surface) (a : ℕ → R) : Terms R ℕ :=
  (List.range (support n s).length).map
    (fun j => (a j, (support n s).getD j []))

def factor (s : Surface) (a : ℕ → R) (x : Vec n R) : R :=
  evalTerms id (x ∘ var n) (factorTerms n s a)

/-- Rule out a splitting into surviving components after localization.
Use with characteristic-zero fields. -/
def Together (z : R) (s : Surface) (a b : ℕ → R) (x y : Vec (n+1) R) : Prop :=
  OnSurface z s x → OnSurface z s y →
  (∀ l ∈ grid n s, factor (n := n) s a (node l) * factor (n := n) s b (node l) =
    root (n := n) z s.1 (node l)) →
  factor s a (rowTail x) * factor s b (rowTail y) = 0

end

def Primary (N n : ℕ) (s : Surface) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z : F), z*N=1 →
    ∀ a b x y, Together (n := n) z s a b x y

/-- Pages over each coordinate. -/
abbrev Album := List (List Page)

def leaf (A : Album) (i : M.Ix) := A.getD i.val []

/-- Test a tuple is simultaneously in all pages.
The scalar w handles arbitrary normalizations. -/
def Crosses {R : Type} [CommRing R] (z : R) (A : Album) (v : M.Tuple R) (w : R) : Prop :=
  M.OK v ∧ ∀ i, ∀ p ∈ M.leaf A i,
    v i ≠ 0 ∧ (w * v i = 1 → mark z p.1 (w • v) ≠ 0)

/-- Common point witness: choose a root of a monic polynomial
in one variable; give its tuple as additional polynomials. The
coefficients in these polynomials can have another denominator. -/
abbrev Ribbon := ℕ × Root × List Script

def Meeting (N : ℕ) (A : Album) (r : Ribbon) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z z' : F), z*N=1 → z'*((r.1: F)+1)=1 →
    ∀ t : Vec 0 F, root z' r.2.1 t = 0 →
      ∀ w, M.Crosses z A (marks z' r.2.2 t) w

abbrev Cert := Table × Album × Ribbon

def Valid (N : ℕ) (c : Cert) : Prop :=
  0 < N ∧ 2 ∣ N ∧
  M.GroupTest N c.1 ∧
  (∀ i, M.Atlas N i (M.leaf c.2.1 i)) ∧
  (∀ i, ∀ p ∈ M.leaf c.2.1 i, Primary N M.g (pageSurface p)) ∧
  M.Meeting N c.2.1 c.2.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
