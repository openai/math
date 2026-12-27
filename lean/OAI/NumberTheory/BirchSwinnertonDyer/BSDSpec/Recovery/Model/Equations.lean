module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP


@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open FP Abelian

/-- Terms: coefficient, list of variable indices (repetitions allowed). -/
abbrev Terms (R I : Type) := List (R × List I)

def evalTerms {R I S : Type} [CommRing S]
    (cast : R → S) (x : I → S) (f : Terms R I) : S :=
  (f.map fun (a, l) => cast a * (l.map x).prod).sum

def ofDegree {R I : Type} (d : ℕ) (f : Terms R I) : Terms R I :=
  f.filter fun t => t.2.length = d

/-- Degree, terms (only terms of that degree are used). -/
abbrev Equation := ℕ × Terms ℤ ℕ

/-- Subtraction formula, terms per coordinate, in Segre variables. -/
abbrev Chart := List (Terms ℚ (ℕ × ℕ))

/-- Equations of a group in projective n-space.
Claimed dimension g. Identity point. Subtraction formulas,
bihomogeneous degree (d,d). -/
structure Data where
  n : ℕ
  g : ℕ
  eqns : List Equation
  origin : List ℚ
  d : ℕ
  charts : List Chart

namespace Data

def unpack : Data ≃ (ℕ × ℕ × List Equation × List ℚ × ℕ × List Chart) where
  toFun m := ⟨m.n,m.g,m.eqns,m.origin,m.d,m.charts⟩
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,
    p.2.2.2.2.1,p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Code Data := .copy unpack

variable (M : Data)

abbrev Ix := Fin (M.n+1)
abbrev Tuple (R : Type) := M.Ix → R

/-- Indices 0 to n. Higher indices alias n. -/
def idx (i : ℕ) : M.Ix := ⟨min i M.n, Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {R : Type} [CommRing R]

def eval (e : Equation) (x : M.Tuple R) : R :=
  evalTerms (fun a : ℤ => (a : R)) (fun i => x (M.idx i)) (ofDegree e.1 e.2)

def Lies (x : M.Tuple R) : Prop :=
  ∀ e ∈ M.eqns, M.eval e x = 0

variable [Algebra ℚ R]

def base : M.Tuple R :=
  fun i => algebraMap ℚ R (M.origin[i.val]?.getD 0)

def run (c : Chart) (x y : M.Tuple R) : M.Tuple R :=
  fun k => evalTerms (algebraMap ℚ R)
    (fun t => x (M.idx t.1) * y (M.idx t.2)) (ofDegree M.d (c[k.val]?.getD []))

/-- Projective presentation. `coords t x`: x is a tuple of homogeneous
coordinates for t. Compatibility on all test rings; every spanning
solution tuple occurs, the point is uniquely determined by the tuple
(up to unit); every point has such coordinates over local rings.
Also identifies origin and validates subtraction charts on geometric points. -/
structure Display (A : Points ℚ) where
  coords {S : Type} [CommRing S] [Algebra ℚ S] :
    A.pts S → M.Tuple S → Prop
  image {S : Type} [CommRing S] [Algebra ℚ S] (x : M.Tuple S) :
    (∃ t, coords t x) ↔ Ideal.span (Set.range x) = ⊤ ∧ M.Lies x
  exists_local {S : Type} [CommRing S] [Algebra ℚ S] [IsLocalRing S] (t : A.pts S) :
    ∃ x, coords t x
  separates {S : Type} [CommRing S] [Algebra ℚ S] {t t' : A.pts S} {x y} :
    coords t x → coords t' y → (t = t' ↔ ∃ u : Sˣ, x = (u:S) • y)
  natural {S R : Type} [CommRing S] [CommRing R] [Algebra ℚ S] [Algebra ℚ R]
      (f : S →+* R) (h : f.comp (algebraMap ℚ S) = algebraMap ℚ R)
      {t : A.pts S} {x} :
    coords t x → coords (A.map f h t) (fun i => f (x i))
  zero : coords (0 : A.pts (AlgebraicClosure ℚ)) M.base
  subtract {t t' : A.pts (AlgebraicClosure ℚ)} {x y} :
    coords t x → coords t' y →
    (∃ c ∈ M.charts, M.run c x y ≠ 0) ∧
    ∀ c ∈ M.charts, M.run c x y ≠ 0 → coords (t - t') (M.run c x y)

/-- Equations of the given group over ℚ.
Doesn't check dimension; used with a separate assertion of `M.g`. -/
def Displays (A : Points ℚ) : Prop := Nonempty (M.Display A)

end Data
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
