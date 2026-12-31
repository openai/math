module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HR
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs

/-!
# Integration on projective varieties

Normalization by projection to projective space, with transverse fibre.
On top powers of the projected hyperplane class we count fibre points;
more generally we also weight by H⁰. This handles disconnected
varieties directly.

`Numerical`: API of properties of the cohomology and its integral.
`HasFronts`: geometric input on projections only.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]

/-- Smooth projective of pure dimension d. -/
structure SPD (X : Over (spec K)) (d : ℕ) : Prop extends SP X where
  projective : ProjMap X.hom
  pure : FibersPureDim X.hom d

/-- Normalizing projection to projective space with a transverse fibre. -/
structure Front (X : Over (spec K)) (d : ℕ) where
  f : X ⟶ proj K (d+1)
  finite : FiniteMap f.left
  v : basePt K ⟶ proj K (d+1)
  etale : Etale (pb.snd f.left v.left)

variable {X : Over (spec K)} {d : ℕ}

def Front.Dots (p : Front X d) : Type _ :=
  {x : basePt K ⟶ X // x ≫ p.f = p.v}

def Front.line (p : Front X d) : Pic X.left :=
  Pic.pull p.f.left (projO K (d+1))

def HasFronts (K : Type) [Field K] : Prop :=
  ∀ (X : Over (spec K)) d, SPD X d → Nonempty (Front X d)


variable (T : HTheory K R)

/-- Multiply by d-th power of first Chern class. -/
def Front.lift (p : Front X d) : T.H X 0 →ₗ[R] T.H X (2*d) :=
  (T.H X).cup rfl ((T.H X).pow (T.c X p.line) d)

def Integrates (tr : T.H X (2*d) →ₗ[R] R) : Prop :=
  ∀ (p : Front X d) (a : T.H X 0),
    tr (p.lift T a) • (T.H (basePt K)).one =
      ∑ᶠ x : p.Dots, T.pull x.1 0 a

/-- Integral on smooth projective of pure dimension d. -/
def integral (X : Over (spec K)) (d : ℕ) :
    T.H X (2*d) →ₗ[R] R :=
  Classical.epsilon (T.Integrates (X := X) (d := d))

structure BettiBounds : Prop where
  finite {X : _} {d : _} : SPD X d → ∀ i, Module.Finite R (T.H X i)
  zero {X : _} {d : _} : SPD X d → ∀ i, 2*d < i → Subsingleton (T.H X i)
  mirrors {X : _} {d i j : ℕ} : SPD X d → i+j=2*d →
    Module.finrank R (T.H X i) = Module.finrank R (T.H X j)

structure Numerical : Prop extends T.Basic, T.BettiBounds where
  bundles : T.Bundles
  integrates {X : _} {d : _} : SPD X d → T.Integrates (T.integral X d)
  surj {X : _} {d : _} : SPD X d → ∀ p : Front X d, Function.Surjective (p.lift T)
  positive {X : _} {d : _} : SPD X d → ConnectedSpace X.left.Pt →
    ∀ l, IsHyperplane X l →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m * T.integral X d ((T.H X).pow (T.c X l) d) = n
  pieces {ι : Type} [Fintype ι] {X : _} {Y : ι → _} {d : _}
    (hX : SPD X d) (hY : ∀ i, SPD (Y i) d)
    {f : ∀ i, Y i ⟶ X} (hf : Pieces f) (x : T.H X (2*d)) :
    T.integral X d x = ∑ i, T.integral (Y i) d (T.pull (f i) _ x)

variable {T}

lemma Integrates.unique (ht : (T.H (basePt K)).Connected)
    {a b : T.H X (2*d) →ₗ[R] R} (ha : T.Integrates a) (hb : T.Integrates b)
    (p : Front X d) (hp : Function.Surjective (p.lift T)) :
    a = b := by
  ext x
  obtain ⟨y,rfl⟩ := hp x
  exact ht.injective ((ha p y).trans (hb p y).symm)

lemma Integrates.eq_integral (ht : (T.H (basePt K)).Connected)
    {a} (ha : T.Integrates a) (p : Front X d) (hp : Function.Surjective (p.lift T)) :
    a = T.integral X d :=
  ha.unique ht (Classical.epsilon_spec ⟨_,ha⟩) p hp

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
