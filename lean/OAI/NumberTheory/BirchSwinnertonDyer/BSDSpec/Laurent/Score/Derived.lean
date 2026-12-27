module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Model

/-!
# Derived recovery — statement

* Finite: realization and reconstruction by mirroring.
* Lattice: reconstruction by mirroring and unfencing.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

variable {L : Lobby} {w : Winds L} {R : Type} [CommRing R]
  {J : Type 1} [LargeCategory J] {z : J ⥤ Form L}

/-! ## Integral operations -/

abbrev fenced (z : J ⥤ Form L) : J × Fence ⥤ Form L :=
  CategoryTheory.Prod.fst _ _ ⋙ z

/-- A module is the reduction of another to precision n. -/
def Reduces {p : Nat.Primes} (n : ℕ) {M N : ModCat ℤ_[p]} (f : M ⟶ N) : Prop :=
  Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, (p : ℤ_[p])^n • y = x

/-- The system of all reductions of a voice, naturally on the fence. -/
structure Muted {p : Nat.Primes} (u : Voice w z ℤ_[p]) where
  v : Voice w (fenced z) ℤ_[p]
  red (i) (a : J × Fence) : (u.x.X i).obj a.1 ⟶ (v.x.X i).obj a
  reduces (i a) : Reduces a.2.n (red i a)
  equivariant (i a g x) :
    red i a ((u.tone i a.1).ρ g x) = (v.tone i a).ρ g (red i a x)
  natural (i) {a b} (f : a ⟶ b) :
    red i a ≫ (v.x.X i).map f = (u.x.X i).map f.1 ≫ red i b
  diff (i i' a) : red i a ≫ (v.x.d i i').app a = (u.x.d i i').app a.1 ≫ red i' a
  small : v.Small

/-- To unfence take the fiber of the difference map from product
of vertices to product of edges. -/
structure Roll (X : Fence ⥤ Ch (ModCat R)) (Y : Ch (ModCat R)) where
  v (n) : Y ⟶ X.obj (.V n)
  e (n i j) (h : j + 1 = i) : Y.X i ⟶ (X.obj (.E n)).X j
  diff (n i j h) :
    Y.d i (i+1) ≫ e n (i+1) i rfl =
      (v n ≫ X.map (.left n)).f i -
      (v (n+1) ≫ X.map (.right n)).f i -
      e n i j h ≫ (X.obj (.E n)).d j i
  split (i j h) {T : ModCat R}
      (x : ∀ n, T ⟶ (X.obj (.V n)).X i)
      (y : ∀ n, T ⟶ (X.obj (.E n)).X j) :
    ∃! a : T ⟶ Y.X i, ∀ n, a ≫ (v n).f i = x n ∧ a ≫ e n i j h = y n

def Roll.Natural {X X' : Fence ⥤ Ch (ModCat R)} {Y Y' : Ch (ModCat R)}
    (r : Roll X Y) (r' : Roll X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  (∀ n, g ≫ r'.v n = r.v n ≫ f.app _) ∧
    (∀ n i j h, g.f i ≫ r'.e n i j h = r.e n i j h ≫ (f.app _).f j)

/-- Unfencing columnwise. -/
structure Unfence (X : Bi (J × Fence) (ModCat R)) (Y : Bi J (ModCat R)) where
  roll (i j) : Roll ((Functor.curry.obj (column X i)).obj j) ((column Y i).obj j)
  step (i) {j k} (f : j ⟶ k) :
    (roll i j).Natural (roll i k)
      ((Functor.curry.obj (column X i)).map f) ((column Y i).map f)
  diff (i i' j) :
    (roll i j).Natural (roll i' j)
      ((Functor.curry.map (across X i i')).app j) ((across Y i i').app j)

/-! ## Claim -/

variable {P : Plaza} {B : Wire P} {A : Source L} (X : Expansion B A)
variable (χ : L.Q →ₜ* Duplex)

/-- Realize and reconstruct. -/
def FiniteRecovery (u : Voice w z R) (a : J → ℤ) : Prop :=
  ∃ Y, Nonempty (Sound u Y) ∧
    Deep fun s => Deep fun t => ∃ d : Play X χ s t u,
      InTune a (record B Y) d.model ∧
      (∃ Z : Bi J (ModCat R), Mirrors B d.model Z) ∧
      ∀ Z, Mirrors B d.model Z → InTune a Y Z

/-- Reconstruct the lattice diagram. -/
def LatticeRecovery {p : Nat.Primes} (u : Voice w z ℤ_[p]) (a : J → ℤ) : Prop :=
  ∃ Y, Nonempty (Sound u Y) ∧
    ∃ m : Muted u, Deep fun s => Deep fun t => ∃ d : Play X χ s t m.v,
      (∃ Z : Bi _ (ModCat ℤ_[p]), Mirrors B d.model Z) ∧
      ∀ Z, Mirrors B d.model Z → ∃ Z', Nonempty (Unfence Z Z') ∧ InTune a Y Z'

/-- Every scalar is an integer mod n, for each n; e.g.,
R consists of integers, integers mod d or p-adic integers. -/
def CloseToInt (R : Type) [CommRing R] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : R, ∃ z : ℤ, (n : R) ∣ (r - z)

/-- Derived recovery property. -/
structure Derived (w : Winds L) : Prop where
  finite {R : Type} [CommRing R]
      {J : Type 1} [LargeCategory J] {z : J ⥤ Form L}
      (u : Voice w z R) (a b : J → ℤ) :
    CloseToInt R → HasFinitePast J → u.Small → u.Bounded a b →
    FiniteRecovery X χ u a
  lattice {p : Nat.Primes}
      {J : Type 1} [LargeCategory J] {z : J ⥤ Form L}
      (u : Voice w z ℤ_[p]) (a b : J → ℤ) :
    p ∈ L.S → HasFinitePast J → u.Lattice → u.Bounded a b →
    LatticeRecovery X χ u a

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
