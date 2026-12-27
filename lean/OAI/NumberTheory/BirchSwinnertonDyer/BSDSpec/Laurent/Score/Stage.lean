module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Comparison
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Derived recovery — the arithmetic side

Ordinary localization of coefficients, including diagrams
of complexes. Keep horizontal and vertical gradings separate.
A comparison by vertical quasi-isomorphisms (all diagrams strict
throughout) thus captures localization also after totalization.

Input flexibility: each vertex of the diagram is either global
or local; localization arrows may be combined with further
coefficient change.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

scoped instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

abbrev ModCat (R : Type) [CommRing R] := ModuleCat.{0} R

def underlying (R : Type) [CommRing R] : ModCat R ⥤ Ab where
  obj M := ModuleCat.of _ M
  map f := ModuleCat.ofHom (f.hom.restrictScalars ℤ)

instance (R : Type) [CommRing R] : (underlying R).Additive := ⟨by intros; rfl⟩

abbrev Ch (D : Type*) [Category* D] [Preadditive D] := CochainComplex D ℤ

variable {R : Type} [CommRing R] {p : Nat.Primes}
  {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- A topological module with continuous action of G. -/
structure Tone (G : Type) [Group G] [TopologicalSpace G] (M : ModCat R) where
  [top : TopologicalSpace M]
  add : IsTopologicalAddGroup M
  scales : ContinuousConstSMul R M
  ρ : Representation R G M
  cont : Continuous (fun x : G × M => ρ x.1 x.2)

namespace Tone
variable {M M' : ModCat R} (a : Tone G M)

structure Carries (b : Tone G' M') (q : G' →ₜ* G) (f : M ⟶ M') : Prop where
  equivariant (g x) : f (a.ρ (q g) x) = b.ρ g (f x)
  continuous : @Continuous M M' a.top b.top f

def Small (S : Finset Nat.Primes) : Prop :=
  @DiscreteTopology M a.top ∧ Finite M ∧
    ∀ p : Nat.Primes, p.val ∣ Nat.card M → p ∈ S

def Lattice {T : ModCat ℤ_[p]} (b : Tone G T) : Prop :=
  letI := b.top
  IsModuleTopology ℤ_[p] T ∧ Module.Finite ℤ_[p] T ∧ Module.Free ℤ_[p] T

def Uniform {n : ℕ} (f : (Fin n → G) → M) : Prop :=
  @Continuous _ _ _ a.top f ∧
    ∀ x g, f (fun i => x i * g) = a.ρ (g⁻¹) (f x)

/-- Continuous cochain complex by reading on homogeneous tuples. -/
structure Notation (X : Ch (ModCat R)) where
  negative (i) : i < 0 → IsZero (X.X i)
  read (n : ℕ) : X.X (n : ℤ) →ₗ[R] ((Fin (n+1) → G) → M)
  injective (n) : Function.Injective (read n)
  ran (n f) : (∃ c, read n c = f) ↔ a.Uniform f
  diff (n : ℕ) (c) (x) :
    read (n+1) (X.d n _ c) x =
      ∑ j : Fin (n+2), ((-1)^j.val : ℤ) • read n c (x ∘ j.succAbove)

variable {a}
def Notation.Writes {X X' : Ch (ModCat R)} {b : Tone G' M'}
    (r : a.Notation X) (r' : b.Notation X') (q : G' →ₜ* G)
    (f : M ⟶ M') (ψ : X ⟶ X') : Prop :=
  ∀ (n : ℕ) c x, r'.read n (ψ.f n c) x = f (r.read n c (q ∘ x))

end Tone

/-- For handling profinite group data. -/
structure Winds (L : Lobby) : Prop where
  gl : IsTopologicalGroup L.Q ∧ CompactSpace L.Q ∧ TotallyDisconnectedSpace L.Q
  pl (v) : IsTopologicalGroup (L.D v) ∧ CompactSpace (L.D v) ∧
    TotallyDisconnectedSpace (L.D v)

abbrev Form (L : Lobby) := Leg L.V

variable {L : Lobby} (w : Winds L)

abbrev Winds.tree (w : Winds L) : PG := @PG.mk _ _ _ w.gl.1 w.gl.2.1 w.gl.2.2

abbrev Winds.branch (w : Winds L) (v : L.V) : PG :=
  @PG.mk _ _ _ (w.pl v).1 (w.pl v).2.1 (w.pl v).2.2

def Winds.atLeg : Form L → PG := Leg.groups w.tree w.branch

def Winds.into : (a : Form L) → w.atLeg a →ₜ* L.Q :=
  Leg.root w.tree w.branch L.loc

def Winds.transfer : {a b : Form L} → (a ⟶ b) → w.atLeg b →ₜ* w.atLeg a :=
  Leg.along w.tree w.branch L.loc

variable {J : Type 1} [LargeCategory J] (poles : J ⥤ Form L)

/-- Coefficient input: a complex of diagrams, each vertex with
global or local action. -/
structure Voice (R : Type) [CommRing R] where
  x : Ch (J ⥤ ModCat R)
  tone (i j) : Tone (w.atLeg (poles.obj j)) ((x.X i).obj j)
  map (i) {j k} (f : j ⟶ k) :
    (tone i j).Carries (tone i k) (w.transfer (poles.map f)) ((x.X i).map f)
  diff (i i' j) : (tone i j).Carries (tone i' j) (.id _) ((x.d i i').app j)

variable {w poles}

def Voice.Bounded (u : Voice w poles R) (a b : J → ℤ) : Prop :=
  ∀ j i, i < a j ∨ b j < i → Subsingleton ((u.x.X i).obj j)

def Voice.Small (u : Voice w poles R) : Prop :=
  ∀ i j, (u.tone i j).Small L.S

def Voice.Lattice (u : Voice w poles ℤ_[p]) : Prop :=
  ∀ i j, (u.tone i j).Lattice

def HasFinitePast (J : Type 1) [LargeCategory J] : Prop :=
  ∀ j : J, Finite {k : J // Nonempty (k ⟶ j)}

/-- Bicomplex of diagrams. -/
abbrev Bi (J D : Type 1) [LargeCategory J] [LargeCategory D] [Abelian D] :=
  Ch (Ch (J ⥤ D))

variable {D : Type 1} [LargeCategory D] [Abelian D]

abbrev column (Y : Bi J D) (i : ℤ) : J ⥤ Ch D :=
  (Y.X i).asFunctor

abbrev across (Y : Bi J D) (i i' : ℤ) : column Y i ⟶ column Y i' :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (Y.d i i')

/-- The arithmetic complex we want to recover. -/
structure Sound (u : Voice w poles R) (Y : Bi J (ModCat R)) where
  cell (i j) : (u.tone i j).Notation ((column Y i).obj j)
  map (i) {j k} (f : j ⟶ k) :
    (cell i j).Writes (cell i k) (w.transfer (poles.map f)) ((u.x.X i).map f)
      ((column Y i).map f)
  diff (i i' j) :
    (cell i j).Writes (cell i' j) (.id _) ((u.x.d i i').app j) ((across Y i i').app j)

def Bounds (a : J → ℤ) (Y : Bi J D) : Prop :=
  ∀ (j : J) (i k : ℤ), i < a j ∨ k < 0 → IsZero (((Y.X i).X k).obj j)

/-- Vertical quasi-isomorphisms to a common target.
Thus also a zigzag of quasi-isomorphisms on totals. -/
def InTune (a : J → ℤ) (X Y : Bi J D) : Prop :=
  Bounds a X ∧ Bounds a Y ∧
    ∃ (Z : Bi J D) (f : X ⟶ Z) (g : Y ⟶ Z),
      Bounds a Z ∧ (∀ i, QuasiIso (f.f i)) ∧ (∀ i, QuasiIso (g.f i))

abbrev liftCh {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] : Ch C ⥤ Ch D :=
  F.mapHomologicalComplex _

variable {P : Plaza}

/-- Wire the bicomplex. -/
def record (B : Wire P) (Y : Bi J (ModCat R)) : Bi J P.PIP :=
  (liftCh (liftCh ((Functor.whiskeringRight J _ _).obj (underlying R ⋙ B.W)))).obj Y

/-- To reconstruct ordinary localization: look for a termwise-finite
bicomplex matching the wired model. -/
def Mirrors (B : Wire P) (model : Bi J P.PIP) (Y : Bi J (ModCat R)) : Prop :=
  (∀ i k j, Finite (((Y.X i).X k).obj j)) ∧ Nonempty (record B Y ≅ model)

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
