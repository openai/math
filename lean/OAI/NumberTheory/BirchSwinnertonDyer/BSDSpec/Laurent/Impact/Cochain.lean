module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Fiber
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuous group cochains on finite modules

We specify them by their evaluation, on homogeneous tuples with right
equivariance. Also allowing the standard classifying-space model:
tuples in a larger group (ambient cochains).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact

/-- Finite continuous G-module. -/
structure Coeff (G : Type) [Group G] [TopologicalSpace G] where
  B : Ab
  [finite : Finite B]
  act : G → (B ⟶ B)
  one : act 1 = 𝟙 _
  mul (g h : G) : act (g * h) = act h ≫ act g
  lc : IsLocallyConstant act
  /-- Irrelevant data for definitional flexibility. -/
  discrete : {t : TopologicalSpace B // t = ⊥}

attribute [instance] Coeff.finite

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

abbrev Coeff.ab (M : Coeff G) : FiniteAb := ⟨M.B, inferInstance⟩

structure Coeff.Map (M N : Coeff G) where
  f : M.B ⟶ N.B
  intertwine (g : G) : M.act g ≫ f = f ≫ N.act g

def Coeff.res (M : Coeff G) (q : H →ₜ* G) : Coeff H where
  B := M.B
  act h := M.act (q h)
  one := by rw [map_one, M.one]
  mul h k := by rw [map_mul, M.mul]
  lc := M.lc.comp_continuous q.continuous
  discrete := M.discrete

def Coeff.Map.res {M N : Coeff G} (a : M.Map N) (q : H →ₜ* G) :
    (M.res q).Map (N.res q) :=
  ⟨a.f, fun _ => a.intertwine _⟩

def Coeff.ident (M : Coeff G) : M.Map M :=
  ⟨𝟙 M.B, by simp⟩

def Coeff.Map.comp {L M N : Coeff G} (a : L.Map M) (b : M.Map N) : L.Map N where
  f := a.f ≫ b.f
  intertwine g := by rw [← Category.assoc, a.intertwine, Category.assoc,
    b.intertwine, Category.assoc]

def Ses {C : Type 1} [LargeCategory C] [HasZeroMorphisms C] {X Y Z : C}
    (u : X ⟶ Y) (v : Y ⟶ Z) : Prop :=
  ∃ h, (ShortComplex.mk u v h).ShortExact

/-- Family of complexes, functorial and exact for change of coefficients. -/
structure System (G : Type) [Group G] [TopologicalSpace G]
    (C : Type 1) [LargeCategory C] [Abelian C] where
  obj : Coeff G → Cpx C
  map {M N : Coeff G} : M.Map N → (obj M ⟶ obj N)
  ident (M : Coeff G) : map M.ident = 𝟙 _
  comp {L M N : Coeff G} (a : L.Map M) (b : M.Map N) :
    map (a.comp b) = map a ≫ map b
  ses {L M N : Coeff G} (a : L.Map M) (b : M.Map N) :
    Ses a.f b.f → Ses (map a) (map b)

/-- A function on tuples representing a homogeneous cochain. -/
def Homogeneous (i : G →ₜ* H) (M : Coeff G) {n : ℕ} (f : (Fin n → H) → M.B) : Prop :=
  IsLocallyConstant f ∧
  ∀ (x : Fin n → H) (g : G),
    f (fun j => x j * i g) = M.act g⁻¹ (f x)

structure Cochains (i : G →ₜ* H) extends System G Ab where
  neg (M) (k : ℤ) : k < 0 → IsZero ((obj M).X k)
  read (M) (n : ℕ) : (obj M).X (n : ℤ) →+ ((Fin (n+1) → H) → M.B)
  inj (M) (n : ℕ) : Function.Injective (read M n)
  ran (M) (n : ℕ) (f) : (∃ c, read M n c = f) ↔ Homogeneous i M f
  differential (M) (n : ℕ) (c) (x) :
    read M (n+1) ((obj M).d (n : ℤ) _ c) x =
      ∑ j : Fin (n+2), ((-1)^j.val : ℤ) • read M n c (x ∘ j.succAbove)
  natural {M N : Coeff G} (a : M.Map N) (n : ℕ) (c) (x) :
    read N n ((map a).f (n : ℤ) c) x = a.f (read M n c x)

open HomologicalComplex

/-- The restriction from ambient cochains to ordinary cochains
is a quasi-isomorphism. -/
def Cochains.Computes {i : G →ₜ* H} (A : Cochains i) : Prop :=
  ∃ c : Cochains (ContinuousMonoidHom.id G),
    ∀ M, ∃ e : A.obj M ⟶ c.obj M,
      (∀ k, IsIso (homologyMap e k)) ∧
      ∀ (n : ℕ) a x, c.read M n (e.f (n : ℤ) a) x = A.read M n a (i ∘ x)

end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
