module

public import OAI.NumberTheory.Langlands.FiniteProjective
public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Bounded complexes

Conventions for our elementary K-theory: bounded *cochain* complexes of modules. We keep
all the terms in a single module via mutually orthogonal idempotents, to minimize
dependent types (e.g. for convolution tensor). The only categorical level we need
is the homotopy category; morphisms are actual chain maps, with diagrams commuting
up to homotopy. We also use semilinear maps to keep changes of rings simple.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable (R) in
/-- Bounded cochain complex. -/
structure BComplex where
  /-- Total module -/
  M : ModuleCat.{0} R
  /-- Degree projections -/
  p : ℤ → (M →ₗ[R] M)
  /-- Differential -/
  d : M →ₗ[R] M
  p_p (i j : ℤ) (x : M) : p i (p j x) = if i = j then p j x else 0
  bound : ∃ l u : ℤ, ∀ i, i < l ∨ u < i → ∀ x, p i x = 0
  sep (x y : M) : (∀ i, p i x = p i y) → x = y
  p_d (i : ℤ) (x : M) : p i (d x) = d (p (i - 1) x)
  d_d (x : M) : d (d x) = 0

namespace BComplex

attribute [simp] p_p p_d d_d

variable {P : BComplex R} {Q : BComplex S} {Z : BComplex T}

/-- Strictly perfect -/
abbrev IsPerf (P : BComplex R) := FiniteProjective R P.M

/-- Semilinear chain map. -/
@[ext]
structure Map (σ : R →+* S) (P : BComplex R) (Q : BComplex S) where
  m : P.M →ₛₗ[σ] Q.M
  p_m (i : ℤ) (x : P.M) : Q.p i (m x) = m (P.p i x)
  d_m (x : P.M) : Q.d (m x) = m (P.d x)

attribute [simp] Map.p_m Map.d_m

/-- Linear chain map -/
abbrev Hom (P Q : BComplex R) := Map (RingHom.id _) P Q

variable {σ : R →+* S} {τ : S →+* T}

instance : Zero (Map σ P Q) := ⟨⟨0, by simp, by simp⟩⟩
@[simp] lemma zero_m : (0 : Map σ P Q).m = 0 := rfl

/-- Identity map -/
def id (P : BComplex R) : Hom P P := ⟨LinearMap.id, fun _ _ => rfl, fun _ => rfl⟩
@[simp] lemma id_m : P.id.m = LinearMap.id := rfl

/-- Compose chain maps -/
def Map.comp (g : Map τ Q Z) (f : Map σ P Q) : Map (τ.comp σ) P Z :=
  haveI : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  ⟨g.m.comp f.m, by simp, by simp⟩

@[simp] lemma comp_m (g : Map τ Q Z) (f : Map σ P Q) (x) :
    (g.comp f).m x = g.m (f.m x) := rfl

/-- Equality in homotopy category. -/
def Rel (f g : Map σ P Q) : Prop :=
  ∃ h : P.M →ₛₗ[σ] Q.M,
    (∀ i x, Q.p i (h x) = h (P.p (i + 1) x)) ∧
    ∀ x, f.m x - g.m x = Q.d (h x) + h (P.d x)

scoped infix:50 " ≈ₕ " => Rel

@[refl] lemma Rel.refl (f : Map σ P Q) : f ≈ₕ f :=
  ⟨0, by simp, by simp⟩

/-- Homotopy equivalence -/
def Map.IsEqv {N : BComplex R} (f : Hom P N) : Prop :=
  ∃ g : Hom N P, g.comp f ≈ₕ P.id ∧ f.comp g ≈ₕ N.id

/-- Contractible -/
def IsZero (P : BComplex R) : Prop := P.id ≈ₕ 0

/-- Cartesian in homotopy category -/
def Map.IsCart (f : Map σ P Q) : Prop :=
  ∃ (Z : BComplex S) (i : Map σ P Z) (g : Hom Z Q),
    IsBC i.m ∧ g.IsEqv ∧ g.comp i ≈ₕ f

/-- Shift left, i.e., `P[1]` -/
abbrev shift (P : BComplex R) : BComplex R where
  M := P.M
  p i := P.p (i + 1)
  d := -P.d
  p_p := by simp
  bound := by
    obtain ⟨l,u,h⟩ := P.bound
    exact ⟨l-1,u-1,fun i hi => h _ (by omega)⟩
  sep x y h := P.sep x y fun i => by simpa using h (i-1)
  p_d := by simp
  d_d := by simp

/-- Shift a map -/
def Map.shift (f : Map σ P Q) : Map σ P.shift Q.shift where
  m := f.m
  p_m i x := f.p_m _ x
  d_m x := by change -Q.d (f.m x) = f.m (-P.d x); simp

section

variable {A B C : BComplex R}

/-- Mapping cone `B ⊕ A[1]`. -/
abbrev cone (f : Hom A B) : BComplex R where
  M := ModuleCat.of R (B.M × A.M)
  p i := (B.p i).prodMap (A.p (i + 1))
  d := LinearMap.prod (LinearMap.coprod B.d f.m) ((-A.d).comp (LinearMap.snd _ _ _))
  p_p := by
    intro i j ⟨b,a⟩
    split <;> simp_all
  bound := by
    obtain ⟨l,u,ha⟩ := A.bound
    obtain ⟨s,t,hb⟩ := B.bound
    refine ⟨min (l - 1) s, max u t, ?_⟩
    intro i hi ⟨b,a⟩
    exact Prod.ext (hb i (by omega) b) (ha (i+1) (by omega) a)
  sep x y h := Prod.ext
    (B.sep _ _ fun i => congrArg Prod.fst (h i))
    (A.shift.sep _ _ fun i => congrArg Prod.snd (h i))
  p_d := by simp
  d_d := by simp

/-- Map into cone -/
def inCone (f : Hom A B) : Hom B (cone f) where
  m := LinearMap.inl R B.M A.M
  p_m := by simp [cone]
  d_m := by simp [cone]

/-- Boundary from cone -/
def outCone (f : Hom A B) : Hom (cone f) A.shift where
  m := LinearMap.snd R B.M A.M
  p_m _ _ := rfl
  d_m _ := rfl

/-- Cone triangle up to homotopy -/
def Triangle (f : Hom A B) (g : Hom B C) (h : Hom C A.shift) : Prop :=
  ∃ e : Hom (cone f) C, e.IsEqv ∧ e.comp (inCone f) ≈ₕ g ∧ h.comp e ≈ₕ outCone f

end

/-- Single-term complex -/
abbrev single (M : ModuleCat.{0} R) (n : ℤ) : BComplex R where
  M := M
  p i := if i = n then LinearMap.id else 0
  d := 0
  p_p := by intros; split_ifs <;> simp_all
  bound := ⟨n,n,fun i hi => by simp [show i ≠ n by omega]⟩
  sep _ _ h := by simpa using h n
  p_d := by simp
  d_d := by simp

/-- Map of single-term complexes -/
def singleMap {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}
    (f : M →ₛₗ[σ] N) (n : ℤ) : Map σ (single M n) (single N n) where
  m := f
  p_m := by simp [single]; intros; split <;> simp
  d_m := by simp [single]

end BComplex
end OAI.NumberTheory.Langlands.AG
