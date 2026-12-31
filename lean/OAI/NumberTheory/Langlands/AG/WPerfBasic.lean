module

public import OAI.NumberTheory.Langlands.AG.BComplex.Defs
public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import OAI.NumberTheory.Langlands.AG.Arrows

/-!
# Weak-perfect K-theory

Auxiliary group for intersection calculations and charges. Our perfect complexes
are *weak*: we only ask for gluing in the homotopy category. Our K group uses
relations from triples gluing in that sense. We need neither actual derived descent
nor genuine K-theory.

This file contains the basic definitions and contravariance.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open BComplex

variable {k : Type} [CommRing k]

/-- Weak perfect complex on a space. Assigns strictly perfect complexes to all affine
test points, with semilinear comparison chain maps that are cartesian and compatible
up to homotopy.

An optional system of arrows lets us impose equivariance.
-/
structure WPerf (X : Space k) (F : Arrows X := Arrows.plain X) where
  obj {A} (x : X A) : BComplex A
  perf {A} (x : X A) : (obj x).IsPerf
  map {A B} {φ : A ⟶ B} {x : X A} {y : X B} (a : F.arr φ x y) :
    Map φ.hom.toRingHom (obj x) (obj y)
  cart {A B} {φ : A ⟶ B} {x : X A} {y : X B} (a : F.arr φ x y) : (map a).IsCart
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x : X A} {y : X B} {z : X C}
    (a : F.arr φ x y) (b : F.arr ψ y z) : (map b).comp (map a) ≈ₕ map (F.comp a b)

variable {X Y Z : Space k} {F : Arrows X} {G : Arrows Y}
variable {s : Set X.Pt} {t : Set Y.Pt}

namespace WPerf

/-- Map compatible up to homotopy. -/
structure Hom (P Q : WPerf X F) where
  app {A} (x : X A) : (P.obj x).Hom (Q.obj x)
  nat {A B} {φ : A ⟶ B} {x : X A} {y : X B} (a : F.arr φ x y) :
    (Q.map a).comp (app x) ≈ₕ (app y).comp (P.map a)

/-- Isomorphic as diagrams in homotopy category. -/
def Iso (P Q : WPerf X F) : Prop :=
  ∃ f : Hom P Q, ∀ {A} (x : X A), (f.app x).IsEqv

/-- Can be made into a triangle. -/
def Triangle (P Q R : WPerf X F) : Prop :=
  ∃ (f : Hom P Q) (g : Hom Q R)
    (h : ∀ {A} (x : X A), (R.obj x).Hom (P.obj x).shift),
    (∀ {A B} {φ : A ⟶ B} {x : X A} {y : X B} (a : F.arr φ x y),
      (P.map a).shift.comp (h x) ≈ₕ (h y).comp (R.map a)) ∧
    ∀ {A} (x : X A), BComplex.Triangle (f.app x) (g.app x) (h x)

/-- Support contained in a set (checked on field-valued points). -/
def Supp (P : WPerf X F) (s : Set X.Pt) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ (_ : IsField A) (x : X A) (p : PrimeSpectrum A),
    Space.point x p ∉ s → (P.obj x).IsZero

lemma supp_univ (P : WPerf X F) : P.Supp Set.univ :=
  fun _ _ _ _ h => False.elim (h trivial)

lemma Supp.mono {P : WPerf X F} (hp : P.Supp s) {s'} (h : s ⊆ s') : P.Supp s' :=
  fun _ ha x p hx => hp ha x p (fun h' => hx (h h'))

variable {f : X ⟶ Y} (u : Arrows.Map f F G) {P Q R : WPerf Y G}

/-- Equivariant pullback. -/
def pullF (P : WPerf Y G) : WPerf X F where
  obj x := P.obj (f.app x)
  perf x := P.perf _
  map a := P.map (u.arr a)
  cart a := P.cart _
  comp a b := by rw [u.arr_comp]; exact P.comp _ _

@[simp] lemma pullF_obj (P : WPerf Y G) {A} (x : X A) :
    (pullF u P).obj x = P.obj (f.app x) := rfl

/-- Pull back a map. -/
def Hom.pullF (α : Hom P Q) : Hom (pullF u P) (pullF u Q) where
  app x := α.app (f.app x)
  nat a := α.nat (u.arr a)

lemma Triangle.pullF (h : Triangle P Q R) :
    Triangle (pullF u P) (pullF u Q) (pullF u R) := by
  obtain ⟨α,β,d,n,k⟩ := h
  exact ⟨α.pullF u, β.pullF u, fun x => d (f.app x), fun a => n (u.arr a), fun _ => k _⟩

lemma Supp.pullF (hp : P.Supp t) (h : Space.ptMap f ⁻¹' t ⊆ s) : (pullF u P).Supp s :=
  fun _ ha x p hx => hp ha (f.app x) p (fun h' => hx (h h'))

/-- Strict pullback. -/
def pull (f : X ⟶ Y) : WPerf Y → WPerf X := pullF (Arrows.plainMap f)

lemma Supp.pull (f : X ⟶ Y) {P : WPerf Y} (hp : P.Supp t)
    (h : Space.ptMap f ⁻¹' t ⊆ s) : (pull f P).Supp s := hp.pullF _ h

end WPerf

noncomputable section

namespace WK

/-- Generators. -/
abbrev Gen (s : Set X.Pt) (F : Arrows X) := {P : WPerf X F // P.Supp s}

def rels (s : Set X.Pt) (F : Arrows X) : Submodule ℚ (Gen s F →₀ ℚ) :=
  Submodule.span ℚ {x | ∃ a b c : Gen s F, WPerf.Triangle a.val b.val c.val ∧
    x = Finsupp.single b 1 - (Finsupp.single a 1 + Finsupp.single c 1)}

end WK

/-- Weak-perfect K group with support in `s`. -/
def WK (s : Set X.Pt) (F : Arrows X := Arrows.plain X) : Type 1 :=
  (WK.Gen s F →₀ ℚ) ⧸ WK.rels s F
deriving AddCommGroup, Module ℚ

namespace WK
variable {P Q R : WPerf X F}

/-- Class -/
def of (P : WPerf X F) (hp : P.Supp s) : WK s F :=
  (rels s F).mkQ (Finsupp.single ⟨P,hp⟩ 1)

lemma of_triangle (hp : P.Supp s) (hq : Q.Supp s) (hr : R.Supp s)
    (h : WPerf.Triangle P Q R) : of Q hq = of P hp + of R hr := by
  unfold of
  change (rels s F).mkQ _ = (rels s F).mkQ _ + (rels s F).mkQ _
  rw [← map_add, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨⟨P,hp⟩,⟨Q,hq⟩,⟨R,hr⟩,h,rfl⟩

variable {M : Type*} [AddCommGroup M] [Module ℚ M]
variable (q : ∀ P : WPerf X F, P.Supp s → M)
  (h : ∀ ⦃P Q R⦄ (hp : P.Supp s) (hq : Q.Supp s) (hr : R.Supp s),
    WPerf.Triangle P Q R → q Q hq = q P hp + q R hr)

/-- Universal property -/
def lift : WK s F →ₗ[ℚ] M :=
  (rels s F).liftQ (Finsupp.linearCombination ℚ (fun a => q a.val a.property)) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,c,ht,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simpa [sub_eq_zero] using h a.property b.property c.property ht)

@[simp] lemma lift_of (hp : P.Supp s) : lift q h (of P hp) = q P hp := by
  change Finsupp.linearCombination ℚ (fun a : Gen s F => q a.val a.property)
    (Finsupp.single ⟨P,hp⟩ 1) = _
  simp


@[elab_as_elim]
lemma inductionOn {motive : WK s F → Prop} (x : WK s F)
    (of : ∀ P hp, motive (of P hp))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : ℚ) x, motive x → motive (a • x)) : motive x := by
  let g : (Gen s F →₀ ℚ) →ₗ[ℚ] WK s F := (rels s F).mkQ
  obtain ⟨y,rfl⟩ := (show Function.Surjective g from (rels s F).mkQ_surjective) x
  induction y using Finsupp.induction_linear with
  | zero => simpa
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | single a b =>
    rw [show Finsupp.single a b = b • Finsupp.single a 1 by simp, map_smul]
    exact smul _ _ (of a.val a.property)

lemma ext {f g : WK s F →ₗ[ℚ] M}
    (h : ∀ P hp, f (of P hp) = g (of P hp)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using WK.inductionOn <;> simp [*]

/-- Enlarge support. -/
def enlarge {t} (h : s ⊆ t) : WK s F →ₗ[ℚ] WK t F :=
  lift (fun P hp => of P (hp.mono h)) (fun _ _ _ _ _ _ => of_triangle _ _ _)

@[simp] lemma enlarge_of {t} (h : s ⊆ t) (hp : P.Supp s) :
    enlarge h (of P hp) = of P (hp.mono h) := lift_of ..

/-- Equivariant pullback -/
def pullF {f : X ⟶ Y} (u : Arrows.Map f F G) (h : Space.ptMap f ⁻¹' t ⊆ s) :
    WK t G →ₗ[ℚ] WK s F :=
  lift (fun P hp => of (P.pullF u) (hp.pullF u h))
    (fun _ _ _ _ _ _ i => of_triangle _ _ _ (i.pullF u))

@[simp] lemma pullF_of {P : WPerf Y G} {f : X ⟶ Y} (u : Arrows.Map f F G)
    (h : Space.ptMap f ⁻¹' t ⊆ s) (hp : P.Supp t) :
    pullF u h (of P hp) = of (P.pullF u) (hp.pullF u h) := lift_of ..

/-- Pullback -/
def pull (f : X ⟶ Y) (h : Space.ptMap f ⁻¹' t ⊆ s) : WK t →ₗ[ℚ] WK s :=
  pullF (Arrows.plainMap f) h

@[simp] lemma pull_of {P : WPerf Y} (f : X ⟶ Y)
    (h : Space.ptMap f ⁻¹' t ⊆ s) (hp : P.Supp t) :
    pull f h (of P hp) = of (P.pull f) (hp.pull f h) := pullF_of ..

lemma pull_id (h : Space.ptMap (𝟙 X) ⁻¹' s ⊆ s) (x : WK s) :
    pull (𝟙 X) h x = x := by
  induction x using WK.inductionOn with
  | of => rw [pull_of]; rfl
  | zero | add | smul => simp [*]

lemma pull_pull {u : Set Z.Pt} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Space.ptMap f ⁻¹' t ⊆ s) (hg : Space.ptMap g ⁻¹' u ⊆ t) (x : WK u) :
    pull f hf (pull g hg x) =
      pull (f ≫ g) (fun a ha => hf (hg (by rw [Set.mem_preimage, ← Space.ptMap_comp]; exact ha))) x := by
  induction x using WK.inductionOn with
  | of => erw [pull_of, pull_of, pull_of]; rfl
  | zero | add | smul => simp [*]

end WK
end
end OAI.NumberTheory.Langlands.AG
