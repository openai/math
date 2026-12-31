module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.AG.RealCoeff
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# A calculus for vanishing of measured polynomials

A formal proof system `Dzero`. Objects are groupoids G together with a
subspace M of "measured" classes in its real equivariant Picard group.
A test is a map of groupoids preserving measured classes under pullback.

We can prove that a polynomial in measured classes vanishes, with:
* ideal rules;
* empty base;
* append a measured line with section of its dual, testing on its zeros;
* principalize a bundle map into the unit, testing on spaces where it
  is zero or generates a measured line and is generically nonzero.

Tests in these inference rules need only have reduced object space. No
geometric conditions on G itself. This file defines the system only;
its consequences and the geometric interpretation in applications will
be given separately.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

/-- Measured classes. -/
abbrev Span (G : GD X) := Submodule ℝ (RealCoeff (EPic G))

/-- Polynomials in measured classes. -/
abbrev Chars (M : Span G) := SymmetricAlgebra ℝ M

/-- Real class of an equivariant line. -/
abbrev wt (L : ELine G) := RealCoeff.of L.cls

variable {M : Span G} {N : Span H} {O : Span I}

/-- Character of a measured line. -/
def charLine (L : ELine G) (hL : wt L ∈ M) : Chars M :=
  SymmetricAlgebra.ι ℝ M ⟨wt L, hL⟩

/-- Pullback between measured subspaces. -/
structure Test (M : Span G) (N : Span H) where
  f : Y ⟶ X
  g : GD.Map H G f
  mem : ∀ x ∈ M, RealCoeff.map (EPic.pull g) x ∈ N

namespace Test

variable (i : Test M N) (j : Test N O)

lemma measured {L : ELine G} (h : wt L ∈ M) : wt (L.pull i.g) ∈ N := by
  simpa [wt] using i.mem _ h

def lin : M →ₗ[ℝ] N := LinearMap.restrict _ i.mem

def pull : Chars M →ₐ[ℝ] Chars N :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℝ N ∘ₗ i.lin)

@[simp] lemma pull_ι (x : M) :
    i.pull (SymmetricAlgebra.ι ℝ M x) = SymmetricAlgebra.ι ℝ N (i.lin x) :=
  SymmetricAlgebra.lift_ι_apply _ _

@[simp] lemma pull_charLine (L : ELine G) (h : wt L ∈ M) :
    i.pull (charLine L h) = charLine (L.pull i.g) (i.measured h) := by
  rw [charLine, pull_ι, charLine]
  congr
  exact Subtype.ext (RealCoeff.map_of _ _)

lemma base_comp :
    RealCoeff.map (EPic.pull (j.g.trans i.g)) =
    (RealCoeff.map (EPic.pull j.g)).comp (RealCoeff.map (EPic.pull i.g)) :=
  RealCoeff.ext (by simp [EPic.pull_comp])

def comp : Test M O where
  f := j.f ≫ i.f
  g := j.g.trans i.g
  mem x hx := by
    rw [i.base_comp j]
    exact j.mem _ (i.mem x hx)

@[simp] lemma lin_comp (x : M) : (i.comp j).lin x = j.lin (i.lin x) :=
  Subtype.ext (DFunLike.congr_fun (i.base_comp j) x.1)

@[simp] lemma pull_comp (x : Chars M) : (i.comp j).pull x = j.pull (i.pull x) := by
  suffices (i.comp j).pull = j.pull.comp i.pull from DFunLike.congr_fun this x
  ext; simp

end Test

/-- A principalization outcome, including total vanishing. -/
def Principal (M : Span G) {E : EQC G} (s : E ⟶ EQC.unit G) : Prop :=
  s.hom = 0 ∨
    (Dense (QC.surjLocus s.hom) ∧ ∃ (L : ELine G)
      (u : E ⟶ L.sheaf) (v : L.sheaf ⟶ EQC.unit G),
      wt L ∈ M ∧ QC.Surjective u.hom ∧ s = u ≫ v)

inductive Dzero : {X : Space k} → {G : GD X} → (M : Span G) → Chars M → Prop where
  | zero {X : Space k} {G : GD X} {M : Span G} : Dzero M 0
  | add {X : Space k} {G : GD X} {M : Span G} {x y} :
      Dzero M x → Dzero M y → Dzero M (x + y)
  | mul_left {X : Space k} {G : GD X} {M : Span G} (x) {y} :
      Dzero M y → Dzero M (x * y)
  | empty {X : Space k} {G : GD X} {M : Span G} {x} : IsEmpty X.Pt → Dzero M x
  | append {X : Space k} {G : GD X} {M : Span G} {x : Chars M}
      (L : ELine G) (hL : wt L ∈ M) (s : L.sheaf ⟶ EQC.unit G) :
      (∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N), Reduced Y →
        ((EQC.pull i.g).map s).hom = 0 → Dzero N (i.pull x)) →
      Dzero M (charLine L hL * x)
  | principal {X : Space k} {G : GD X} {M : Span G} {x : Chars M}
      {E : EQC G} (hE : E.val.IsBundle) (s : E ⟶ EQC.unit G) :
      (∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N), Reduced Y →
        Principal N ((EQC.pull i.g).map s) → Dzero N (i.pull x)) →
      Dzero M x

lemma Dzero.pull {x : Chars M} (h : Dzero M x) (i : Test M N) : Dzero N (i.pull x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih jh => rw [map_add]; exact .add (ih i) (jh i)
  | mul_left _ _ ih => rw [map_mul]; exact .mul_left _ (ih i)
  | empty h => exact .empty ⟨fun y => h.false (Space.ptMap i.f y)⟩
  | append L hL s h _ =>
    rw [map_mul, Test.pull_charLine]
    refine .append _ _ ((EQC.pull i.g).map s) ?_
    intro _ _ _ j hY e
    rw [← Test.pull_comp]
    exact h (i.comp j) hY e
  | principal hE s h _ =>
    refine .principal ?_ ((EQC.pull i.g).map s) ?_
    · exact hE.pull i.f
    intro _ _ _ j hY e
    rw [← Test.pull_comp]
    exact h (i.comp j) hY e

end OAI.NumberTheory.Langlands.AG.Tangent
