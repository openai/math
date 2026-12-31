module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermPair
public import OAI.NumberTheory.Langlands.Subrank.SubrankQuotient

/-!
# Local window cuts at a return germ

In the family `X` of objects, assumed eventually local with bounded
scaled length, `γ.UCut X` is the ranked lattice of subobjects in the
ultralimit at germ `γ`. All local lengths normalized by `δ_p`.

For windows of depth `b` on bundle `A`, this is `γ.Cut A b`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

/-- Evaluated length, divided by `δ_p`. -/
def PPoint.scaledLen (q : PPoint P) (X : R.C) : ℝ :=
  q.evaluation.len X / deltaPrime q.1

/-- Family of reductions at depth `b`. -/
abbrev PrimePlaces.depthFam (P : PrimePlaces R) (b : ℝ) (X : R.C) (i : PIndex P) : R.C :=
  P.reduceDepth i.2.1 b X

namespace ReturnGerm

variable (γ : ReturnGerm P)

/-- Family eventually local with bounded scaled length. -/
structure Valid (X : PIndex P → R.C) : Prop where
  isLocal : ∀ᶠ i in γ.filter, (P.place i.2.1).IsLocal (X i)
  bounded : ∃ C, ∀ᶠ i in γ.filter, i.2.scaledLen (X i) ≤ C

/-- Ultraproduct rank. -/
def uRank (X : PIndex P → R.C) : Subrank (∀ i, Sb (X i)) :=
  .ofFun fun U => γ.lim fun i => i.2.scaledLen (U i).obj

/-- Ultralimit ranked lattice. -/
abbrev UCut (X : PIndex P → R.C) := (γ.uRank X).Space

variable {X Y : PIndex P → R.C}

/-- Cut given by a family of representatives. -/
def cutOf (U : ∀ i, Sb (X i)) : γ.UCut X :=
  (γ.uRank X).proj U

@[simp] lemma cutOf_out (U : γ.UCut X) : γ.cutOf U.out = U :=
  Subrank.Space.proj_out U

lemma surjective_cutOf : Function.Surjective (γ.cutOf (X := X)) :=
  (γ.uRank X).surjective_proj

lemma cutOf_mono : Monotone (γ.cutOf (X := X)) :=
  (γ.uRank X).proj_mono

@[simp] lemma cutOf_bot : γ.cutOf (X := X) (fun _ => ⊥) = ⊥ := rfl
@[simp] lemma cutOf_top : γ.cutOf (X := X) (fun _ => ⊤) = ⊤ := rfl

variable (U V : ∀ i, Sb (X i))

@[simp] lemma cutOf_sup : γ.cutOf (fun i => U i ⊔ V i) = γ.cutOf U ⊔ γ.cutOf V := rfl
@[simp] lemma cutOf_inf : γ.cutOf (fun i => U i ⊓ V i) = γ.cutOf U ⊓ γ.cutOf V := rfl

/-- Apply family of functions. -/
def mapCut (f : ∀ i, Sb (X i) → Sb (Y i)) (a : γ.UCut X) : γ.UCut Y :=
  γ.cutOf fun i => f i (a.out i)

/-- Push in ultralimit. -/
def push (f : ∀ i, Mor (X i) (Y i)) : γ.UCut X → γ.UCut Y :=
  γ.mapCut fun i => (f i).push

/-- Pull in ultralimit. -/
def pull (f : ∀ i, Mor (X i) (Y i)) : γ.UCut Y → γ.UCut X :=
  γ.mapCut fun i => (f i).pull

/-- Local cuts at depth `b`. -/
abbrev Cut (A : R.Bundle) (b : ℝ) := γ.UCut (P.depthFam b A.obj)

/-- Specialization in ultralimit at depth `b`, for a varying family of cuts. -/
def specialize (A : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) : γ.Cut A b :=
  γ.cutOf fun i => P.spDepth i.2.1 b A (X i)

/-- Specialization of an `n`-indexed family. -/
def bar (A : R.Bundle) (b : ℝ) (X : ℝ → A.Cut) : γ.Cut A b :=
  γ.specialize A b fun i => X i.1

/-- Projection to smaller depth. -/
def project (A : R.Bundle) (b c : ℝ) : γ.Cut A b → γ.Cut A c :=
  γ.push fun i => P.projDepth i.2.1 b c A.obj

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
