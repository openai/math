/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
Copyright (c) 2023 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Floris van Doorn, Michael Rothgang

Mathlib.Analysis.Calculus.ContDiff.Operations
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Meromorphic
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol

/-!
# Meromorphic matrix calculus
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG
namespace Mer

variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
  {a b : X → ℂ}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] {f g : X → E}

lemma sum [CManifold X] {I : Type*} {s : Finset I} {f : I → X → E}
    (h : ∀ i ∈ s, Mer (f i) x) : Mer (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [Plots F] [IsHolModel F] (hf : Mer f x) (L : E →L[ℂ] F) :
    Mer (fun y => L (f y)) x := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a,ha, by simp only [← map_smul]; exact hf.lit_clm L⟩

end

variable {I : Type} [Fintype I]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] {f g : X → E}
variable {u : X → I → E}

lemma apply (h : Mer u x) (i) : Mer (fun y => u y i) x :=
  h.clm (ContinuousLinearMap.proj i)

lemma pi [CManifold X] (h : ∀ i, Mer (fun y => u y i) x) : Mer u x := by
  classical
  have : u = fun y => ∑ i, Pi.single i (u y i) := by
    ext; simp [Finset.sum_apply,Pi.single_apply]
  rw [this]
  exact sum fun i _ => (h i).clm (ContinuousLinearMap.single ℂ (fun _ : I => E) i)

end

variable {J K : Type} [Fintype J] [Fintype K]
    {e : X → Matrix I J ℂ}

lemma entry (h : Mer e x) (i j) : Mer (fun y => e y i j) x :=
  (show Mer (fun y i j => e y i j) x from h).apply i |>.apply j

lemma col (h : Mer e x) (j) : Mer (fun y => (e y).col j) x := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.lit_col j⟩

variable [CManifold X]

lemma matrix (h : ∀ i j, Mer (fun y => e y i j) x) : Mer e x :=
  show Mer (fun y i j => e y i j) x from pi fun i => pi (h i)

lemma transpose (h : Mer e x) : Mer (fun y => (e y)ᵀ) x :=
  matrix fun _ _ => h.entry _ _

lemma mulVec {v : X → J → ℂ} (h : Mer e x) (hv : Mer v x) :
    Mer (fun y => e y *ᵥ v y) x :=
  pi fun i => sum fun j _ => (h.entry i j).mul (hv.apply j)

lemma matmul {f : X → Matrix J K ℂ} (h : Mer e x) (hf : Mer f x) :
    Mer (fun y => e y * f y) x :=
  matrix fun i j => sum fun k _ => (h.entry i k).mul (hf.entry k j)

lemma poly {R : Type*} [CommSemiring R] [Algebra R ℂ]
    {ι : Type*} {f : X → ι → ℂ}
    (h : ∀ i, Mer (fun y => f y i) x) (P : MvPolynomial ι R) :
    Mer (fun y => MvPolynomial.aeval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.aeval_C]; exact const
  | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | mul_X _ _ h₁ => simp only [map_mul, MvPolynomial.aeval_X]; exact h₁.mul (h _)

def ring (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {a | Mer a x}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' _ := const

def read (x y : X) : ring x →+* ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (ring x).val |>.toRingHom

def pack (h : Mer e x) : Matrix I J (ring x) :=
  .of fun i j => ⟨_, h.entry i j⟩

variable [DecidableEq I] {p : X → Matrix I I ℂ}

lemma det (h : Mer p x) : Mer (fun y => (p y).det) x :=
  (show Mer _ x from (pack h).det.property).congr
    (.of_forall fun y => (read x y).map_det (pack h))

lemma adjugate (h : Mer p x) : Mer (fun y => (p y).adjugate) x :=
  matrix fun i j => (show Mer _ x from ((pack h).adjugate i j).property).congr
    (.of_forall fun y => congrArg (fun A => A i j) ((read x y).map_adjugate (pack h)))

lemma matInv (h : Mer p x) : Mer (fun y => (p y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.det.inv.smul h.adjugate

end Mer
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
