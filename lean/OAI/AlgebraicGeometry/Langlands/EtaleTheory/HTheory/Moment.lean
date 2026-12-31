module

public import Mathlib.LinearAlgebra.Trace

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pairs

/-!
# Trace of kernels

We calculate the trace of the composite of a kernel operator
and any linear map (`moment`), when the kernel is a pure tensor.
We derive transport compatibility, again without requiring invertibility.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K L R S : Type} [Field K] [Field L] [Field R] [Field S]
variable (T : HTheory K R)

/-- Trace of loop through the kernel and back by B. -/
def moment (X Y : Over (spec K)) (d : ℕ) {i j k : ℕ}
    (B : T.H Y j →ₗ[R] T.H X i) (z : T.H (Box X Y) k) : R :=
  LinearMap.trace _ _ (B.comp (T.opr X Y d k i j z))

variable {X Y : Over (spec K)} {d i j k a b : ℕ}
variable {T}

lemma moment_cross (h : T.Pairing X Y) [Module.Finite R (T.H X i)]
    (d : ℕ) (B : T.H Y j →ₗ[R] T.H X i)
    (p : a+b=k) (x : T.H X a) (y : T.H Y b) :
    T.moment X Y d B (T.exterior X Y p x y) =
      T.integ X d _ ((T.H X).cup rfl (B (T.redirect Y b j y)) x) := by
  let g : T.H X i →ₗ[R] R :=
    (T.integ X d (i+a)).comp (((T.H X).cup rfl).flip x)
  change _ = g _
  rw [moment, ← LinearMap.trace_smulRight g]
  congr 1
  ext v
  rw [LinearMap.comp_apply,LinearMap.smulRight_apply]
  unfold opr exterior
  rw [T.operator_cross h,map_smul]
  rfl


lemma moment_add (d : ℕ) (B : T.H Y j →ₗ[R] T.H X i)
    (z z' : T.H (Box X Y) k) :
    T.moment X Y d B (z+z') = T.moment X Y d B z + T.moment X Y d B z' := by
  simp [moment,LinearMap.comp_add]

variable {U : HTheory L S} {X' Y' : Over (spec L)}
    {σ : R →+* S}
    {f : GAlg.Semi σ (T.H X) (U.H X')}
    {g : GAlg.Semi σ (T.H Y) (U.H Y')}
    {w : GAlg.Semi σ (T.H (Box X Y)) (U.H (Box X' Y'))}

lemma TensorTransport.moment_eq
    [Module.Finite R (T.H X i)] [Module.Finite S (U.H X' i)]
    (t : TensorTransport T U f g w)
    (h : ScaleIntegral T U f d 1)
    {B : T.H Y j →ₗ[R] T.H X i} {B' : U.H Y' j →ₗ[S] U.H X' i}
    (hb : ∀ y, B' (g _ y) = f _ (B y))
    (z : T.H (Box X Y) k) :
    U.moment X' Y' d B' (w _ z) = σ (T.moment X Y d B z) := by
  induction z using t.src.induction with
  | zero => simp [moment]
  | add _ _ h₁ h₂ => rw [map_add,moment_add,moment_add,h₁,h₂,map_add]
  | pure p x y =>
    rw [t.cross, moment_cross t.tgt, moment_cross t.src, redirect_semi, hb,
      ← f.map_cup,h.integ,one_mul]


variable (T)

/-- Alternating trace around the diagram X→Y→X→X. -/
def alternating (X Y : Over (spec K)) (d e : ℕ) {k l : ℕ}
    (z : T.H (Box X Y) k) (z' : T.H (Box Y X) l)
    (A : ∀ i, Module.End R (T.H X i)) : R :=
  ∑ i ∈ Finset.range (2*d+1), (-1)^i *
    T.moment X Y d
      ((A i).comp (T.opr Y X e l (i+k-2*d) i z')) z

variable {T}

lemma TensorTransport.alternating_eq
    {w' : GAlg.Semi σ (T.H (Box Y X)) (U.H (Box Y' X'))}
    [∀ i, Module.Finite R (T.H X i)] [∀ i, Module.Finite S (U.H X' i)]
    {e l : ℕ}
    (t : TensorTransport T U f g w) (t' : TensorTransport T U g f w')
    (h : ScaleIntegral T U f d 1) (h' : ScaleIntegral T U g e 1)
    (z : T.H (Box X Y) k) (z' : T.H (Box Y X) l)
    {A : ∀ i, Module.End R (T.H X i)}
    {A' : ∀ i, Module.End S (U.H X' i)}
    (hA : ∀ i x, A' i (f _ x) = f _ (A i x)) :
    U.alternating X' Y' d e (w _ z) (w' _ z') A' =
      σ (T.alternating X Y d e z z' A) := by
  rw [alternating,alternating,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_

  rw [map_mul,map_pow,map_neg,map_one]
  refine congrArg _ (t.moment_eq h (fun y => ?_) _)
  rw [LinearMap.comp_apply,t'.act h',one_smul,hA,LinearMap.comp_apply]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
