module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc

/-!
# Monochromatic symbols

Stationary operators with a **homogeneous** principal symbol at
the empty background, for the pole argument in ADS XLocal.
This combines three calculi: `Station`, `Principal`, `CompactSym`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Micro

structure Mono {I J : Type} [Fintype I] [Fintype J] (m : ℝ) (T : PerOp I J) (a : ASym I J) : Prop where
  station : Station m T
  principal [HPeriod] : Principal .base 1 m T (emptySym a)
  compact : CompactSym m (fun q _ => a q 1)

class MonoAPI : Prop where
  of_principal {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} {a : ASym I J}
    (hc : Coherent T)
    (hp : ∀ [HPeriod], Principal .base 1 m T (emptySym a))
    (ha : FrameHomog m (emptySym a)) : Mono m T a
  unique {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {S T : PerOp I J} {a b : ASym I J} (hs : Mono m S a) (ht : Mono m T b)
    (he : ∀ [Period], S = T) (q) {ζ} (hne : ζ ≠ 0) : a q 1 ζ = b q 1 ζ
  congr {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {T : PerOp I J} {a : ASym I J} (h : Mono m T a)
    {T' : PerOp I J} {a' : ASym I J}
    (ht : ∀ [Period], T = T') (ha : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = a' q 1 ζ) :
    Mono m T' a'
  zero {I J : Type} [Fintype I] [Fintype J] {m : ℝ} : Mono m (fun [Period] => (0 : COp I J)) 0
  one {I : Type} [Fintype I] [DecidableEq I] : Mono 0 (fun [Period] => (1 : COp I I)) 1
  add {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {S T : PerOp I J} {a b : ASym I J} (hs : Mono m S a) (ht : Mono m T b) :
    Mono m (S + T) (a + b)
  neg {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {T : PerOp I J} {a : ASym I J} (h : Mono m T a) : Mono m (-T) (-a)
  sub {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {S T : PerOp I J} {a b : ASym I J} (hs : Mono m S a) (ht : Mono m T b) :
    Mono m (S - T) (a - b)
  smul {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {T : PerOp I J} {a : ASym I J} (h : Mono m T a) (c : ℂ) : Mono m (c • T) (c • a)
  dag {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {T : PerOp I J} {a : ASym I J} (h : Mono m T a) : Mono m T† (fun q e ζ => (a q e ζ)ᴴ)
  sum {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {ι : Type}
    {s : Finset ι} {T : ι → PerOp I J} {a : ι → ASym I J}
    (h : ∀ i ∈ s, Mono m (T i) (a i)) :
    Mono m (∑ i ∈ s, T i) (∑ i ∈ s, a i)
  mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m n : ℝ}
    {S : PerOp J K} {T : PerOp I J} {a : ASym J K} {b : ASym I J}
    (hs : Mono m S a) (ht : Mono n T b) :
    Mono (m+n) (S ⊚ T) (fun q e ζ => a q e ζ * b q e ζ)
  frame {I : Type} [Fintype I] [DecidableEq I] (i : Fin 4) :
    Mono 1 (frameOp (I := I) i) (fun _ _ ζ => (Complex.I * (ζ i : ℂ)) • 1)
  matrix {I J : Type} [Fintype I] [Fintype J] {f : S3 → Matrix J I ℂ}
    (hf : ∀ j i, Cm S3 ∞ (fun q => f q j i)) :
    Mono 0 (matrixOp (fun p => f p.2)) (fun q _ _ => f q)
  lower {I J : Type} [Fintype I] [Fintype J] {m : ℝ}
    {T : PerOp I J} {a : ASym I J} (h : Mono m T a)
    (ha : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = 0) : Station (m-1) T
  raise {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J}
    (h : Station (m-1) T) : Mono m T 0
  exists_inverse {I : Type} [Fintype I] [DecidableEq I] {T : PerOp I I} {a : ASym I I}
    (h : Mono 0 T a) (hdag : ∀ [Period], T† = T)
    (hell : ∀ q ζ, ζ ≠ 0 → (a q 1 ζ).det ≠ 0)
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0) :
    ∃ V : PerOp I I, Mono 0 V (fun q e ζ => (a q e ζ)⁻¹) ∧
      ∀ [Period], V† = V ∧ T ⊚ V = 1 ∧ V ⊚ T = 1

namespace Mono
export MonoAPI (of_principal unique congr zero one add neg sub smul dag sum mul
  frame matrix lower raise exists_inverse)
end Mono

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
