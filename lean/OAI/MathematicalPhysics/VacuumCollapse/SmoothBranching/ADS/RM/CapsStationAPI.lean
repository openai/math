module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs

/-!
# Stationary operators across periods

A stationary operator is given on every time circle, with matrix elements
on each temporal-frequency fiber depending continuously on the frequency.
We impose estimates uniform in the periods via a nonstandard hypothesis
for all choices of period. The inversion criterion for a selfadjoint
operator uses ellipticity (in the form of a parametrix) and the qualitative
triviality of exact smooth kernel on each ordinary cylinder. This is for
the fixed-background inversions in ADS, XLocal (pole and gauge arguments).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped ContDiff

variable {I J : Type}

/-- One operator for each period. -/
abbrev PerOp (I J : Type) := [Period] → COp I J

/-- Operators induced from a single fiber profile on the frequency line. -/
def Coherent (T : PerOp I J) : Prop :=
  ∃ f : ℝ → SOp I J,
    (∀ q p, Continuous (fun t => (f t).get q p)) ∧
    ∀ [Period], T = fiberOp fun k => f (tau k)

/-- Uniform stationary smooth operator of order `m`. -/
structure Station (m : ℝ) (T : PerOp I J) : Prop where
  coherent : Coherent T
  smooth : ∀ [HPeriod], Smooth .base 1 m T

class StationAPI : Prop where
  congr {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {S T : PerOp I J} (h : Station m S)
    (hST : ∀ [Period], S = T) :
    Station m T
  mono {I J : Type} [Fintype I] [Fintype J]
    {m n : ℝ} {T : PerOp I J} (h : Station m T) (hm : m ≤ n) :
    Station n T
  mbd {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} (h : Station m T) (s : ℝ) :
    ∃ C : ℝ, ∀ [Period], MBd (full (s + m)) (full s) T C
  maps {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {T : PerOp I J} (h : Station m T) [Period] (s : ℝ) :
    MMaps (full (s + m)) (full s) T

  zero {I J : Type} [Fintype I] [Fintype J] (m : ℝ) :
    Station m (fun [Period] => (0 : COp I J))
  add {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {S T : PerOp I J} (hs : Station m S) (ht : Station m T) :
    Station m (S + T)
  neg {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} (h : Station m T) :
    Station m (-T)
  sub {I J : Type} [Fintype I] [Fintype J]
    {m : ℝ} {S T : PerOp I J} (hs : Station m S) (ht : Station m T) :
    Station m (S - T)
  smul {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} (h : Station m T) (c : ℂ) :
    Station m (c • T)
  sum {I J : Type} [Fintype I] [Fintype J] {α : Type} {m : ℝ}
    {s : Finset α} {T : α → PerOp I J} (h : ∀ i ∈ s, Station m (T i)) :
    Station m (∑ i ∈ s, T i)
  dag {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} (h : Station m T) :
    Station m T†
  mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m n : ℝ} {S : PerOp J K} {T : PerOp I J}
    (hs : Station m S) (ht : Station n T) :
    Station (m + n) (S ⊚ T)
  bar {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {T : PerOp I J} (h : Station m T) :
    Station m (barMat T)

  one {I : Type} [Fintype I] :
    Station 0 (fun [Period] => (1 : COp I I))
  station_frameOp {I : Type} [Fintype I] (i : Fin 4) :
    Station 1 (frameOp (I := I) i)
  station_matrixOp {I J : Type} [Fintype I] [Fintype J] {f : S3 → Matrix J I ℂ}
    (hf : ∀ j i, Cm S3 ∞ (fun p => f p j i)) :
    Station 0 (matrixOp (fun p => f p.2))
  station_scalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hf : Cm S3 ∞ f) :
    Station 0 (scalarOp (I := I) (fun p => f p.2))

  exists_inverse {I : Type} [Fintype I] {T : PerOp I I} (h : Station 0 T)
    (hdag : ∀ [Period], T† = T)
    (hell : ∀ [HPeriod], ∃ L : Hy (COp I I), Smooth .base 1 0 L ∧
      Smooth .base 1 (-1) (1 - L ⊚ T))
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0) :
    ∃ V : PerOp I I, Station 0 V ∧
      ∀ [Period], V† = V ∧ T ⊚ V = 1 ∧ V ⊚ T = 1

namespace Station
export StationAPI (congr mono mbd maps zero add neg sub smul sum dag mul bar one exists_inverse)
end Station

export StationAPI (station_frameOp station_matrixOp station_scalarOp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
