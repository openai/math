module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Horizontal
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Realizability
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed

/-!
# Realization of filtered comparisons with bounds on changes of basis
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

/-- Realizations with gauge bounds. `See low d X F W` records cost `d` for the
filtration `F` and rational weight flags `W` over the specified set `low`.
Each weight flag is descending, with index `p` representing weight step `-p`. -/
structure RealizationRules (R : Diagram) extends RealizationClosure R where
  See {I : Type} [DecidableEq I] [Fintype I] :
    Set R.Pick → ℕ → ComparisonFamily R I → ModuleFlag R.K⸨X⸩ I → (R.Pick → ModuleFlag ℚ I) → Prop
  see_lr {I : Type} [DecidableEq I] [Fintype I] {low d} {X : ComparisonFamily R I} {F W} :
    See low d X F W → LR X F
  see_weaken {I : Type} [DecidableEq I] [Fintype I] {low low' d d'} {X : ComparisonFamily R I} {F W} :
    See low d X F W → low' ⊆ low → d ≤ d' → See low' d' X F W
  see_unit (low) : See low 0 (ComparisonFamily.unit R) (ModuleFlag.jump 0) (fun _ => ModuleFlag.jump 0)
  see_sum {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {low d} {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {F G W W'} :
    See low d X F W → See low d Y G W' →
      See low d (X.sum Y) (F.plus G) (fun p => (W p).plus (W' p))
  see_tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {low d e} {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {F G W W'} :
    See low d X F W → See low e Y G W' →
      See low (d+e) (X.tensor Y) (F.tensor G) (fun p => (W p).tensor (W' p))
  see_dual {I : Type} [DecidableEq I] [Fintype I] {low d} {X : ComparisonFamily R I} {F W} :
    See low d X F W → See low d X.dual (dualF F) (fun p => dualF (W p))
  see_map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {low d} {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f F W} :
    X.GoodMap Y f → Surjective f.mulVec → See low d X F W →
      See low d Y (F.map (castL f)) (fun p => (W p).map (X.rat Y f p))
  see_comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {low d} {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f G W} :
    X.GoodMap Y f → Injective f.mulVec → See low d Y G W →
      See low d X (G.comap (castL f)) (fun p => (W p).comap (X.rat Y f p))

/-- Comparison with de Rham filtration `F` and weight filtration `W`. -/
@[ext]
structure FilteredComparison (R : Diagram) [CharZero R.K] (I : Type) [DecidableEq I] [Fintype I] where
  snap : ComparisonFamily R I
  F : ModuleFlag R.K I
  W : ModuleFlag ℚ I
  conn : Coeff R.K I

variable {R : Diagram} [CharZero R.K]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

namespace FilteredComparison

def unit (R : Diagram) [CharZero R.K] : FilteredComparison R Unit :=
  ⟨ComparisonFamily.unit R, ModuleFlag.jump 0, ModuleFlag.jump 0, 0⟩

variable (X : FilteredComparison R I) (Y : FilteredComparison R J)

def sum : FilteredComparison R (I ⊕ J) :=
  ⟨X.snap.sum Y.snap, X.F.plus Y.F, X.W.plus Y.W, cPlus X.conn Y.conn⟩

def tensor : FilteredComparison R (I × J) :=
  ⟨X.snap.tensor Y.snap, X.F.tensor Y.F, X.W.tensor Y.W,
   cTensor X.conn Y.conn⟩

def dual : FilteredComparison R I :=
  ⟨X.snap.dual, dualF X.F, dualF X.W, cDual X.conn⟩

structure In (f : Matrix J I R.K) : Prop where
  goodMap : X.snap.GoodMap Y.snap f
  horizontal : Horizontal X.conn Y.conn f
  mono : Injective f.mulVec
  F : Y.F.comap f = X.F
  W (p) : Y.W.comap (X.snap.rat Y.snap f p) = X.W

structure To (f : Matrix J I R.K) : Prop where
  goodMap : X.snap.GoodMap Y.snap f
  horizontal : Horizontal X.conn Y.conn f
  epi : Surjective f.mulVec
  F : X.F.map f = Y.F

structure Out (f : Matrix J I R.K) : Prop extends X.To Y f where
  W (p) : X.W.map (X.snap.rat Y.snap f p) = Y.W

/-- Constant arc. -/
abbrev L : ModuleFlag R.K⸨X⸩ I := X.F.vecScale (algebraMap _ _)

end FilteredComparison

namespace RealizationRules

variable (S : RealizationRules R)

abbrev Rich : Prop := S.arena.Rich

structure On (X : FilteredComparison R I) : Prop where
  still : X.snap.Still
  playable : ∃ F, S.LR X.snap F ∧ ∀ d, F.Griff (covL X.conn d)

def On.scene {S : RealizationRules R} {X : FilteredComparison R I} (h : S.On X) : S.arena.FlagObject I :=
  ⟨⟨X.snap, h.still⟩, X.conn, h.playable⟩

structure PinnedRealization (low : Set R.Pick) (d : ℕ) (X : FilteredComparison R I) : Prop extends S.On X where
  rich : S.Rich
  see : S.See low d X.snap X.L (fun _ => X.W)
  pinned : toOn.scene.HasScalarAction

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
