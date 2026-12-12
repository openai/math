module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.BoundedFiltrations
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting
public import OAI.AlgebraicGeometry.ZilberPink.Availability.RationalGauge

/-! Bounded splitting on quiescent filtrations. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds
open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]
variable [CharZero K] {p : V → Prop} [Alcove p] [OnRat p K]
variable {X : GL i K} {Y : GL j K} {m n : ℕ} {f : Matrix j i K}

lemma stirrable_max (x : Both p X) (y : Both p Y) : BoundedSplitting X Y (MaxEntry p) :=
  fun _ a b => a.add <|
    (((y.val.mul a).mul x.back).sub a).smul (OnRat.rat (p := p) b)

lemma Casts.splitMono (hx : Casts X m) (hy : Casts Y n) (x : Both p X) (y : Both p Y)
    (e : f * X.val = Y.val * f) {g : Matrix i j K} (r : g * f = 1) (c : MaxEntry p g) :
    SplitMono p (quiescent X) (quiescent Y) f := by
  obtain ⟨_,a,b⟩ := hx.split_left hy e (stirrable_max y x) c r
  exact ⟨_,b,a⟩

lemma Casts.splitEpi (hx : Casts X m) (hy : Casts Y n) (x : Both p X) (y : Both p Y)
    (e : f * X.val = Y.val * f) {g : Matrix i j K} (r : f * g = 1) (c : MaxEntry p g) :
    SplitEpi p (quiescent X) (quiescent Y) f := by
  obtain ⟨_,a,b⟩ := hx.split_right hy e (stirrable_max y x) c r
  exact ⟨_,b,a⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
