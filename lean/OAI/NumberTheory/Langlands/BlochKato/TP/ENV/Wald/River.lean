module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Affix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Staff

/-!
# Wald interface: finite Laurent map

We enter Laurent sections of a fan through completed patch slots (cycles),
at a fixed coefficient level. This module fixes the bare map and the
induced stack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

open Studio Local CMP

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {F : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {N : Nominal R} {B : Album N} {T : Staff F I}

/-- Cap data for the patch + unary axis at hand. -/
abbrev feeder (T : Staff F I) (x k A C d) (u : Tuner) (m) :=
  ((T.patch x A C).F m).cap [u.trig K x] k (-drip K x d)

variable (p B T) in
structure River where
  /-- Intended for `x = X.root`, `k = X.cut K`, `v = u.v`.
  Separate parameters to fix syntactic equalities in diagrams. -/
  ins (X : Fan) (x : ℕ) (k : Set (Paint K)) (A C : ℝ) (d : Holes)
      (v : VPlace) (u : Tuner) (m : ℕ) :
    (feeder T x k A C d u m).cycles 0 →ₗ[R] (B.curve (digits p m I) X.test).L v

/-- Form principal parts from the cap columns at a finite set V of places. -/
def River.stack (H : River p B T)
    (X : Fan) (x k A C d) (V : Finset VPlace) (u : ↥V → Tuner) (m) :=
  (B.curve (digits p m I) X.test).mkP V ((B.fil _ _).mer V) ∘ₗ
    LinearMap.piMap fun v => H.ins X x k A C d v (u v) m

/-- Slot to caps on cycles. -/
abbrev feeds (T : Staff F I) (x k A C d) (V : Finset VPlace) (u : ↥V → Tuner) (m) :=
  LinearMap.pi fun v =>
    (((T.patch x A C).F m).slotCap [(u v).trig K x] k (-drip K x d)).cycles 0

/-- Exactness requirement for the stack. -/
def River.Strong (H : River p B T)
    (X x k A C d V u m) :=
  Function.Injective (feeds T x k A C d V u m) ∧
  Function.Exact (feeds T x k A C d V u m) (H.stack X x k A C d V u m) ∧
  ((((T.patch x A C).F m).slot k (-drip K x d)).Van 1 →
    Function.Surjective (H.stack X x k A C d V u m))

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
