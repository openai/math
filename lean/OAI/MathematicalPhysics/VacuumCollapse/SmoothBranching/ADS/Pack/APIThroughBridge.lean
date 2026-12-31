module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFieldDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.APIPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Identifying the separated plane moments

Second packet has chart center q', first q, with sin(q−q') nonzero.
We use `twLoc` charts of widths b (second), a (first); thus
the broad kernels occur at a=b=0. The cutoff makes the optical
expressions smooth in these parameters.

* `FieldTheory`: laws of the through fields as used on complex packets.
  We always pass τ = q−q' even to `crossAdj`.
* `ThroughBridgeTheory`: the leading value and both first derivatives
  of the cutoff optical plane symbol, in suitable pairings.

See ADS qpack (separated charts); imech (through kernels).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Wave Plane
open scoped ComplexConjugate

/-- Common field laws for mixed packet pairs. -/
structure FieldLaws [Zoom] {A R : Type} [Arcs A] [Reps A R] [Star A]
    (F : K → Rad → Rad → KS2 → A) : Prop where
  regular {p : ℝ} (hp : 0 < p)
      {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y') (τ : K) :
    RegularZ (2*p) (F τ y y') Set.univ
  star_eq {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    star (F τ y y') = F τ y' y

theorem FieldLaws.smooth [Zoom] {A R : Type} [Arcs A] [Reps A R] [Star A]
    {F : K → Rad → Rad → KS2 → A} (h : FieldLaws F)
    {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    SmoothZ (F τ y y') Set.univ := by
  obtain ⟨p, hy⟩ := hy
  obtain ⟨p', hy'⟩ := hy'
  have hp : 0 < max (max p p') 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  exact (h.regular hp (hy.mono (le_max_of_le_left (le_max_left ..)))
    (hy'.mono (le_max_of_le_left (le_max_right ..))) τ).smoothZ

class FieldTheory [Through] : Prop where
  crossVal_laws [Zoom] : FieldLaws crossVal
  crossTime_laws [Zoom] : FieldLaws crossTime
  crossImpact_laws [Zoom] : FieldLaws crossImpact
  crossAdj_laws [Zoom] : FieldLaws crossAdj

  crossVal_even [Zoom] {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    Function.Even (crossVal τ y y')
  crossTime_even [Zoom] {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    Function.Even (crossTime τ y y')
  crossImpact_odd [Zoom] {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    Function.Odd (crossImpact τ y y')
  crossAdj_even [Zoom] {y y' : Rad} (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    Function.Even (crossAdj τ y y')

  crossVal_dual [Zoom] {x x' y y' : Rad} (hx : RadNice x) (hx' : RadNice x')
      (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    (∫ᶻ n, mρ x x' n * crossVal τ y y' n ∂kProb2) =
      ∫ᶻ n, mρ y y' n * crossVal (-τ) x x' n ∂kProb2

  crossAdj_dual [Zoom] {x x' y y' : Rad} (hx : RadNice x) (hx' : RadNice x')
      (hy : RadNice y) (hy' : RadNice y') (τ : K) :
    (∫ᶻ n, mρ x x' n * crossAdj τ y y' n ∂kProb2) =
      ∫ᶻ n, mTime y y' n * crossTime (-τ) x x' n +
        mImpact y y' n ⬝ᵥ crossImpact (-τ) x x' n ∂kProb2

export FieldTheory (crossVal_laws crossTime_laws crossImpact_laws crossAdj_laws
  crossVal_even crossTime_even crossImpact_odd crossAdj_even crossVal_dual crossAdj_dual)

/-- Average of the cutoff symbol against a Wigner distribution. -/
def broadCut [Zoom] (T q q' : K) (y y' : Rad) (Z : Zond) (a b : K) : KC :=
  ∫ᶻ W, symbolCut T (twLoc q a Z) (twLoc q' b W) • kwig y y' W

/-- Through kernel and first-derivative identities. -/
class ThroughBridgeTheory [Through] : Prop where

  /-- Zeroth order, positional form. -/
  symbolCut_broad [Zoom]
      {p : ℝ} (hp : 0 < p) {q q' : K} (hq : Across p q q')
      {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
      {T : K} (hT : 0 < T) (lT : Low (-100*p) T) {z : Sp} (hz : Low p z) :
    (∫ᶻ w, symbolCut T (twBroad q z) (twBroad q' w) • kip (y' w) (y w)) =
      erg z • crossVal (q-q') y y' (dir z)

  broadCut_zero [Zoom]
      {p : ℝ} (hp : 0 < p) {q q' : K} (hq : Across p q q')
      {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
      {T : K} (hT : 0 < T) (lT : Low (-100*p) T) {Z : Zond} (hz : Low p Z.1) :
    broadCut T q q' y y' Z 0 0 =
      erg Z.1 • crossVal (q-q') y y' (dir Z.1)

  /-- First-leg derivative, pointwise. Horizontality not required. -/
  broadCut_fst [Zoom]
      {p : ℝ} (hp : 0 < p) {q q' : K} (hq : Across p q q')
      {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
      {T : K} (hT : 0 < T) (lT : Low (-100*p) T) {Z : Zond} (hz : Low p Z.1) :
    difZ (fun a => broadCut T q q' y y' Z a 0) 0 1 =
      erg Z.1 • (twTime Z • crossTime (q-q') y y' (dir Z.1) +
        ∑ i, twImpact Z i • crossImpact (q-q') y y' (dir Z.1) i)

  /-- Second-leg derivative, paired. -/
  broadCut_snd [Zoom]
      {p : ℝ} (hp : 0 < p) {q q' : K} (hq : Across p q q')
      {x x' : Rad} (hx : RadBand p x) (hx' : RadBand p x') (ex : Function.Even (mρ x x'))
      {y y' : Rad} (hy : RadBand p y) (hy' : RadBand p y')
      {T : K} (hT : 0 < T) (lT : Low (-100*p) T) :
    (∫ᶻ z, kip (x' z) (x z) * difZ (broadCut T q q' y y' (z,0) 0) 0 1) =
      ∫ᶻ n, mρ x x' n * crossAdj (q-q') y y' n ∂kProb2

export ThroughBridgeTheory (symbolCut_broad broadCut_zero broadCut_fst broadCut_snd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
