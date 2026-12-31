module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Calculus
public import OAI.NumberTheory.Langlands.GridAPI
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# The optimizer theorem for cuts and flags (specification)

Paper 9, S7. Positive blend of two charges on a cut lattice `L` (which
can also be an interval between regular-grid cuts, reindexing `L`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Data. Good cuts `ok`, regular cuts `neat`, raw and relaxed
axis degrees, polarization coefficients. -/
structure Desk (L : Type) [CompleteLattice L] [Ranked L] where
  ok : L → Prop
  neat : L → Prop
  fee : Bool → L → ℝ
  ax : Bool → Degree L
  a : ℝ≥0
  b : ℝ≥0

namespace Desk

open Probability.Langlands

variable (S : Desk L)

/-- Direction `none` = mix, `some` = axis. -/
def d : Option Bool → L → ℝ
  | none => fun x => S.a * S.fee false x + S.b * S.fee true x
  | some i => S.fee i

def D : Option Bool → Degree L
  | none => S.a • S.ax false + S.b • S.ax true
  | some i => S.ax i

abbrev val (i) := (S.D i).potential

abbrev φ := S.val none

/-- Optimizer at center `X`, time `t`, for the mix. -/
abbrev P (t) (X) := S.φ.prox t X

def objective (t : ℝ) (X : Score2 L) (z : ℝ) (x : L) : ℝ :=
  t * S.d none x + X.pair (.ind x) - z * rk x

/-- Score relaxation and raw/relaxed agreement. -/
structure Relaxation : Prop where
  raw (i) : Calculus S.ok (S.d i)
  neat_ok {x} (hx : S.neat x) : S.ok x
  accurate (i) {x} (hx : S.neat x) : S.D i x = ↑(S.d i x)
  neat_bot : S.neat ⊥
  neat_top : S.neat ⊤
  completed (i) : (S.D i).PotentialFacts
  l2 (i) : (S.D i).hn.L2
  pixel (i) {X} (hx : Test S.neat X) : wage (S.d i) X = S.val i X
  upper (i) {X} (hx : Test S.ok X) :
    X ∈ (S.val i).dom ∧ wage (S.d i) X ≤ S.val i X
  /-- Recover any flag in metric, simultaneously also each value that is
  finite, even by regular finite flags. Together with `upper` and USC, says
  potentials are exactly USC relaxations. -/
  close (X : Score2 L) (ε : ℝ) (he : 0 < ε) :
    ∃ Y, Test S.neat Y ∧ dist Y X < ε ∧
      ∀ i, X ∈ (S.val i).dom → S.val i X ≤ wage (S.d i) Y + ε
  dom : S.φ.dom = (S.val false).dom ∩ (S.val true).dom
  mix {X} (hx : X ∈ S.φ.dom) :
    S.φ X = S.a * S.val false X + S.b * S.val true X
  /-- The auxiliary criterion `neat` implements regular grids exactly. -/
  grid {n} (C : FlagChain L n) (hc : ∀ k, S.ok (C.cut k)) :
    C.chainFuel S.ok (S.d none) < ⊤ ↔ ∀ k, S.neat (C.cut k)
  grid_axes (i) {n} (C : FlagChain L n) (hc : ∀ k, S.neat (C.cut k)) :
    C.chainFuel S.ok (S.d i) < ⊤
  slope (i) {X} (hx : Test S.neat X) {b} (hb : 0 ≤ b) :
    (S.val i).SlopeLe X b ↔ Rise S.ok (S.d i) X b

/-- Optimizer and regular-flag certificate. -/
structure Notice : Prop extends S.Relaxation where
  /-- Value finite at optimizer, slope inequalities. -/
  first {t} (ht : 0 < t) (X) :
    S.φ.SlopeLe (S.P t X) (dist X (S.P t X) / t)
  second {t} (ht : 0 < t) {X b} (hx : S.φ.SlopeLe X b) :
    dist X (S.P t X) / t ≤ b
  /-- Unique optimizer (gap form). -/
  gap {t} (ht : 0 < t) (X) {Y} (hy : Y ∈ S.φ.dom) :
    2 * t * (S.φ Y - S.φ (S.P t X)) ≤
      dist X Y ^ 2 - dist X (S.P t X) ^ 2 - dist Y (S.P t X) ^ 2
  contract {t} (ht : 0 < t) (X Y) : dist (S.P t X) (S.P t Y) ≤ dist X Y
  small (X) : Tendsto (fun t => S.P t X) (𝓝[>] 0) (𝓝 X)
  /-- Largest maximizing cut of **raw** tilted problem. -/
  max {t} (ht : 0 < t) (X z) :
    IsGreatest
      {x | S.ok x ∧ ∀ y, S.ok y → S.objective t X z y ≤ S.objective t X z x}
      ((S.P t X).ge z)
  hn : S.P 1 0 = (S.D none).hn2
  calls (z) :
    rawProfit S.ok (S.d none) z = callPayoff (S.P 1 0).law z
  /-- Coarsen to raw grids at no cost. -/
  cuts {X b} (hx : S.φ.SlopeLe X b) {n} (C : FlagChain L n) (hc : C.Samples X) :
    (∀ k, S.neat (C.cut k)) ∧
    C.chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2)
  /-- These grids give arbitrary approximation of regular flags. -/
  round (X : Score2 L) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ), StrictAnti s ∧ C.Samples X ∧ dist (C.point s) X < ε
  limit {u : ℕ → Score2 L} {X} (hu : Tendsto u atTop (𝓝 X))
      {b} (hb : ∀ n, S.φ.SlopeLe (u n) b) :
    S.φ.SlopeLe X b ∧ ∀ i, Tendsto (fun n => S.val i (u n)) atTop (𝓝 (S.val i X))
  grid_limit {m} {C : ℕ → FlagChain L m} (hc : ∀ n k, S.ok ((C n).cut k))
      {b : ℝ} (hb : 0 ≤ b)
      (energy : ∀ n, (C n).chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2))
      (B : FlagChain L m)
      (lim : ∀ k, Tendsto (fun n => rdist ((C n).cut k) (B.cut k)) atTop (𝓝 0)) :
    (∀ k, S.neat (B.cut k)) ∧ B.chainFuel S.ok (S.d none) ≤ ENNReal.ofReal (b^2) ∧
      ∀ i k, Tendsto (fun n => S.d i ((C n).cut k)) atTop (𝓝 (S.d i (B.cut k)))

end Desk

end OAI.NumberTheory.Langlands.BlochKato.S7
