module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Suite
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Laws

/-!
# Unary proximal dictionary

Relative to the binary proximal theorem. Whole = whole score cone,
cell = on any interval with regular endpoints retained. Unary sits
in the binary as the sector retained at every threshold. Use binary
calls and energy to represent unary ones; the optima and the fuel
norms are unchanged (including for raw degree).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Probability.Langlands

open Filter Topology S7
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L]

/-- Retain at each cut. -/
def sector (p : L → Prop) (X : Score2 L) :=
  ∀ t, p (X.ge t)

variable [CutOK L]

/-- Slope bound internal to retained sector. -/
def RiseBound (p : L → Prop) (φ : Concave (Score2 L)) (X : Score2 L) (b : ℝ) :=
  X ∈ φ.dom ∧ 0 ≤ b ∧ ∀ Y, sector p Y → Y ∈ φ.dom → φ Y ≤ φ X + b * dist Y X

/-- Reading S7 inside a sector. The kept axis `i` has exactly
the mixed raw values and relaxed values (on that sector). -/
structure SectorBase (S : Desk L) (p : L → Prop) (i : Bool) : Prop where
  bot : p ⊥
  top : p ⊤
  closed : letI := Ranked.metricSpace L; IsClosed {x | p x}

  /-- Unary raw direction is the same `none` (unit weights).
  The other bill there vanishes. -/
  fee (x) (hx : p x) (gx : S.ok x) :
    S.d none x = S.d i x ∧ S.d (!i) x = 0
  /-- A mixed optimum is still available in the restricted
  problem, so call energies there give the same grid norms. -/
  calls {x y} (h : x ≤ y) (hx : p x) (hy : p y)
      (gx : S.ok x) (gy : S.ok y) (t : ℝ) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ p z ∧ S.ok z ∧ ∀ w, x ≤ w → w ≤ y → S.ok w →
      S.d none w - t * rk w ≤ S.d none z - t * rk z

  /-- Sector dynamics and characterization. In particular `(S.P t X)`
  retained at every level (`prox`), so the global largest maximizing
  cuts for tilted objective from `Desk.Notice.max` are still available. -/
  kernel : KernelEffects (sector p) (S.val i) (S.val (!i)) S.φ

structure Angle (S : Desk L) (p : L → Prop) (i : Bool) : Prop
    extends SectorBase S p i where
  grid {n} (C : FlagChain L n) (hc : ∀ k, S.ok (C.cut k))
    (hp : ∀ k, p (C.cut k)) :
    C.chainFuel (fun x => p x ∧ S.ok x) (S.d none) = C.chainFuel S.ok (S.d none)

  sector_closed : IsClosed {X | sector p X}
  cuts {X} (hx : sector p X) {n} (C : FlagChain L n) (hs : C.Samples X) (k) : p (C.cut k)
  point {n} (C : FlagChain L n) (hc : ∀ k, p (C.cut k)) {s} (hs : Antitone s) :
    sector p (C.point s)
  prox {X} (hx : sector p X) {t} (ht : 0 < t) : sector p (S.P t X)
  slope {X} (hx : sector p X) (b) :
    S.φ.SlopeLe X b ↔ RiseBound p S.φ X b
  axis {X} (hx : sector p X) (b) :
    S.φ.SlopeLe X b ↔ (S.val i).SlopeLe X b
  /-- Even restricting tests, `φ` still implements relaxation. -/
  close {X} (hx : sector p X) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, sector p Y ∧ Test S.neat Y ∧ dist Y X < ε ∧
      (X ∈ S.φ.dom → S.φ X ≤ wage (S.d none) Y + ε)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} (F : Fam B.D) (i : Bool)

/-- Unary winning tests on **any** finite-degree interval. Mixed raw
calls, pure calls and thin restricted calls therefore coincide:
see also the intercept and section interpretation in `UnaryLaws`. -/
structure Note (M : F.Model) {x y : F.Generic} (h : x ≤ y) : Prop where
  integrable : ((M.axis i).slice' h).hn.L1
  mean : ((M.axis i).slice' h).hn.mean = M.chargesOn x y i
  profit (t) :
    let d := (M.axis i).slice' h
    d.profit t = callPayoff d.hn.law t ∧
      F.ClearCut i (d.hn.ge t).val ∧
      d.profit t = M.chargesOn x (d.hn.ge t).val i - t * (rk (d.hn.ge t).val - rk x)
  upper {z} (a : x ≤ z) (b : z ≤ y) (hz : F.Good z) (t) :
    M.chargesOn x z i - t * (rk z - rk x) ≤ ((M.axis i).slice' h).profit t ∧
      M.chargesOn x z (!i) ≤ 0

structure Peel : Prop where
  good (x) : F.ClearCut i x ↔ F.Thin i x ∧ F.Good x
  other (M : F.Model) (hm : M.OneDim i) {x} (hx : F.ClearCut i x) : M.charge (!i) x = 0
  note (M : F.Model) (hm : M.OneDim i) {x y} (h : x ≤ y)
    (hx : F.ClearCut i x) (hy : F.ClearCut i y) :
    Note F i M h
  wholeAngle (M : F.Model) (hm : M.OneDim i) : Angle (whole M 1 1) (F.Thin i) i
  cellAngle (M : F.Model) (hm : M.OneDim i) {x y} (c : F.Cell x y)
    (hx : F.Thin i x) (hy : F.Thin i y) :
    Angle (window M 1 1 c.le) (fun z => F.Thin i z.val) i

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
