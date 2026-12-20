module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Cone
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Unary
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.First.World
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Unary prices at a residual page in outer limit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Filter First Topology OAI.NumberTheory.RankCircuits C04.FA

variable {Ω : Type} {U : Ultrafilter Ω} {T : Ω → First} {w : ℝ}

/-- Arena on a residual system. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.First.World.arena {d} (X : World U T d w) (ρ : ℝ) : Arena X.L where
  w := w
  ρ := ρ
  base := ⊥
  digit q t := X.cone.lim fun n => (T n).pcut (d n) q t w
  cost := X.cost
  δ := X.delta

variable {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : ∀ n, Page (T n) E ι) (X : World U T (fun n => (p n).dim) w)

/-- Limit of packet cuts. -/
def root : Root E X.L where
  bare B := X.cone.lim fun n => (p n).packet w B univ
  bareC _ c B := X.cone.lim fun n => (p n).packet w B (colorsOver _ c)

/-- Limit of unary cone cuts. -/
def shoot (i : ι) : Shoot E X.L where
  cone P β B := X.cone.lim fun n => (p n).cone w i univ P β B
  coneC _ c P β B := X.cone.lim fun n => (p n).cone w i (colorsOver _ c) P β B

/-- Conditions for pricing: a single axis of fixed span, fixed density.
The coefficient field tends up the packet tower; price coefficient uniform. -/
structure Setup (U : Ultrafilter Ω) (p : ∀ n, Page (T n) E ι)
    (i : ι) (C ρ a : ℝ) : Prop where
  valid : ∀ᶠ n in U, (T n).Valid
  price : ∀ᶠ n in U, (T n).Price C
  sub (k) : ∀ᶠ n in U, E.packetField k ≤ (T n).K
  unram (q) : E.PGood q → ∀ᶠ n in U, Unram (T n).K q
  page : ∀ᶠ n in U, (p n).Valid
  span : ∀ᶠ n in U, (p n).span i = a
  rho : ∀ᶠ n in U, (p n).rho = ρ

/-- A tariff covering every valid world. -/
structure Covers (C : ℝ) (t : Tariff E) : Prop where
  valid : t.Valid
  costs {Ω : Type} {U : Ultrafilter Ω} {T : Ω → First} {w : ℝ}
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : ∀ n, Page (T n) E ι} (X : World U T (fun n => (p n).dim) w)
      {i ρ a} (h : Setup U p i C ρ a) :
    UnaryCosts t (X.arena ρ) a (root p X) (shoot p X i)

class CostsAPI : Prop where
  tariff (E : Curve) {C : ℝ} (hC : 0 < C) : ∃ t : Tariff E, Covers C t

end OAI.NumberTheory.BSD.RADCOM.Jet
