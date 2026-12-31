module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-!
# Year Epic buyer and seller

At an Actual-D twin year, generate a pair of unit carriers fitting
a prescribed horizontal step on D. Also one fresh supply unit.
Only the buyer has to pay; only pays the discrepancy in high cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
open Filter LatticeModifications PIT Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] (q : Fleet) (w : Height)

/-- Actual width lamp knobs. -/
structure Buoy where
  τ : AT (AF.id (q.A.socket w).H.C) (AF.id (q.A.socket w).H.C)
  factor : ℝ
  pos : 0 < factor

abbrev Money (g : PIT.Grade) :=
  ∀ i, Coin q.A.B ((q.gearA i).v g)

abbrev DFee (g : PIT.Grade) := q.DCar g (tUnit _) (tUnit _)
abbrev EFee (g : PIT.Grade) := q.ECar w g (tUnit _) (tUnit _)

def banknote {g} (u : q.Money g) : q.ACar g (tUnit _) (tUnit _) :=
  fun i => .mk (u i ≫ₐ q.A.B.F.map (tLUnit _).inv)

variable {q w}

abbrev Buoy.lamp (p : q.Buoy w) : Lamp q.A.B where
  H := _
  eye := q.A.eye w
  τ := p.τ
  factor := p.factor
  pos := p.pos

def Buoy.affords (p : q.Buoy w) {g} (u : q.Money g) (d : ℝ) : Prop :=
  ∀ c, d < c → ∀ᶠ i in q.U.f, ∃ (X E : q.NA) (t : Mor X ((q.gearA i).v g ⊗ₒ E)),
    TurnedVia (u i) t ∧ p.lamp.unit * p.lamp.cost.deficit t ≤ c

def Buoy.ask (p : q.Buoy w) (U V : PIT.Grade) : ℝ :=
  p.factor * (gap (q.hiA w (tUnit _) U) (q.hiD w (tUnit _) U)
    + gap (q.hiD w (tUnit _) V) (q.hiA w (tUnit _) V))

variable (q w) in
def Trades : Prop :=
  ∀ (p : q.Buoy w), Furnished p.lamp →
  ∀ (r : q.I → q.a.S.Region), q.d.S.Bank (q.U.cls r) →
  ∀ T U g V (step : U + g = V) (f : q.DFee g),
  (q.ink w).Legal f → q.D.B.s.Supports (q.U.cls r) f.arr →
    ∃ (e : q.Money T) (u : q.Money U) (v : q.Money V),
      p.affords e 0 ∧ p.affords u (p.ask U V) ∧
      (∀ᶠ i in q.U.f,
        q.A.B.s.Supports (r i) (e i) ∧
        q.A.B.s.Supports (r i) (u i) ∧
        q.A.B.s.Supports (r i) (v i)) ∧
      ∃ β ε a b,
        q.LiftD w f β ∧
        q.LiftA w (q.banknote e) ε ∧
        q.LiftA w (q.banknote u) a ∧
        q.LiftA w (q.banknote v) b ∧
        β.thenTo ε rfl = ε.thenTo β (add_comm ..) ∧
        a.thenTo β step = b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
