module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Earth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Disarmed

/-!
# The pin challenge from a revue at the packed core
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Mountain Emission Lite Podium PinBroker

namespace Preamble

variable {α : Preamble W}
variable {E : Estate W.street} {c : Multiplier}
variable {p : J → Aero.Pole g W.T.K} {ws : Routes p α.pole I}
variable {Δ : Type} {A : UFrame Δ}

abbrev Finale (α : Preamble W) (E : Estate W.street) (c : Multiplier)
    (U : UFrame I) (V : UFrame J) {p : J → Aero.Pole g W.T.K}
    (ws : Routes p α.pole I) (A : UFrame Δ) : Prop :=
  Repertoire W E α.b c U V ws A (core W.routes) (squeeze_top W.routes).symm

local notation "L" => α.lane U V A p ws

lemma Finale.polar
    (h : α.Finale E c U V ws A)
    (t : Tripod (L).toHop) :
    Erupts t.link α.b.face (TableWage (D := W.street) (o := .direct) E α.b c U V ws A) := by
  intro wh
  obtain ⟨Λ, _, g, prize, ⟨_, runways⟩, z, _, hz, flame⟩ := h.refrain t.depart t.arrive
  obtain ⟨R, _⟩ := runways _ _ wh
  exact ⟨g, Λ, ‹_›, prize, ⟨z, hz⟩, R, flame R⟩

/-- At each lane a row paycheck matching Lite's tariff;
a tripod rules out pin eruption on its slow bill. -/
def Blockade (α : Preamble W) (E : Estate W.street) (c : Multiplier)
    (z : g.setup.Space) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : Telemetry.Lane α U V), b.OK → ∀ (r : b.Layout), b.Valid r →
      ∃ x : b.Workers false, b.Fair E c z x ∧
      ∃ t : Tripod b.toHop, ¬ Erupts t.link α.b.face ((b.voyage r).bill x eraNative z)

variable [BareLaw] [Lab.BookLaw] [Theme.GrowLaw] [CableKit] [StandardLaw]

lemma Blockade.stops {z}
    (years : W.Executed) (h : α.Blockade E c z) :
    ¬ Revue W E α.b c α.pole (core W.routes) (squeeze_top W.routes).symm := by
  rintro ⟨I, U, p, ws, Δ, A, f⟩
  have ok := tour_ok years f
  obtain ⟨r, hr⟩ := ok.layout
  obtain ⟨x, hx, t, ht⟩ := h _ ok r hr
  exact ht ((paid years f ok hr hx) ▸ Finale.polar f t)

/-- Test the challenge. All inputs (including prizes and the blockade)
are to be obtained independently of any assumption of silence. -/
lemma Blockade.audible
    [W.B.Valid] [W.T.Valid] [WinningPolicy W.T.K] [HasDonors g W.T.K]
    [RevueLaw]
    {z}
    (years : W.Executed) (h : α.Blockade E c z)
    (summer : Summer E)
    (fare : UniformFare (D := W.street) (o := .direct) E α.b)
    (plays : E.Plays)
    (prize : PrizeSensors (D := W.street) (o := .direct) E α.pole α.b c) :
    E.Audible := by
  by_contra hush
  exact h.stops years
    (RevueLaw.opens years summer fare plays hush α.short prize (bank_core W.routes)
      (squeeze_top W.routes).symm)

end Preamble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

