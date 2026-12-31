module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Value
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.SlotPrice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode

/-!
# Weather budget of a vertical donor

We activate only primary appointments; the same low
rate works even through width extensions. Keep the tune syntax separate
from the budget condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections

open FundamentalCurve LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (e : Gear g) (b : Spark g) (W : Pallas g) (D : Daylight g.setup)
  {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
  (ι : Bool)

open Regional

namespace Gear

/-- Budget condition, including readiness. -/
structure Pays : Prop extends e.Ready b where
  spun : (g.slotNest (W.scope d hd)).Spun
  horizon :
    D.horizon (cradle g (W.scope d hd)).ref e.D.K e.D.σ ≤ e.t.g

abbrev tune : Choreo.Tune (W.scope d hd) (g.slot (W.scope d hd)) :=
  ⟨xy b ι, (beam (side b ι)).hub, (beam (side b (!ι))).hub,
    cradle g _, speed b, e.D, e.t, e.t.g⟩

lemma price_charge (a : ℚ) :
    ((e.tune b W hd ι).dial a).price (still b (W.scope d hd)) = charge b ι a := by
  funext q
  rw [Choreo.Tune.price_eq_fee]
  rfl

/-- Can afford all nominated donors at once. -/
theorem equip {ι : Type*} [Finite ι] (p : ι → Donor W.T.K)
    (hp : ∀ i, (p i).p ∉ g.S₀)
    (spin : ∀ i, (g.slotNest (W.scope (p i) (hp i))).Spun) (hb : b.Short) :
    ∃ e : Gear g, e.Ready b ∧ ∀ i, e.Pays b W D (hp i) := by
  obtain ⟨e,r,h⟩ := Gear.after b hb fun d i =>
    D.horizon (cradle g (W.scope (p i) (hp i))).ref d.K d.σ
  exact ⟨e,r,fun i => ⟨r,spin i,h i⟩⟩

end Gear

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)

open Rush

variable {I J : Type} {U : UFrame I} {V : UFrame J}
    {p : Nat.Primes} (l : g.setup.Scope p) {s : Stage g.d.N}

abbrev episode (y : s.Packet) (r : U.Branch V)
    (k : J → s.Packet → ℤ) (z : J → Cyc.Pt p) (w : J → ℝ) :
    Choreo.Episode l (g.slot l) V :=
  ⟨fork r ⊤, b.union, program b l y k z, still b l, w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
