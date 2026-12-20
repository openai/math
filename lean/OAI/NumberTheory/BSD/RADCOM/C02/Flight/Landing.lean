module

public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Device
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Push
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.RankCircuits.Aero.Inner

/-!
# Landing interface

Compatibility of prices at normalized and physical scales,
via innermost (trim) limit for scored Flights.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits ScoreSector OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.Transcendence.Tensor Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

/-- Trimming compatibility. -/
def Flight.Lands {K S : Type} [Field K] {C : Tariff K}
    (P : Price Site C) (f : Plane → S) (d : ℝ)
    {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) : Prop :=
  ∀ D : Flight Plane K,
    Tendsto (fun k => embedBot (D.quote P k) * (d : EReal)) atTop
      (𝓝 ((D.push f d).device.price Q))

namespace TPM

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Deck E}
variable {K : Type} [Field K] {B : Primer D K}
variable {v : FinPlace K} {t : ℕ+}

/-- Normalized tariff at physical scale d. -/
abbrev ticketTariff (v : FinPlace K) (t : ℕ+) {d : ℝ} (hd : 0 < d) : Tariff (Cp v.1) :=
  ((Config.Flavor.fin v).tariff t).inUnits hd

abbrev Panel.airPrice (p : Panel B (.fin v) t) :=
  (Aero.Inner.fin v.2).price p.state

/-- Landing laws at every isometric placement in the base apartment. -/
structure Panel.Landing (p : Panel B (.fin v) t)
    {d : ℝ} {hd : 0 < d} (P : Price Site (ticketTariff v t hd)) : Prop where
  rests (j : Site → FloorSpace E) (hj : Isometry j)
    {X : Type} [Finite X] (L : Layout Site X) (T : X → Cp v.1) :
    P.real L T * d = p.price.real (L.map (fun x => D.a.site (j (d • x)))) T
  lands (j : Plane → FloorSpace E) (hj : Isometry j) :
    Flight.Lands P (fun x => D.a.site (j (d • x))) d p.airPrice

/-- Existence target. -/
def LandingTheorem : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    2 ≤ Module.finrank ℝ E →
    ∀ {D : Deck E} {K : Type} [Field K] {B : Primer D K}
      {v : FinPlace K} {t : ℕ+} (p : Panel B (.fin v) t) {d : ℝ} (hd : 0 < d),
      ∃ P : Price Site (ticketTariff v t hd), p.Landing P

end TPM
end OAI.NumberTheory.BSD.RADCOM
