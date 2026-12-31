module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon.PontoonDeck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pogo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Antenna
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole.OnAir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Antenna.Receivers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Watercolor

/-! # Waves after spin -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG UpperHalfPlane
namespace Auric.Inertial

variable {x : Auric K S A U} {t : ℚ} {w d : Width}

namespace Pontoon

variable {X : x.Inertial} (c : X.Pontoon w t)

open Sweep Probe
variable [U.CI] [MintLaw] [RoofLaw] [PricingAPI]

lemma wave [FundingAPI] {n : ℕ} (a : X.Antenna n)
    {F : (X.davit w).Act ⥤ (X.davit w).Act} {r z} (h : Whirl F (X.ribbon w r) z)
    (u : ℚ) (pos : t < u) :
    c.dvt.Q.Sends c.dvt.Q ((c.L ⋙ F) ⋙ a.Γ w u) 0 := by
  obtain ⟨_, coarse⟩ := a.paid w u I
  let g := a.rx w u
  refine seed_color c.cabin.exact c.thin g.probe.exact h.swings coarse
    (DMap.shows_one.mp (cmp_shows _ _ _)) ⟨g.compare.symm⟩ ?_
  intro b
  obtain ⟨deck⟩ := c.f.deck
  let i := (a.tap w u).mapIso
    ((X.ribbon w r).h.mapIso (c.hatch b) ≪≫ (DMap.hMk _).app _ ≪≫ deck.iso (c.pack b) r)
  have k := a.pure w u (Hedge.loaded (c.pack b) r)
    (a.toPole.live X.pos w pos _ (c.pack_post b).1)
  let P := dPrice U (line A) w
  exact ⟨fun _ l => P.high_iso (k.1 l) i.symm, P.low_iso k.2 i.symm⟩
