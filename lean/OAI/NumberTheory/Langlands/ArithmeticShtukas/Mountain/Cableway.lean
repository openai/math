module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level

/-!
# Charter for a sample cableway

Replay and activation costs are paid separately. Here we only
set out the raw sample requirements, and the target law making
this an authorized landing.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter
open Cuisine Cache Sweep Probe

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
variable [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
variable {t : Twin} {m : S.Records}

/-- Yearly fees specialize with the widths. -/
def Fees (π : (W.bind R).Reindex U) (F : Face) (Q : Qty → Prop)
    (r : Recipe U (x.lamp m) Z)
    (d : ∀ i, Recipe (R i) (Tide.rowLamp π x m i) Z) : Prop :=
  ∃ e, ∃ f : L → Qty → Z → ℝ, r.Good (m.station U F) Q e ∧
    (∀ᶠ i in W.f, (d i).Good (Tide.rowStation π F m i) Q (f i)) ∧
    ∀ q qs, Tide.Both W Q q qs → Approaches W F qs q →
      ∀ z, Tendsto (fun i => f i (qs i) z) W.f (nhds (e q z))


structure Thermo.Cableway (o : Thermo t) (π : (W.bind R).Reindex U)
    (p : x.Buttons) (s : ℕ → ℕ) (g : Grant Z x U m)
    (q : ∀ i, Grant Z (x.pull (π.piece i)) (R i) (m.pull (π.piece i))) (τ : Task Z) : Prop where
  src : o.Charter p s g τ
  rows : ∀ᶠ i in W.f, o.Charter (p.pull (π.piece i)) s (q i) τ
  rate : Tendsto (fun i => (q i).rate) W.f (nhds g.rate)
  cross : Tide.SampleCross π x t.face m (Tide.Both W (o.strait τ.a).Wide)
    g.recipe (fun i => (q i).recipe)
  fees : Fees π t.face (o.strait τ.a).Wide g.recipe (fun i => (q i).recipe)

class CablewayLaw : Prop where
  land [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw] [PricingAPI]
    {π : (W.bind R).Reindex U} {c : Crew K S}
    {t : Twin} {o : Thermo t} {m : S.Records} {g} {q} {τ : Task Z} {s} :
    o.Cableway π c.p s g q τ → W.CI → Function.Bijective π →
    o.Landing s (.scan c π m) g q τ

alias Thermo.Cableway.land := CablewayLaw.land

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
