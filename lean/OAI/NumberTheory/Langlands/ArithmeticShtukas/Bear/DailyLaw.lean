module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Empire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Confetti
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Headline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Daily

/-! The daily confetti law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications Oasis Stereo Almanac Supply Cuisine Tide PIT Anchor UV _root_.Filter

class DailyLaw : Prop where
  daily
    {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
    {I : Type} {U : UFrame I} [U.CI]
    {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}
    {j : ℕ} {axis} {σ : Bay axis} {c : Chart R.plate x W j} {ρ : ℝ} :
    Gate D R g → x.Licensed D R.ask g → Tendsto W U.f atTop →
    CanCook R x g W → Side g axis → Ruby.Lane g j σ → 0 < ρ →
    (origin g ρ).Locked U j (venues x.T) → Chart.Valid R.tag g σ c →
    (origin g ρ).Daily (R.career x g W) x.T j σ (confetti (origin g ρ) c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
