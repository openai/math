module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.RainIntegralPatter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
# Step extension in pairing calculation

MS5 L1611ff. The *hypothesis* is an exchange
formula to be supplied by Windrow on plaque donors with the
Y-side trace computed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace ArithmeticShtukas.Config

open LatticeModifications _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  (g : Config F) [HaveLocale]

local notation "H" => Offset g.n F
local notation "ν" => Offset.Haar g.n F g.setup.b

theorem rain (l : g.setup.Scope p)
    {B : Basic F g.n g.b} {Ω : Jordan ν}
    (h : B.SymmetricPatch Ω)
    (L : l.weightsUnram →L[ℂ] ℂ)
    (w : H → H) (hw : w = id ∨ w = (·⁻¹))
    (κ₁ κ₂ c : ℂ) (scale : κ₁ * κ₂ = c * g.rainFactor)
    (exchange : ∀ s : g.setup.FanMap,
      L (s.chip l) = κ₁ * ∫ u in (Ω : Set H), κ₂ * s.patter B.Φ (w u) ∂ν) :
    L ⟨B.mate.weight l, (l.mem_weightsUnram _).mpr (B.mate.fixed_weight l)⟩ =
      c * g.crc B Ω := by
  let := l.action
  have : (Offset.Haar g.n F (MGL.levelK g.n F g.b)).IsMulRightInvariant :=
    l.geometry_OK.isMulRightInvariant
  let T : l.weightsUnram →L[ℂ] ℂ :=
    ((l.corr Ω).flip (B.weight l)).comp l.weightsUnram.subtypeL
  have e : L = (κ₁ * κ₂) • T := by
    apply l.ext_chip
    intro s
    rw [exchange, integral_const_mul, ← mul_assoc]
    have a : (∫ u in (Ω : Set H), s.patter B.Φ (w u) ∂ν) =
        ∫ u in (Ω : Set H), s.patter B.Φ u ∂ν := by
      rcases hw with rfl|rfl
      · rfl
      · exact h.integral_inv _
    erw [a,s.patter_eq_reading l]
    exact congrArg ((κ₁ * κ₂) * ·) (l.geometry_OK.integral_reading Ω _ _)
  rw [e,scale]
  change (c * g.rainFactor) * l.corr Ω (B.mate.weight l) (B.weight l) = _
  erw [mul_assoc,B.corr_weight l Ω]
  rfl

end ArithmeticShtukas.Config

end OAI.NumberTheory.Langlands
