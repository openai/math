module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Recto
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Imprint

/-!
# Carrying the charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

universe u

open Workshop SatakeEq ArithmeticIntersections Arith FundamentalCurve

variable [HaveStabilizers]

theorem motion_match {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {B E : Base} [B.Valid] [E.Valid] (T : Tower B) [T.Valid]
    {ξ : Back T E} [(turn T ξ).Valid] {r : Reversal B.R E.R} {h : Bond r T ξ}
    (i : Imprint h) :
    motionPlacements T.K ι = motionPlacements (turn T ξ).K ι :=
  congrArg (fun f => { motionPlacements T.K ι with frobs := f })
    (placements_match ι T ξ i.fins_eq)

variable {s : Set Display.{u}}

theorem bonded_of
    (imp : ∀ {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}
      {T : Tower B} [T.Valid] {ξ : Back T E} [(turn T ξ).Valid]
      (h : Bond r T ξ), Imprint h)
    (c : DeterminantCharge s) :
    BondedCharge s := by
  intro B _ T _ E _ r ξ h F _ _ ι n hn π hp Φ hf
  have := h.valid
  rw [motion_match ι T (imp h)]
  exact c (turn T ξ) ι hn π hp hf

theorem recto_of [Base.HaveDual]
    (bond : ∀ {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R},
      B.Dual E r → ∀ (T : Tower B) [T.Valid], ∃ ξ, Bond r T ξ)
    (c : BondedCharge s) :
    DeterminantCharge (Recto s) := by
  intro B _ T _ F _ _ ι n hn π hp Φ hf
  obtain ⟨E, _, r, hr⟩ := Base.exists_dual B
  obtain ⟨ξ, h⟩ := bond hr T
  obtain ⟨h₁, h₂⟩ := c T h ι hn π hp hf
  refine ⟨h₁, fun {b} hb hl => ?_⟩
  obtain ⟨a, ha, hp', t, ⟨d, hs⟩, ht⟩ := h₂ hb hl
  refine ⟨a, ha, hp', t, ⟨d, ?_⟩, ht⟩
  exact ⟨_, hs, via T d.config a t h, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
