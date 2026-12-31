module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sale.Operations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Layer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Cost

/-!
# Literal policy (narrow pricing) for the kit with pins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

namespace Sale

abbrev pins (S : Sale o s p N L) : Set Var :=
  S.page.osc.dom

variable (c : LocalScene p N) (S : Sale o c.s p N L)

/-- Optional restriction on labels, passive surroundings and residual stamp. -/
abbrev Selector (c : LocalScene p N) (L : Type) :=
  ∀ {M : Type} [Finite M], (M → L) → Probe c.D.data M → Stamp c.s p N M → Prop

def policy (W : Selector c L) : Policy c L where
  allows g bg H T :=
    ∃ (P : Page ..) (U : Stamp ..), P.Good ∧ (S.page.pull g).Sub P ∧ Extra o P.osc U ∧
      W g bg U ∧ H = P.kit c.frame ∧ T = (S.pin.pull g).pair U
  closed := by
    rintro _ _ _ _ H J _ hg - hs hj ⟨_, hp, e⟩ ⟨P, U, hP, hs', hu, hw, rfl, rfl⟩
    obtain ⟨Q, hQ, hsQ, rfl⟩ := Page.extension_of_program hP hs hj hp e
    exact ⟨Q, U, hQ, hs'.trans hsQ, hu.extend hs.osc hg.toValid hj.toValid, hw, rfl, rfl⟩

/-- Literal surroundings (any passive tensor test). -/
def literal : Policy c L :=
  S.policy c fun _ bg _ => ∃ b, bg = c.D.ofTrial b

lemma tests_policy (W) (d : Desk c L) :
    d.Tests (S.policy c W) S.pins (S.kit c.frame) ↔
    Pins S.pins d.e ∧ (S.policy c W).allows d.g d.bg d.H d.T := by
  refine ⟨fun h => ⟨h.pins, h.allows⟩, fun ⟨hp, ha⟩ => ?_⟩
  obtain ⟨P, U, hP, hs, hu, hw, e, e'⟩ := ha
  have hs' := hs.kit c.frame
  rw [Page.kit_pull] at hs'
  exact
    { pins := hp
      allows := ⟨_, _, hP, hs, hu, hw, e, e'⟩
      good := by rw [e]; exact hP.kit _
      legal := by
        rw [e, e']
        exact ((extra_pin (hP.kit _) hs').pair hu).legal
      sub := by
        have fix : (S.kit c.frame).Fixes d.e := hp
        rw [Desk.image, fix.rename_eq (S.kit_good _), e]
        exact hs' }

end Sale

variable {c : LocalScene p N} {S : Sale o c.s p N L} [Finite L]
variable {z x : Probe c.D.data L} {r : ℝ}

lemma compares_iff_tests :
    Compares c S z x r ↔
    ∀ d : Desk c L, d.Tests (S.literal c) S.pins (S.kit c.frame) →
      d.payment z ≤ d.payment x + r := by
  rw [compares_iff]
  constructor
  · intro h d hd
    obtain ⟨P, U, hP, hs, hu, ⟨b, hb⟩, e, e'⟩ := hd.allows
    simp only [Desk.payment, Desk.base, hb, e, e']
    exact h d.g P hP hs U hu b
  · intro h M _ g P hP hs U hu b
    let d : Desk c L :=
      { M := M
        g := g
        e := .refl _
        bg := c.D.ofTrial b
        H := P.kit c.frame
        T := (S.pin.pull g).pair U }
    exact h d ((S.tests_policy c _ d).mpr
      ⟨fun _ _ => rfl, _, _, hP, hs, hu, ⟨_, rfl⟩, rfl, rfl⟩)

theorem absorbs_iff_fund :
    Absorbs c S z r ↔
    Fund (S.literal c) S.pins (S.kit c.frame) z r := by
  simp only [Absorbs, compares_iff_tests, Fund, Desk.payment, Probe.pull_one, mul_one]

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
