module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Policy

/-!
# Finite test price (for proper narrow worlds)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

variable {c : LocalScene p N} {S : Sale o c.s p N L} [Finite L]
variable [Process] [Helpers]

lemma Carries.finite_test {x : State c.D.data L} {ε : ℝ}
    (h : Carries c S x ε) (l : L) :
    ∃ d : Desk c L, d.Tests (S.literal c) S.pins (S.kit c.frame) ∧
      (∀ k, d.g k = l) ∧ ∃ b : ℝ, d.base.price = b := by
  let g : Unit → L := fun _ => l
  let d : Desk c L :=
    { M := Unit
      g := g
      e := .refl _
      bg := 1
      H := (S.kit c.frame).pull g
      T := (S.pin.pull g).pair .one }
  refine ⟨d, (S.tests_policy c _ d).mpr
    ⟨fun _ _ => rfl, _, _, S.good.pull _, .refl, Extra.one, ⟨_, c.D.ofTrial_one.symm⟩,
      (Page.kit_pull _ _ _).symm, rfl⟩, (fun _ => rfl), ?_⟩
  have e : (landed c S).point l = d.base.price + S.norm := by
    rw [landed, Probe.point_shift, Probe.point_eq,
      ← bill_pull (S.kit_good _) (S.legal _) g]
    simp only [Desk.base, total, d, one_mul]
    rw [bill_same ((S.kit_good _).pull g)
        (((S.extra.pull g).pair Extra.one).legal) (.pair_one _)]
  refine ⟨_, (EReal.coe_toReal ?_ ?_).symm⟩
  · intro he
    have := Probe.point_mono h.upper l
    rw [e, he, Probe.point_shift, x.point] at this
    simp at this
  · intro he
    have := Probe.point_mono h.lower l
    rw [x.point, Probe.point_shift, e, he] at this
    simp at this

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
