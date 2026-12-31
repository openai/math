module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Circular
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Lot.GazetteSale

/-!
# Printing a circular
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open Supply Stereo Cuisine Tide PIT Anchor Oasis

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable (o : Outpost B) {l : S.Scope o.p} {a : S.QuakeShape} {s : Script}
variable (D : Daylight S) (ask : Terrain l (fun _ => a) → s.Request)
variable (g : Oasis.Dial l a) (ρ : ℝ) (fc : Col → S.clock.Color) (z : S.Timbre o.p)

open Almanac _root_.Filter

lemma circular_good {good : ∀ o : Outpost B, S.Scope o.p → Prop}
    (vera : Vera o l) (plays : Playhouse S B good) (ok : good o l)
    (p : Pavilion D o ask g) (hr : 0 < ρ) (shine : g.n.nest.Shines z) :
    Blueprint.Good (origin g ρ) (level g) (circular o D ask g ρ fc z) := by
  intro x y ε _ _ he
  by_cases h : ∃ t, g.Open D t ∧ (∀ c ∈ g.pair.face, t.colors c = fc c) ∧
    g.pair.face.White (x+y) ∧ 0 ≤ g.price t (x+y) ∧ g.High (x+y)
  swap
  · refine Eventually.of_forall fun Ω =>
      ⟨∅, by simp, 1, zero_lt_one, by simp, zero_lt_one, ?_⟩
    intro I U X lic hc _ hw hp k hk e
    exact (h ⟨X.t, lic.pass.approval.toOpen, hc, hw, hp, e ▸ hk.2⟩).elim
  obtain ⟨t, ht, hc, hw, hp, hx⟩ := h
  obtain ⟨m, hm⟩ := p.uniform ht hw hx hr
  let r : Origin.Lot (o := o) (origin g ρ) g.pair.x g.pair.y := ⟨_, m⟩
  filter_upwards [r.advertise vera plays ok hr hp shine he] with Ω h
  obtain ⟨L, d, h⟩ := h
  refine ⟨L, h.offers, d, h.pos, h.offers, h.pos, ?_⟩
  intro I U X lic hc' sync _ _ k hk e
  exact ⟨r, (price_eq g t fc hc _).trans (price_eq g X.t fc hc' _).symm,
    hm lic (fun c i => (hc' c i).trans (hc c i).symm) sync k hk e, h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
