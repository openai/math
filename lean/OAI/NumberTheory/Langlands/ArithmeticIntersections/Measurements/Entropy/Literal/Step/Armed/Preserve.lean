module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.AtSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Marks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Bundle.Page
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Retime

/-!
# Preservation of marks in promotion at every resolution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

namespace Step.Armed
open Postflight

variable {I J : Type} [Fintype I] [Fintype J]
variable {u : I → Bundle V} {s : Step u} {t : J → Lot} {k : ℝ}
variable (p : s.Armed t k)

/-- The focus at the ticket's original site in the mixed raster. -/
def before (j : J) : Raster V s.L :=
  focus p.A (p.castMember j).b.clock

lemma specializes (j g) (x) :
    Retains (p.before j) (booth g ∘ p.before j) id x := by
  intro q A a X _ z r c _ _ _ _ h d ε he
  filter_upwards [h d ε he] with σ hs i hi
  exact hs (i.1,i.2.1,g) hi

/-- The page centered at an advanced flag (chosen slot assignment)
reflects a specialization of the earlier mixed raster: on the same scales
it contains the earlier one shifted by a fresh amount. -/
lemma reflects_slot (j g) :
    Mirrors (booth g ∘ p.before j) ((p.representative j).bundle.page (p.ρ g)) id := by
  intro Q hQ
  let b := (p.castMember j).b
  let shift (t : ℝ) := -(b.pole.sign * t)
  let u (σ : Scale) := (booth g (p.A σ 0)).vert (-b.clock.read σ)
  have k : ∀ᶠ σ in through, Q (shift (σ p.n)) (u σ) := by
    refine (Scale.eventually_fresh p.n (P := fun σ t => Q (shift t) (u σ)) ?_).mpr ?_
    · intro σ τ e
      dsimp only [u,b]
      rw [p.fresh.uses e, p.fresh.clock j e]
    · exact .of_forall fun t => hQ (shift t)
  filter_upwards [k] with σ hk
  refine ⟨_,_,hk,?_⟩
  rw [pad_pull_id]
  change (u σ).vert _ ≤ (p.promote.file.pad _ _).vert (-(p.flag j).y _)
  rw [p.pad_slot, booth_fan, p.flag_slot]
  have e : -b.clock.read σ + shift (σ p.n) = -(p.castMember j).b.time σ (σ p.n) :=
    (neg_add _ _).symm
  unfold u
  rw [Pad.vert_vert, e]
  exact Pad.vert_mono le_sup_left _

/-- Every resolution has one of these same order types. -/
lemma reflects_page (j) {r} (hr : s.frame.Realizes r) :
    ∃ g, Mirrors (booth g ∘ p.before j) ((p.representative j).bundle.page r) id := by
  obtain ⟨g,order⟩ := p.complete r hr
  refine ⟨g, ?_⟩
  intro Q hQ
  exact (retime_slots order
    (fun σ => ∃ d u, Q d u ∧ (u.pull id).vert d ≤ (p.representative j).bundle.centered σ)).mp
    (p.reflects_slot j g Q hQ)

lemma preserves [SaveAPI] (j) {r} (hr : s.frame.Realizes r) :
    (t j).Marks ((p.representative j).bundle.page r) (p.y j) := by
  let b := (p.representative j).bundle
  have held : ∀ᶠ σ in through, axis (info (p.y j)) 0 ≤ b.page r σ :=
    .of_forall (b.page_axis r)
  obtain ⟨g,m⟩ := p.reflects_page j hr
  have along : Retains (booth g ∘ p.before j) (b.page r) id (info (p.y j)) := m.retains held
  have chain : Retains (p.before j) (b.page r) id (info (p.y j)) := by
    intro _ _ _ _ _ _ _ _ hx hv hn hc sat
    exact along hx hv hn hc (p.specializes j g _ hx hv hn hc sat)
  exact chain.marks Function.surjective_id (p.marks j)
    (fun w => w.free_of_eventually held)

end Step.Armed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
