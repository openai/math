module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Step.Armed.Promote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Step.Armed.Preserve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Postflight.FreeTick

/-!
# Promoted representatives qualify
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

private lemma loss_booth_zero {L : Type} [Finite L] (a : Pad V L) (q) :
    (booth 0 a).loss q = a.loss q := rfl

private lemma rate_booth_zero {L : Type} [Finite L] (a : Pad V L) :
    (booth 0 a).rate = a.rate := rfl

variable {I J : Type} [Fintype I] [Fintype J]
variable {u : I → Bundle V} {s : Step u} {t : J → Lot} {k : ℝ}
variable (p : s.Armed t k)
variable (edge : p.promote.file.Edged)
include edge

/-- Admissible budgets still cover the Φ of the actual recipe. -/
lemma bound : p.promote.file.phi ≤ k := by
  obtain ⟨d,H,cap,h⟩ := p.badge
  rw [File.phi,p.cap_promote]
  refine (sub_le_sub cap (le_refl _)).trans (p.fresh.paid h _ edge.summable ?_)
  intro q
  refine (edge.deficit_tends q (p.real 0)).congr ?_
  intro σ
  dsimp only
  rw [p.pad_slot]
  exact loss_booth_zero _ _

/-- Cold response with all other records in place. -/
lemma ready (j : J) (rigid : Bool) :
    (p.representative j).bundle.Ready rigid (t j).o (t j).energy := by
  refine ⟨edge.response_of_one (p.representative j).mem rfl rfl (p.real 0) ?_,
    p.back j rigid⟩
  intro d
  refine (p.fresh.response j d).congr ?_
  intro σ
  symm
  change (p.promote.file.q.moved (p.flag j) _ (d * (p.castMember j).b.pole.sign)).rate
    - _ = _
  rw [p.moved_slot,p.pad_slot]
  exact congrArg₂ (· - ·) (rate_booth_zero _) (rate_booth_zero _)

lemma arrives [SaveAPI] (rigid : Bool) :
    p.promote.Represents rigid t k :=
  ⟨p.bound edge,p.representative,p.roster,fun j => p.ready edge j rigid,
    fun j => ⟨p.y j,rfl,fun _ hr => p.preserves j hr⟩⟩

end Step.Armed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
