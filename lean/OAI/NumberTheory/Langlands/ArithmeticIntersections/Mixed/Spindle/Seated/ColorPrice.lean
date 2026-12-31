module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.ColorCarrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Cell pricing via structure
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated

open MeasureTheory.Langlands

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r
local notation "col" => s.color A.P r

variable (h : s.Seated A S r) (hf : F ∈ S)
include h hf

variable (raw : ∀ (B : Box 0.54) (Z : Set F.G) {w}, B.mass < w →
  (↑(-B.quote F Z r w) : EReal) ≤ (s.X w).d (s.slot w F (bar B Z)))
include raw

lemma strict (Z : Set F.G) (hw : B.mass < w) :
    (↑(-B.quote F Z r w) : EReal) ≤ ((t).S B w).d ((col F).cell B w Z) := by
  rw [← Bundle.d_push _ _ (h.tape.ev_sat hw)]
  have := raw B Z hw
  rw [← h.cell_ev hf Z (B.mass_pos.le.trans hw.le)] at this
  exact this

lemma rational (B : Box 0.54) (w) (Z : Set F.G) :
    ((t).S B w).Rational ((col F).cell B w Z) := by
  obtain ⟨v,m,k⟩ := exists_gt (max B.mass w) |>.imp fun _ => max_lt_iff.mp
  rw [← h.rad hf Z default k.le]
  exact (Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le
    (h.strict hf raw Z m)).ne').push _ _

lemma color_valid [StructureAPI] : (col F).Valid := by
  refine ⟨fun _ _ => h.union hf, fun _ _ => h.rank hf,
    h.rational hf raw, fun _ => h.res hf,
    fun p _ _ _ Z le => (h.rad hf Z p le).le, ?_⟩
  intro D x Z
  have run := h.tape.structured.runs_uniform D
    (fun I w => (col F).cell _ w Z) (r * (haarProb F.G).real Z)
    (fun _ _ => h.invariant hf Z _)
    (fun _ _ w => h.rational hf raw _ w Z)
    (fun I _ => by
      rw [h.rank hf Z, h.tape.rankS, mul_right_comm]; rfl)
    (fun _ le => h.res hf Z ⟨le, le_rfl⟩)
  obtain ⟨v,hv⟩ := exists_gt D.mass
  have b := h.strict hf raw Z hv
  let f w := (((t).S D w).d ((col F).cell D w Z)).toReal
  have bd : -D.quote F Z r v ≤ f v := by
    unfold f
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
      (Bundle.d_ne_top _ _) (Bundle.d_ne_bot.mpr (h.rational hf raw D v Z))]
    exact b
  have e : f x - f v = _ := run.diff x v
  change -f x ≤ D.quote F Z r x
  unfold Box.quote at *
  linarith only [bd, e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated
