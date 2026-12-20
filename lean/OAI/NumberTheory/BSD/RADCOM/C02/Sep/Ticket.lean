module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Arrange
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Envelope

/-!
# Individual panel tests

A wire band, a shifted copy acted on by the ticket's matrix,
and all unit columns at depth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Plan
open QBox Fare OAI.NumberTheory.HeckeWeil G T

variable (r : Plan)

abbrev E : Slots := Hall.fins r.D

lemma card_E : Fintype.card r.E = r.D := Fintype.card_fin _

/-- Originating box on D rows. -/
def base : QBox r.E r.E :=
  (outer r.E).concat ((units _ _).shift (-r.M))

lemma base_range : r.base.Range (-r.M) := by
  refine ⟨Dull.concat (fun _ => le_rfl) ?_,
    (spreads_shift_units _ _ _).mono (le_concat_right _ _)⟩
  intro c; change 0 + -r.M ≤ 0; linarith [r.M_pos]

lemma base_w [Price.ScoreRules] [Law.VolRules] (f : Fare) : 0 ≤ f.w r.base := by
  rw [← f.w_outer r.E]
  exact f.w_mono (full_outer _) (le_concat_left _ _)

structure Ticket extends Test r.D where
  s : ℝ
  nn : 0 ≤ s

def star : Ticket r :=
  { k := r.D
    le := le_rfl
    g := transpose r.D
    s := 10
    nn := by norm_num }

def ask (j : Menu r.p) : Ticket r :=
  { (r.tests j.1) with
    g := if j.2.1 then (r.tests j.1).g.symm else (r.tests j.1).g
    s := strike j.2.2
    nn := strike_nn _ }

namespace Ticket
variable {r} (t : Ticket r)

abbrev K : Slots := Hall.fins t.k
abbrev row : Slots := t.K.prod r.E

lemma card_K : Fintype.card t.K = t.k := Fintype.card_fin _
lemma k_pos : 0 < t.k := NeZero.pos _

def tail : QBox t.row r.E :=
  (((band t.K r.E).mix t.g).shift (-t.s)).concat ((units _ _).shift (-r.M))

def T (q : ℝ) : QBox t.row r.E := trail (band t.K r.E) t.tail q

lemma dull : t.tail.Dull := by
  apply Dull.concat
  · intro c; change 0 + -t.s ≤ 0; linarith [t.nn]
  · intro c; change 0 + -r.M ≤ 0; linarith [r.M_pos]

lemma T_eq (q : ℝ) :
    t.T q = (band t.K r.E).concat
      ((((band t.K r.E).mix t.g).shift (-(t.s + q))).concat
        ((units _ _).shift (-r.M - q))) := by
  rw [T, trail, tail, shift_concat, shift_shift, shift_shift, neg_add, sub_eq_add_neg]

lemma spreads (q : ℝ) : (t.T q).Spreads (-r.M - q) := by
  rw [T_eq]; exact (spreads_shift_units _ _ _).mono
    ((le_concat_right _ _).trans (le_concat_right _ _))

lemma good (q : ℝ) : (t.T q).Good := ⟨_, t.spreads q⟩

lemma range : (t.T 0).Range (-r.M) := by
  refine ⟨?_, by simpa using t.spreads 0⟩
  rw [T, trail_zero]; exact Dull.concat (fun _ => le_rfl) t.dull

lemma bare_le : band t.K r.E ≤ t.T 0 := le_concat_left _ _

lemma front_le : ((band t.K r.E).mix t.g).shift (-t.s) ≤ t.T 0 := by
  rw [T, trail_zero]
  exact (le_concat_left _ _).trans (le_concat_right _ _)

lemma repeat_le : r.base.repeatOn t.K ≤ t.T 0 := by
  unfold base
  refine (iso_repeat_concat _ _).le.trans (concat_le t.bare_le ?_)
  exact t.range.spreads.major fun _ => (zero_add _).le

lemma mix_le : ((r.base.repeatOn t.K).mix t.g).shift (-t.s) ≤ t.T 0 := by
  unfold base
  refine (shift_mono (mix_mono (iso_repeat_concat _ _).le t.g) le_rfl).trans ?_
  rw [mix_concat, shift_concat]
  refine concat_le t.front_le (t.range.spreads.major ?_)
  intro c; change 0 + -r.M + -t.s ≤ -r.M; linarith [t.nn]

lemma invol (h : t.g = t.g.symm) : ((t.T 0).mix t.g).shift (-t.s) ≤ t.T 0 := by
  conv_lhs => rw [T, trail_zero, tail, mix_concat, mix_concat, mix_shift, shift_concat,
    shift_concat, shift_shift]
  refine concat_le t.front_le (concat_le (le_trans ?_ t.bare_le) (t.range.spreads.major ?_))
  · rw [show ((band t.K r.E).mix t.g).mix t.g = band t.K r.E from
        (congrArg _ h).trans (mix_cancel ..)]
    exact (shift_mono le_rfl (show -t.s + -t.s ≤ 0 by linarith [t.nn])).trans
      (shift_zero _).le
  · intro c; change 0 + -r.M + -t.s ≤ -r.M; linarith [t.nn]

variable [Price.ScoreRules] [WidthAPI] [VolAPI] [StripAPI]

lemma bound {f : Fare} (hf : f.h = r.h) (q : ℝ) :
    r.Bound t.k t.s q (f.w (t.T q)) := by
  intro J hJ
  let x := band t.K r.E
  let y := (x.mix t.g).shift (-(t.s + q))
  have hxy : (x.concat y).Lit := (lit_band _ _).mono (le_concat_left _ _)
  refine (f.w_mono (t.good q).full ?_).trans
    ((f.w_add_units hxy (-r.M - q)).trans (add_le_add ?_ ?_))
  · rw [T_eq]
    exact concat_le ((le_concat_left _ _).trans (le_concat_left _ _))
      (concat_le ((le_concat_right _ _).trans (le_concat_left _ _)) (le_concat_right _ _))
  · have he := f.gain_gate t.K r.E t.g (t.s + q) hJ
    rw [Fare.gain, w_band, sub_zero, t.card_K, hf] at he
    exact (f.w_concat (full_band ..) y).trans he
  · rw [charge, hf, card_E]

end Ticket

lemma star_symm : r.star.g = r.star.g.symm := by ext; rfl

end OAI.NumberTheory.BSD.RADCOM.Sep.Plan
