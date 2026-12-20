module

public import OAI.NumberTheory.BSD.C06.Ice.Spire

/-!
Vertical scores and existential pattern lower bound by switch.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair C07 AG

variable {ι : Type} (T : Test ι)

private lemma crossing {p : Nat.Primes} {lo hi : T.Trial} (hc : Cross p lo hi) :
    (∃ t : ℝ, 0 < t ∧ CrossAt p (-1) t hi.B lo.B) ∧ lo.B.m ≤ hi.B.m := by
  have h : lo.B.h < hi.B.h := by
    rw [hc.thick, two_mul]
    exact lt_add_of_pos_right _ lo.B.pos
  constructor
  · refine ⟨_, ?_, ?_, h, le_rfl⟩
    · exact mul_pos (mul_pos (logp_pos p) (lt_min hi.B.band.lower_pos lo.B.band.lower_pos))
        (sub_pos.mpr h)
    · rw [hc.band, Band.shift_shift, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [show Real.log (p.val : ℝ) = logp p from rfl, add_neg_cancel, Band.shift_zero]
  · rw [Box.m, Box.m, hc.band, Band.shift_ell]
    gcongr
    exact lo.B.band.ell_pos.le

public section
variable [_root_.OAI.NumberTheory.BSD.RFClosed]
variable {S : ArithSys} {E : Geo} [Fintype ι]
variable (D : Source S E .M ι)

abbrev score (x : T.Trial) (a : Pattern N Dyad) : ℝ :=
  (T.spire D).score x.B a

variable {D}
variable [VerticalPacketAPI] [LexRedAPI] [EP.EulerAPI]
variable [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [LexLength]
variable [SlotAPI] [AC.BarePlace.EvalGap]

lemma pay (hD : D.Valid)
    (p : Nat.Primes) (good : auxCurve.Good p) (inert : p.val % 4 = 3)
    {lo hi : T.Trial} (hc : Cross p lo hi) :
    ∃ a b : Pattern N Dyad, a.Good turnDyad ∧ b.Good turnDyad ∧
      (10^9) * (T.yUnit lo * ((N : ℝ) / 8)) ≤ T.score D lo a + T.score D hi b := by
  let q : goodPrimes auxCurve := ⟨p, good⟩
  obtain ⟨σ⟩ := Switch.exists_switch (p := q.val) N S good inert
  obtain ⟨⟨_, ht, h⟩, m⟩ := T.crossing hc
  obtain ⟨e⟩ : Nonempty (Event (S.goodEnv auxCurve) q (-1) lo.B hi.B σ.x) :=
    Event.exists_event ht h σ.branch σ.projects
  exact ⟨_, _, σ.good_lo, σ.good_hi, (T.spire_valid hD).pay σ e m _
    (fun g => T.bar_lower hD lo hi.B.m g e.good) (by norm_num) N_sq⟩

end
end OAI.NumberTheory.BSD.C06.Ice.Test
