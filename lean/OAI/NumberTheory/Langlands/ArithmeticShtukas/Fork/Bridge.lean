module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Tone
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ReversalNeutral

/-!
# Reversing the scalar horizontal system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {B E : Base} {r : Reversal B.R E.R}

open FundamentalCurve Jet

section

variable [SetupAPI] [ScalarLevelAPI] [CoreAPI] [B.Valid] [Ambient B.R]

theorem tone (B : Base) [B.Valid] [Ambient B.R] : Tone B := by
  obtain ⟨_, _, _, h⟩ := (ScalarLevelAPI.level B).exists_witness
  exact ⟨h.motion.places, h.jetSetup.good.sample.action⟩

variable [MotionAPI]

private theorem criterion (A : B.R.Bundle) (X : TimeGroup Unit → A.Cut) :
    (sm B).IsCoreFamily A X ↔
      A.Neutral ∧ (∀ z, A.Visible (X z)) ∧ Continuous X ∧
      (∀ z z' w, dist (X (z*w)) (X (z'*w)) = dist (X z) (X z')) ∧
      (∀ z, A.Cheap (fun n => X (z * tauBack n))) ∧
      HasEstimate B.P.scalarMotion A X := by
  constructor
  · intro h
    refine ⟨h.neutral, h.visible, h.continuous, ?_, h.cheap, ?_⟩
    · intro z z' w
      have hg (z) : X (z*w) = (sm B).act A w (X z) := by
        simpa only [mul_one] using (tone B).action.eq_act (h.translate z) w
      rw [hg, hg]
      exact (tone B).action.dist_act (h.core z) (h.core z') w
    · obtain ⟨_, _, hf, hp⟩ := (ScalarLevelAPI.level B).exists_witness
      rw [funext ((tone B).action.eq_act h)]
      exact phase_estimate hp hf h.core_one
  · rintro ⟨ha, hv, hc, hi, hl, he⟩
    exact ⟨ha, hv, hc, hl, MotionAPI.matching (tone B).places he hc hi⟩

end

private theorem cheap (r : Reversal B.R E.R) {A : B.R.Bundle} (ha : A.Neutral)
    (X : ℝ → A.Cut) :
    (r.bundle A).Cheap (fun n => r.cut (X n)) ↔ A.Cheap X := by
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  apply eventually_congr (Eventually.of_forall fun n => ?_)
  erw [(r.cut_surjective (P := A.gen)).exists]
  exact exists_congr fun _ => by
    erw [r.isometry_cut.dist_eq, r.d_cut, ha.deg, EReal.coe_zero, sub_zero]

section

variable {R S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  {h : r.Reflects v w} {e : v.Eval} {f : w.Eval}

theorem match_dist [TangentAPI] (m : h.Matches e f)
    (s : Specialization v) [s.Good] (t : Specialization w) [t.Good]
    {d} (hd : 0 < d) {A : R.Bundle} {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    f.winDist t (r.bundle A) d (r.cut X) (r.cut Y) = e.winDist s A d X Y := by
  have step {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
      f.winGap t (r.bundle A) d (r.cut X) (r.cut Y) = e.winGap s A d Y X := by
    have h₁ : (0 : ℝ) + 0 = 0 := add_zero _
    have h₂ := add_neg_cancel d
    have := m.gap_windowCut h₁ h₂ A (s.sp 0 d A X) (s.sp 0 d A Y)
    rw [h.windowCut_sp_visible s t _ _ hx, h.windowCut_sp_visible s t _ _ hy,
      f.winGap_duration, e.winGap_duration] at this
    apply mul_left_cancel₀ hd.ne'
    simpa [width,hd.le] using this
  rw [Place.Eval.winDist, step hx hy, step hy hx, add_comm]
  rfl

end

variable [TangentAPI] [EvalSimplex]

private theorem estimate (d : B.Dual E r) (l : B.P.Valid) (t : E.P.Valid)
    (A : B.R.Bundle) (X : TimeGroup Unit → A.Cut) (hv : ∀ z, A.Visible (X z)) :
    HasEstimate E.P.scalarMotion (r.bundle A) (fun z => r.cut (X z)) ↔
      HasEstimate B.P.scalarMotion A X := by
  refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  have := l.spec (p := p) hp
  have := t.spec (p := p) hp
  let h : r.Reflects (B.P.place p) (E.P.place p) := d.prime p
  rw [h.evalHomeo.surjective.forall]
  refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hd => forall_congr' fun _ => ?_
  rw [h.evalHomeo_apply, match_dist (h.matches_eval e) (B.P.spec p) _ hd (hv _) (hv _)]

variable [SetupAPI] [ScalarLevelAPI] [CoreAPI] [MotionAPI]

theorem bridge [B.Valid] [Ambient B.R] [E.Valid] [Ambient E.R]
    (d : B.Dual E r) : Bridge r where
  left := tone B
  right := tone E
  dual := d
  iff A X := by
    rw [criterion, criterion, r.neutral_bundle]
    refine and_congr_right fun ha => ?_
    simp only [r.visible_cut]
    refine and_congr_right fun hv => and_congr
      (r.isometry_cut.isEmbedding.continuous_iff.symm) (and_congr ?_ (and_congr ?_ ?_))
    · refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
      erw [r.isometry_cut.dist_eq, r.isometry_cut.dist_eq]
    · exact forall_congr' fun _ => cheap r ha _
    · exact estimate d (tone B).places (tone E).places _ _ hv

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
