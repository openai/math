module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BandPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI

/-! Reading the grade intersection in a finite crossing. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {B C : Box L} {w a b c d : ℝ}

open Filter

variable (k : Balloon t p)

lemma shown_cross {j : ℤ} (z : Cross p j B C a b) (dt : b-a = d) :
    r.Shown k dt (t.cross p B C w a b).ker ((r.band C.band).rect C.age d) := by
  rw [r.full]
  apply (r.panel_profile d C).cong
  filter_upwards [r.late w,r.late 0] with n wn h0
  have sq : t.cross p B C w a b ≫ₐ t.radSR p k.q C w (r.w n) a b =
      t.radSR p k.q B w (r.w n) a b ≫ₐ t.cross p B C (r.w n) a b :=
    (k.ht.radS_cross k.hp k.hq z wn).symm
  rw [Balloon.up,← Mor.pull_bot,k.pull_of_square wn wn sq,Mor.push_bot]
  have comp : ((P.place p).reduce a b).map (t.ev B (r.w n)) ≫ₐ t.cross p B C (r.w n) a b =
      ((P.place p).reduce a b).map (t.ev C (r.w n)) :=
    k.ht.ev_cross k.hp z h0
  rw [← (P.place p).translate_pull _ (t.ev B (r.w n)),
    ← Mor.seq_pull,comp,Place.translate_pull,BotHomClass.map_bot,Mor.pull_bot]

lemma shown_slide (ac : a ≤ c) :
    r.Shown k (show b-a = _ from rfl)
      ((P.place p).slide a b c b (t.S B w).obj).ker
      ((r.band B.band).rect B.age (b-c)) := by
  rw [r.full]
  apply ((r.panel_profile (b-c) B).widen (sub_le_sub_left ac b)).cong
  filter_upwards [r.late w] with n wn
  let v := P.place p
  have sq : v.slide a b c b _ ≫ₐ t.radSR p k.q B w (r.w n) c b =
      t.radSR p k.q B w (r.w n) a b ≫ₐ v.slide a b c b _ :=
    (v.slide_nat _ _ _ _ _).symm
  rw [Balloon.up,← Mor.pull_bot,k.pull_of_square wn wn sq,Mor.push_bot]
  rw [← v.translate_pull _ (t.ev B (r.w n)), ← Mor.seq_pull,
    v.slide_nat,Mor.seq_pull,
    v.translate_slide_pull _ (add_neg_cancel b)
      (Balloon.recenter (show b-c = _ from rfl)) (add_neg_cancel b)
      ac le_rfl (by linarith),v.translate_pull,BotHomClass.map_bot,Mor.pull_bot]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Label.Track Arith

theorem gradeProof {R : Arith} [LengthComplete R.G] [EvalRank] [HaveTapeDepth]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (ht : t.Valid)
    {p : Nat.Primes} (hp : p ∈ t.uses) : t.GradeCross p := by
  intro j B C a b cross ne w x y x0 xy yB c ac cb long
  obtain ⟨k⟩ := ht.balloon hp
  apply Place.le_window_one (ht.places.weight hp)
  intro e
  let r := ht.scalarTrack hp e
  have y0 := x0.trans xy
  have e0 := sub_nonneg.mpr cb
  have d0 := sub_nonneg.mpr (ac.trans cb)
  refine ((r.shown_age k rfl d0 B y).inf (r.shown_cross k cross rfl)).of_le
    ((r.shown_age k rfl d0 B x).sup (r.shown_slide k ac)) ?_
  rw [clip,min_eq_left yB,max_eq_right y0,clip,min_eq_left (xy.trans yB),max_eq_right x0]
  have lap := r.band_intersection ne cross.band y0 C.pos.le d0
  let D := logPrime p * min B.band.upper C.band.upper
  have pos : 0 < D := mul_pos pp (lt_min B.band.upper_pos C.band.upper_pos)
  have cost : D * (y+C.age-x) ≤ b-c := (show _ = _ from by unfold D;ring).trans_le long
  exact (le_inf inf_le_left lap).trans
    (((r.band B.band).grade pos x0 xy e0 (sub_le_sub_left ac b) cost).trans
      (sup_le_sup le_rfl ((r.band B.band).mono y0 e0 yB le_rfl)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
