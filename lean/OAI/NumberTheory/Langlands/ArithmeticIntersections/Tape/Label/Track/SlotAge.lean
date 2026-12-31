module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.SlotStamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Sheet

/-!
# Reading off age

Intersection with the radial flag and projection along that flag occur
as range and kernel in a slot. We now use the exact shared triangles to
compare with the graded age flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable (r : Track l h e)

include r in
lemma band_sub (I : FBand L) :
    (strip I.lo I.hi : Cell G) ≤ strip I.lo (I.lo+logPrime p) := by
  have h := r.val.tape.lt_logPrime p
  exact fun _ hz => ⟨hz.1,hz.2.trans (by linarith [I.short])⟩

include r in
lemma band_pitch (I : FBand L) : Pitched p (strip I.lo I.hi : Cell G) :=
  ⟨_,r.band_sub I⟩

variable [LengthComplete R.G] [EvalRank]

abbrev band (I : FBand L) := r.sheet (r.band_pitch I)

lemma full (B : Box L) (d) : (r.band B.band).rect B.age d = r.panel d B.profile := by
  rw [band,sheet_rect,strip_layer]
  rfl

def clip (B : Box L) (c : ℝ) := max 0 (min c B.age)

variable {a b d u w : ℝ}

lemma shown_age (k : Balloon t p) (dt : b-a = d) (d0 : 0 ≤ d) (B : Box L) (c) :
    r.Shown k dt (t.ageTail p B w a b c) ((r.band B.band).rect (clip B c) d) := by
  unfold clip ageTail
  split
  case isTrue h =>
    rw [max_eq_right (le_min h.le B.pos.le)]
    let C : Box L := ⟨B.band,min c B.age,lt_min h B.pos⟩
    have bc : C ≤ B := ⟨le_rfl,min_le_right ..⟩
    exact (r.full C d).symm ▸ r.shown_res k dt bc
  case isFalse h =>
    rw [max_eq_left ((min_le_left ..).trans (not_lt.mp h)),RowGeometry.Flag.age_zero _ d0]
    exact r.shown_top k dt


lemma le_clip {B : Box L} {c} {x : r.S}
    (all : x ≤ (r.band B.band).rect B.age d)
    (step : ∀ y : ℝ, 0 ≤ y → c ≤ y → x ≤ (r.band B.band).rect y d) :
    x ≤ (r.band B.band).rect (clip B c) d := by
  rcases le_total c B.age with h|h
  · rw [clip,min_eq_left h]
    exact step _ (le_max_left ..) (le_max_right ..)
  rw [clip,min_eq_right h,max_eq_right B.pos.le]
  exact all

lemma clip_le {B : Box L} {c} {x : r.S} (d0 : 0 ≤ d)
    (step : ∀ y : ℝ, 0 ≤ y → y ≤ B.age → y ≤ c → (r.band B.band).rect y d ≤ x) :
    (r.band B.band).rect (clip B c) d ≤ x := by
  rcases le_total 0 (min c B.age) with h|h
  · rw [clip,max_eq_right h]
    exact step _ h (min_le_right ..) (min_le_left ..)
  rw [clip,max_eq_left h,RowGeometry.Flag.age_zero _ d0]
  exact bot_le

include r in
lemma age_gap (B : Box L) (le : u ≤ w) {s} (step : w-u = s * logPrime p)
    (win : a ≤ b) {δ} (dep : b-a ≤ δ * logPrime p * B.band.lower) :
    let f := t.radSR p p B u w a b
    e.gap (t.ageTail p B w a b (s+δ)) f.range = 0 ∧
    e.gap f.range (t.ageTail p B w a b (s-δ)) = 0 ∧
    e.gap (t.ageTail p B u a b (B.age-s + 2*δ)) f.ker = 0 ∧
    e.gap f.ker (t.ageTail p B u a b (B.age-s - 2*δ)) = 0 := by
  intro f
  obtain ⟨k⟩ := r.val.tape.balloon r.val.mem
  have d0 := sub_nonneg.mpr win
  have s0 : 0 ≤ s := nonneg_of_mul_nonneg_left (step ▸ sub_nonneg.mpr le) pp
  have rr := r.shown_range (B := B) k (a := a) (b := b) rfl le s0 step d0
  have kk := r.shown_ker (B := B) k (a := a) (b := b) rfl le s0 step
  rw [← full] at rr kk
  let D := logPrime p * B.band.lower
  have Dpos : 0 < D := mul_pos pp B.band.lower_pos
  have dep' : b-a ≤ D * δ := dep.trans_eq (by unfold D;ring)
  have δ0 := nonneg_of_mul_nonneg_right (d0.trans dep') Dpos
  have paid {x} (h : δ ≤ x) : b-a ≤ D * x :=
    dep'.trans (mul_le_mul_of_nonneg_left h Dpos.le)
  have share := r.pitch_share (x := B.band.lo) Dpos le_rfl
  have share' := (r.down s).pitch_share (x := B.band.lo) Dpos le_rfl
  have split := r.sheet_split (pitch _) (Halves.diff (r.band_sub B.band))
  have split' := (r.down s).sheet_split (pitch _) (Halves.diff (r.band_sub B.band))
  have low := r.sheet_lowers Dpos le_rfl (r.band_pitch _) (r.band_sub B.band) s0
  refine ⟨rr.of_le (r.shown_age k rfl d0 _ _) ?_,
    (r.shown_age k rfl d0 _ _).of_le rr ?_,
    kk.of_le ((r.down s).shown_age k rfl d0 _ _) ?_,
    ((r.down s).shown_age k rfl d0 _ _).of_le kk ?_⟩
  · rw [inf_comm]
    refine r.le_clip inf_le_left fun y _ hy => ?_
    exact split.overlap share B.pos.le s0 d0 (paid (by linarith))
  · refine r.clip_le d0 fun y y0 yB ys => le_inf ?_ ((r.band _).mono y0 d0 yB le_rfl)
    exact split.interleave share y0 d0 (paid (by linarith))
  · refine (r.down s).le_clip ?_ fun y y0 hy => low.image B.pos.le y0 d0 (paid (by linarith))
    rw [full,full]
    exact r.jump_panel s0 _ _
  · refine (r.down s).clip_le d0 fun y y0 _ hy => ?_
    refine (r.shifts s0).le_image share share' split split' (r.sheet_into _ s0)
      (r.sheet_into _ s0) B.pos.le y0 d0 ?_
    calc
      _ ≤ D * (2*δ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) Dpos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
