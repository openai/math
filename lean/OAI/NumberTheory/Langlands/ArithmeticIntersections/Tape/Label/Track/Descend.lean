module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BandPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# From the wide computation down to finite durations and widths

At shorter width, actual kernels are exact preimages (via a different
prime). So all their gaps are bounded by ultra gaps. Moreover if one has
an exact codimension for a carrier, all profiles fitting in the carrier
(upstairs in the limit) enjoy exact codimensions at the given width.
-/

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
variable {U V W : Tile G L} {a b d : ℝ}
variable {w : ℝ} (hw : 0 ≤ w)
include hw

open Filter
open Place (isLocal_reduce)

lemma gap_bound (dt : b-a = d) (f g : Profile G) :
    e.gap (l.actual p w a b f) (l.actual p w a b g) ≤ gap (r.panel d g) (r.panel d f) := by
  rw [← e.gap_translate (Balloon.recenter dt),
    r.val.translate_actual hw, r.val.translate_actual hw]
  apply ge_of_tendsto ((r.stamp_panel d g).gap (r.stamp_panel d f))
  obtain ⟨q,hq,ne⟩ := r.val.tape.exists_other p
  filter_upwards [r.late w] with n wn
  rw [← r.val.actual_rad_pull hq ne hw wn,← r.val.actual_rad_pull hq ne hw wn _ _ g]
  exact e.gap_pull (isLocal_reduce ..) (isLocal_reduce ..) _ _ _

lemma rank_carried {f g : Profile G} (dt : b-a = d)
    (eq : e.gap ⊤ (l.actual p w a b f) = rk (r.panel d f))
    (fit : r.panel d g ≤ r.panel d f) :
    e.gap ⊤ (l.actual p w a b g) = rk (r.panel d g) := by
  have hi := r.gap_bound hw dt 0 g
  rw [(r.val.actual_laws hw ..).zero,r.panel_zero,gap_eq,sup_bot_eq,
    RowGeometry.Flow.rk_bot,sub_zero] at hi
  refine hi.antisymm ?_
  have s := e.gap_triangle (isLocal_reduce ..) ⊤ (l.actual p w a b g) (l.actual p w a b f)
  have h' := r.gap_bound hw dt g f
  rw [gap_eq,sup_eq_left.mpr fit] at h'
  linarith

omit hw in
lemma rank_carried_slab {f g : Profile G} (dt : b-a = d) (d0 : 0 ≤ d)
    {x y H : ℝ} (len : y-x ≤ logPrime p) (H0 : 0 ≤ H)
    (wide : H * logPrime p ≤ w) (root : f ≤ slab x y H)
    (fit : r.panel d g ≤ r.panel d f) :
    e.gap ⊤ (l.actual p w a b g) = rk (r.panel d g) := by
  refine r.rank_carried ((mul_nonneg H0 pp.le).trans wide) dt ?_ fit
  rw [r.val.col_actual_slab e len H0 wide root,width,dt,max_eq_left d0,
    r.panel_rank len H0 root d0]

lemma suffix_bound {c z} (ac : a ≤ c) (dt : b-a = d) (dz : b-c = z) (f g : Profile G) :
    e.gap (((P.place p).slide a b c b _).push (l.actual p w a b f))
      (l.actual p w c b g) ≤ gap (r.panel z g) (r.panel d f) := by
  have zd : z ≤ d := by linarith
  let v := P.place p
  rw [e.gap_gc (isLocal_reduce ..) (isLocal_reduce ..),
      ← e.gap_translate (Balloon.recenter dt),
      v.translate_slide_pull _ (add_neg_cancel b) (Balloon.recenter dz)
        (add_neg_cancel b) ac le_rfl (neg_le_neg zd),
      r.val.translate_actual hw,r.val.translate_actual hw]
  apply ge_of_tendsto (((r.stamp_panel z g).widen zd).gap (r.stamp_panel d f))
  obtain ⟨q,hq,ne⟩ := r.val.tape.exists_other p
  filter_upwards [r.late w] with n wn
  have commute :
      v.slide (-d) 0 (-z) 0 _ ≫ₐ t.radTR p q w (r.w n) (-z) 0 =
        t.radTR p q w (r.w n) (-d) 0 ≫ₐ v.slide _ _ _ _ _ :=
    (v.slide_nat _ _ _ _ _).symm
  rw [← r.val.actual_rad_pull hq ne hw wn,← r.val.actual_rad_pull hq ne hw wn _ _ g,
      ← Mor.seq_pull,commute,Mor.seq_pull]
  exact e.gap_pull (isLocal_reduce ..) (isLocal_reduce ..) _ _ _

lemma overlap_bound {f : Profile G} (dt : b-a = d)
    (eq : e.gap ⊤ (l.actual p w a b f) = rk (r.panel d f)) (g : Profile G) :
    rk (r.panel d f ⊓ r.panel d g) ≤
      e.gap ⊤ (l.spKernel p w a b f ⊔ l.spKernel p w a b g) := by
  refine le_trans ?_ (e.gap_mono (isLocal_reduce ..) le_rfl
    (sup_le_sup (r.val.sp_le_actual hw ..) (r.val.sp_le_actual hw ..)))
  have fee := r.gap_bound hw dt g f
  have loc := (P.place p).isLocal_reduce a b (t.T w).obj
  rw [gap_eq,e.gap_eq loc,sup_comm (l.actual p w a b g)] at fee
  rw [e.gap_eq loc,top_sup_eq] at eq ⊢
  linarith [rk_sup_add_rk_inf (r.panel d f) (r.panel d g)]

lemma rank_epic (dt : b-a = d) (d0 : 0 ≤ d)
    {B : Box L} (epic : (t.evR p B w a b).Epic) :
    e.gap ⊤ (l.actual p w a b B.profile) = rk (r.panel d B.profile) := by
  let X := P.reduce p a b (t.S B w).obj
  have loc : (P.place p).IsLocal X := isLocal_reduce ..
  rw [r.val.actual_profile hw,← Mor.pull_bot,← e.gap_gc (isLocal_reduce ..) loc,
    Mor.push_top,epic.range,e.gap_eq loc,top_sup_eq]
  have top : e.len (⊤ : Sb X).obj = e.len X := e.subrank_top loc
  have bot : e.len (⊥ : Sb X).obj = 0 := e.subrank_bot loc
  have len : e.len X = width a b * (t.S B w).rank := by rw [Bundle.rank_eq_rk]; exact e.len_reduce a b _
  rw [top,bot,sub_zero,len,r.val.tape.rankS,← r.full,
      (r.band B.band).rank B.pos.le d0,band_rate,width,dt,max_eq_left d0,Box.mass]
  ring

include r in
lemma pair_bound [HaveTapeDepth] {B C : Box L} {j : ℤ}
    (hj : 0 < j) (band : C.band = B.band.shift (j * logPrime p))
    (long : (B.age + C.age) * logPrime p * B.band.upper ≤ b - a)
    (ep : (t.evR p B w a b).Epic ∨ (t.evR p C w a b).Epic) :
    t.mult * (B.age * C.age * logPrime p * B.band.moment) ≤
      e.gap ⊤ (l.spKernel p w a b B.profile ⊔ l.spKernel p w a b C.profile) := by
  rw [← r.band_overlap hj band B.pos.le C.pos.le long,r.full B,r.full C]
  have d0 := (mul_nonneg (mul_nonneg (add_nonneg B.pos.le C.pos.le) pp.le)
    B.band.upper_pos.le).trans long
  rcases ep with h | h
  · exact r.overlap_bound hw rfl (r.rank_epic hw rfl d0 h) _
  · rw [inf_comm,sup_comm]
    exact r.overlap_bound hw rfl (r.rank_epic hw rfl d0 h) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
