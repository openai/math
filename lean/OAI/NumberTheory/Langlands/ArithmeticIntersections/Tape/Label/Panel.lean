module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Driver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt

/-!
# Profile rectangles

A panel is a profile rectangle placed in the ambient unbounded lattice.
Its duration coordinate enjoys exact dropping even without support
within one pitch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}

namespace ValidAt

variable [LengthComplete R.G] (v : l.ValidAt p h) {w a b c d : ℝ}
include v

lemma translate_actual (hw : 0 ≤ w) (eq : width a b = width c d) (f) :
    (P.place p).translate eq (t.T w).obj (l.actual p w a b f) = l.actual p w c d f := by
  have := v.tape.places.spec v.mem
  refine eq_of_forall_le_iff fun X => ?_
  rw [← OrderIso.symm_apply_le,v.le_actual_iff hw,v.le_actual_iff hw]
  refine forall_congr' fun B => ?_
  unfold evR spSlotK PrimePlaces.reduce PrimePlaces.sp
  rw [OrderIso.symm_apply_le,Place.translate_pull, Specialization.translate_sp]

lemma push_actual_suffix_le (hw : 0 ≤ w) (ac : a ≤ c) (cb : c ≤ b) (f) :
    ((P.place p).slide a b c b (t.T w).obj).push (l.actual p w a b f) ≤
      l.actual p w c b f := by
  have := v.tape.places.spec v.mem
  rw [v.le_actual_iff hw]
  intro B
  have h := Mor.push_mono ((P.place p).slide a b c b (t.S B w).obj)
    (((t.evR p B w a b).gc ..).mpr (v.actual_le hw a b f B))
  unfold evR spSlotK PrimePlaces.reduce PrimePlaces.sp at h ⊢
  rw [Specialization.slide_suffix_push_sp _ ac cb, ← Mor.seq_push,
      Place.slide_nat,Mor.seq_push,Mor.gc] at h
  exact h

lemma grab_actual (hw : 0 ≤ w) {z} (z0 : 0 ≤ z) (zd : z ≤ d) (f) :
    grab (P.place p) (d-z) z (l.actual p w (-d) 0 f) =
      l.actual p w (-(d-z)) 0 f := by
  have time : width (-d) 0 = width (-(d-z)) z := by rw [neg_sub]; exact timing ..
  rw [grab_as (neg_sub d z) time, v.translate_actual hw]
  exact v.pull_actual_prefix hw (by linarith) z0 f

variable [EvalRank] (e : P.Eval p)

lemma col_actual_le (hw : 0 ≤ w) (a b f) :
    e.gap ⊤ (l.actual p w a b f) ≤ width a b * t.mult * f.mass := by
  simpa [(v.actual_laws hw a b).zero] using v.actual_eval_gap_le e hw a b 0 f

omit [LengthComplete R.G] in
lemma col_sp {f} (i : l.Interp w f) (a b) :
    e.gap ⊤ (l.spKernel p w a b f) = width a b * t.mult * f.mass := by
  have := v.tape.places.spec v.mem
  rw [Place.Eval.gap, top_inf_eq]
  have top := e.len_sp (P.spec p) a b (t.T w) ⊤
  have top_eq := v.tape.places.sp_top v.mem a b (t.T w)
  unfold PrimePlaces.sp at top_eq
  rw [top_eq] at top
  unfold spKernel PrimePlaces.sp
  rw [top,e.len_sp, ← mul_sub,mul_assoc]
  exact congrArg (width a b * ·) i

lemma col_actual_slab {f} {x y H : ℝ}
    (len : y-x ≤ logPrime p) (H0 : 0 ≤ H) (wide : H * logPrime p ≤ w)
    (fit : f ≤ slab x y H) (a b) :
    e.gap ⊤ (l.actual p w a b f) = width a b * t.mult * f.mass := by
  rw [← v.sp_slab len H0 wide fit]
  exact v.col_sp e (v.label.interp_slab v.tape v.mem len H0 wide fit) a b

end ValidAt

namespace Track

variable (r : Track l h e)

def panel (d : ℝ) (f : Profile G) : r.S :=
  Sky.point e d (fun n => l.actual p (r.w n) (-d) 0 f)

variable [LengthComplete R.G] [EvalRank] {d z : ℝ}

lemma stamp_panel (d : ℝ) (f) :
    Sky.Stamp d (fun n => l.actual p (r.w n) (-d) 0 f) (r.panel d f) :=
  Sky.point_stamp ((r.late 0).mono fun _ wn => r.val.col_actual_le e wn (-d) 0 f)

lemma panel_gap (d0 : 0 ≤ d) (f g) :
    gap (r.panel d f) (r.panel d g) ≤ d * t.mult * (f-g).mass := by
  refine le_of_tendsto ((r.stamp_panel d f).gap (r.stamp_panel d g)) ?_
  filter_upwards [r.late 0] with n wn
  simpa [width,d0] using r.val.actual_eval_gap_le e wn (-d) 0 g f

lemma panel_dist (d0 : 0 ≤ d) (f g) :
    rdist (r.panel d f) (r.panel d g) ≤ d * t.mult * dist f g := by
  have tend := ((r.stamp_panel d f).gap (r.stamp_panel d g)).add
    ((r.stamp_panel d g).gap (r.stamp_panel d f))
  refine le_of_tendsto tend ?_
  filter_upwards [r.late 0] with n wn
  rw [dist_comm]
  simpa [width,d0,Place.Eval.dx] using r.val.actual_eval_dx_le e wn (-d) 0 g f

lemma panel_zero (d) : r.panel d 0 = ⊥ :=
  (r.stamp_panel d 0).eq Sky.stamp_bot
    ((r.late 0).mono fun _ wn => (r.val.actual_laws wn ..).zero)

lemma panel_sup (d) (f g) : r.panel d (f ⊔ g) = r.panel d f ⊔ r.panel d g :=
  (r.stamp_panel d _).eq ((r.stamp_panel d f).sup (r.stamp_panel d g))
    ((r.late 0).mono fun _ wn => (r.val.actual_laws wn ..).sup ..)

lemma panel_mono (d) : Monotone (r.panel d) :=
  fun f g le => sup_eq_right.mp ((r.panel_sup d f g).symm.trans
    (congrArg _ (sup_eq_right.mpr le)))

lemma skip_panel (z0 : 0 ≤ z) (zd : z ≤ d) (f) :
    skip z (r.panel d f) = r.panel (d-z) f :=
  ((r.stamp_panel d f).skip z0 (sub_add_cancel d z).symm.le).eq
    (r.stamp_panel (d-z) f) ((r.late 0).mono fun _ wn => r.val.grab_actual wn z0 zd f)

lemma panel_duration (z0 : 0 ≤ z) (zd : z ≤ d) (f) : r.panel z f ≤ r.panel d f :=
  ((r.stamp_panel z f).widen zd).mono (r.stamp_panel d f)
    ((r.late 0).mono fun _ wn => (Mor.gc ..).mp
      (r.val.push_actual_suffix_le wn (neg_le_neg zd) (neg_nonpos.mpr z0) _))

lemma jump_panel {s} (s0 : 0 ≤ s) (d f) :
    r.jump s (r.panel d f) ≤ (r.down s).panel d f :=
  ((r.stamp_panel d f).pull (r.rad s)).mono ((r.down s).stamp_panel d f)
    (((r.down s).late 0).mono fun n w0 =>
      r.val.actual_rad r.val.mem w0 (r.down_le s0 n) ..)

lemma panel_rank {x y H : ℝ} {f}
    (len : y-x ≤ logPrime p) (H0 : 0 ≤ H) (fit : f ≤ slab x y H) (d0 : 0 ≤ d) :
    rk (r.panel d f) = d * t.mult * f.mass := by
  refine tendsto_nhds_unique_of_eventuallyEq (r.stamp_panel d f).rank tendsto_const_nhds ?_
  filter_upwards [r.late (H * logPrime p)] with n wn
  simpa [width,d0] using r.val.col_actual_slab e len H0 wn fit (-d) 0

lemma panel_aligned {f g} (j : ℤ)
    (al : Aligned p ((Multiplicative.ofAdd (logPrime p), h e) ^ j) d f g) :
    r.panel d g ≤ r.panel d f :=
  (r.stamp_panel d g).le (r.stamp_panel d f)
    ((r.late 0).mono fun _ wn => r.val.actual_aligned e wn j (by simpa using al))

lemma panel_le_cam {f} {x y a b : ℝ} (a0 : 0 ≤ a) (fit : f ≤ slab x y a)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d) (len : d ≤ logPrime p * Real.exp x * (b-a)) :
    r.panel d f ≤ r.cam b d := by
  apply (r.stamp_panel d f).mono (r.stamp_cam b0 d0)
  filter_upwards [(r.down b).late 0] with n wn
  apply r.val.rad_le_actual_slab a0 fit wn (r.down_le b0 n) (neg_nonpos.mpr d0)
  simpa only [down, zero_sub, neg_neg, sub_sub_cancel] using
    show d ≤ (b * logPrime p - a * logPrime p) * Real.exp x from len.trans_eq (by ring)

lemma panel_profile (d) (B : Box L) :
    Sky.Stamp d (fun n => (t.evR p B (r.w n) (-d) 0).ker) (r.panel d B.profile) :=
  (r.stamp_panel d B.profile).cong ((r.late 0).mono fun _ wn => (r.val.actual_profile wn ..).symm)

end Track
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
