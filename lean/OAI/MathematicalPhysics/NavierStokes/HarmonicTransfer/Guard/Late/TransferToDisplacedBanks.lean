module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.VacuumEstimatesForMotion
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard.Late

open Analysis.AsymptoticField Set
open scoped FastPack

/-!
## Space zones

Through the center, exterior side of the fixed rail by the rim gap.
Also a "near" zone around the cut (width a little less than the
dry collar), where we will need vacuum branches.
-/

section Zone

open Metric EmissionCurve ChamberSolution

abbrev feeRadius := Real.exp (-0.21)

variable [Scale]

abbrev skirt := ‖EmissionCurve.width‖

def Center (x : AsymptoticVector3) : Prop := ‖x‖ ≤ edge

omit [Scale] in
theorem fee_pos : 0 < feeRadius := Real.exp_pos _

theorem fee_lt : feeRadius < skirt := by trop []

theorem skirt_pos : 0 < skirt := fee_pos.trans fee_lt

theorem skirt_lt : skirt < 1 := by trop []

variable {x y z : AsymptoticVector3} {s : ℝ}

theorem Center.wider (hx : Center x) : ‖x‖ ≤ scalePowerNorm 0.105 :=
  le_trans hx (by trop [])

theorem Center.of_close (hx : Center x) (h : ‖y - x‖ ≤ edge) : Center y :=
  um_pass h hx

theorem center_iff (h : ‖y - x‖ ≤ edge) : Center y ↔ Center x :=
  ⟨fun hy => hy.of_close (um_symm h), fun hx => hx.of_close h⟩

omit [Scale] in
theorem one_edge : 1 ≤ edge := by trop []

theorem height_close (hx : ‖x 2‖ < s) (h : ‖y - x‖ < s) : ‖y 2‖ < s :=
  um_pass_lt ((norm_le_pi_norm (y - x) 2).trans_lt h) hx

theorem area_lift (t x) : area (lift t x) = area x := by
  simp [area, lift, asymptoticUnitVec]

variable [EmissionCurve]

/-- The `s`-ribbon: physical points obtained by charting heights of sharp norm `< s`. -/
def Near (s : ℝ) (x : AsymptoticVector3) : Prop := ∃ y, ‖y 2‖ < s ∧ chart y = x

/-- Sufficient clearance from the cut to work naively on an open ball. -/
structure ClearSpace (s : ℝ) (x : AsymptoticVector3) : Prop where
  lo : skirt ≤ s
  hi : s ≤ 1
  apart : ¬ Near s x

theorem domain_iff : x ∈ Shoal.domain ↔ x ∈ ChamberSolution.outside :=
  ⟨fun h z e => h ⟨z, e⟩, fun h ⟨z, e⟩ => h z e⟩

theorem ClearSpace.pos (h : ClearSpace s x) : 0 < s := skirt_pos.trans_le h.lo

theorem Near.mono {r} (h : Near r x) (hle : r ≤ s) : Near s x :=
  h.imp fun _ ⟨hy, e⟩ => ⟨hy.trans_le hle, e⟩

theorem ClearSpace.away (h : ClearSpace s x) : ¬ Near skirt x :=
  fun hx => h.apart (hx.mono h.lo)

theorem ClearSpace.out (h : ClearSpace s x) : x ∈ ChamberSolution.outside :=
  fun z e => h.apart ⟨Gap.coord z 0, norm_zero.trans_lt h.pos, e⟩

variable [Params] [Props]

theorem Center.gap_ne (hx : Center x) (h : x ∈ ChamberSolution.outside) : rimGap x ≠ 0 :=
  (EmissionCurve.domain_iff hx.wider).mp (domain_iff.mpr h)

theorem Near.of_ball (hn : Near s x) (hs : s ≤ 1) (hz : z ∈ ball x s) : Near s z := by
  obtain ⟨y, hy, rfl⟩ := hn
  have h : ‖chart y - z‖ < s := um_symm_lt (mem_ball_iff_norm.mp hz)
  obtain ⟨w, rfl, hw⟩ := Track.cover (hy.trans_le hs) z (h.trans_le hs)
  exact ⟨w, height_close hy (hw.trans_lt h), rfl⟩

theorem ClearSpace.of_ball (h : ClearSpace s x) (hy : y ∈ ball x s) : ClearSpace s y :=
  ⟨h.lo, h.hi, fun hn => h.apart (hn.of_ball h.hi (mem_ball_comm.mp hy))⟩

private theorem inner_move (h : ClearSpace s x) (hy : y ∈ ball x s)
    (hi : inner x) : inner y := by
  have cen z (hz : z ∈ ball x s) : Center z :=
    Center.of_close hi.1 ((mem_ball_iff_norm.mp hz).le.trans (h.hi.trans one_edge))
  refine ⟨cen _ hy, lt_of_not_ge fun hg => ?_⟩
  let f (t : 𝓡) := x + t • (y - x)
  have ni : NearlyInternalOn (fun t => rimGap (f t)) (uIcc 0 1) :=
    regular_rimGap.ni.after ((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _)))
  have z : (0 : 𝓡) ∈ uIcc (rimGap (f 0)) (rimGap (f 1)) := by
    simp only [f, zero_smul, add_zero, one_smul, add_sub_cancel]
    exact mem_uIcc_of_le hi.2.le hg
  obtain ⟨t, ht, e⟩ := ni.ivt z
  have hb : f t ∈ ball x s := seg_ball hy (by rwa [uIcc_of_le zero_le_one] at ht)
  exact (cen _ hb).gap_ne (h.of_ball hb).out e

theorem ClearSpace.inner_ball (h : ClearSpace s x) (hy : y ∈ ball x s) :
    inner y ↔ inner x :=
  ⟨inner_move (h.of_ball hy) (mem_ball_comm.mp hy), inner_move h hy⟩

theorem bore_inner (h : inner x) : x ∈ Bore.bore :=
  EmissionCurve.core_inside (Center.wider h.1) h.2

private theorem inner_chart (hy : ‖y 2‖ < 1) {i : Side} (hi : Gap.onSide i 0 (y 2)) :
    inner (chart y) ↔ Center (chart y) ∧ i = Side.inner := by
  rw [inner, Center, and_congr_right_iff]
  intro hc
  rw [rimGap_neg, rimSide_chart hy (Center.wider hc) hi]

private theorem near_area (hx : Center x) (hs : skirt ≤ s) (hs' : s ≤ 1) (hn : Near s x) :
    ‖1 / 2 - area x‖ < s := by
  obtain ⟨y, hy, rfl⟩ := hn
  have hy' := hy.trans_le hs'
  have hc := EmissionCurve.core_of_chart hy' hx.wider
  rw [EmissionCurve.chart_core hc hy', area_polar _ _ (by positivity)]
  exact um_symm_lt (EmissionCurve.area_buffer hc hy
    ((show scalePowerNorm (-0.65) < skirt by trop []).trans_le hs) hs')

theorem Near.bore (hn : Near skirt x) (hx : Center x) : x ∈ Bore.bore :=
  ⟨.of_le (area_nonneg x), .of_dist'
    ((near_area hx le_rfl skirt_lt.le hn).le.trans (by unfold PhysicalExtension.depth; trop []))⟩

/-- Getting clearance from a radial buffer inside the central bore,
using the smallness of the radius offset. -/
private theorem inside (hx : Center x) {d : 𝓡} (hd : 0 ≤ d)
    (hs : skirt ≤ s) (hs' : s ≤ 1) (h : s ≤ ‖d‖) (ha : area x ≤ 1 / 2 - d) :
    inner x ∧ ClearSpace s x := by
  set a := r (unz (x 2)) ^ 2 / 2
  have small : ‖1 / 2 - a‖ < s :=
    um_symm_lt (EmissionCurve.core_half hx.wider
      ((show scalePowerNorm (-0.65) < skirt by trop []).trans_le hs) hs')
  have large : s ≤ ‖1 / 2 - area x‖ := h.trans (norm_mono hd (le_sub_comm.mp ha))
  refine ⟨⟨hx, sub_neg.mpr (lt_of_not_ge fun he => ?_)⟩, hs, hs', fun hn => ?_⟩
  · exact small.not_ge (h.trans (norm_mono hd (le_sub_comm.mp (he.trans ha))))
  · exact large.not_gt (near_area hx hs hs' hn)

theorem heart_clear (hx : x ∈ heart) : inner x ∧ ClearSpace skirt x :=
  inside hx.2 (by positivity) le_rfl skirt_lt.le (by trop []) hx.1.le

theorem heart_unit (hx : x ∈ heart) (ha : area x ≤ 1 / 4) : ClearSpace 1 x :=
  (inside hx.2 (show (0 : 𝓡) ≤ 1 / 4 by norm_num) skirt_lt.le le_rfl (by trop [])
    (ha.trans (by norm_num))).2

/-! ### Finding the test ball in either branch -/

omit [EmissionCurve] [Params] [Props] in
private theorem side_stays {i : Side} {h k : 𝓡} (hi : Gap.onSide i 0 h)
    (hb : ‖k - h‖ < ‖h‖) : Gap.onSide i 0 k := by
  cases i
  · exact (sub_lt_iff_lt_add.mp (col_lt (neg_nonneg.mpr (le_of_lt hi))
      (hb.trans_eq (norm_neg _).symm))).trans_eq (neg_add_cancel h)
  · exact (sub_lt_self_iff h).mp (col_lt (le_of_lt hi) (um_symm_lt hb))

/-- Through the near zone, either side is available for old
vacuum measurements on a big enough ball. -/
theorem Near.test (hn : Near skirt x) (i : Side) :
    ∃ a s, feeRadius ≤ s ∧ s < skirt ∧ ‖x - a‖ ≤ s ∧
      ∀ z ∈ ball a s, ∃ w, ‖w 2‖ < skirt ∧ Gap.onSide i 0 (w 2) ∧ chart w = z := by
  obtain ⟨y, hy, rfl⟩ := hn
  obtain ⟨s, hlo, hs⟩ := exists_between (max_lt fee_lt hy)
  obtain ⟨hf, hm⟩ := max_lt_iff.mp hlo
  obtain ⟨h, he, hi⟩ : ∃ h : 𝓡, ‖h‖ = s ∧ Gap.onSide i 0 h := by
    obtain ⟨d, hd, ed⟩ := exists_col_pos (fee_pos.trans hf)
    cases i
    · exact ⟨-d, (norm_neg _).trans ed, neg_neg_of_pos hd⟩
    · exact ⟨d, ed, hd⟩
  let u := Gap.coord (Gap.label y) h
  have hu : ‖u 2‖ < skirt := he.trans_lt hs
  refine ⟨chart u, s, hf.le, hs, ?_, fun z hz => ?_⟩
  · exact um_trans' ((Track.surface y).trans hm.le) ((Track.surface u).trans he.le)
  · have hd := um_symm_lt (mem_ball_iff_norm.mp hz)
    obtain ⟨w, ew, hw⟩ := Track.cover (hu.trans skirt_lt) z
      (hd.trans (hs.trans skirt_lt))
    have small := hw.trans_lt hd
    exact ⟨w, height_close hu (small.trans hs),
      side_stays hi ((norm_le_pi_norm (w - u) 2).trans_lt (small.trans_eq he.symm)), ew⟩

end Zone

/-!
## Test for the central side in actual vacuum

Glue through the overlap of the beyond region and half-collars. There
the side choice of the half-collar also gives the sign of the fixed
rim gap. Use this only through the central coil.

We need a *nearly internal* test to apply IVT along moving paths.
-/

section Sign

open ChamberSolution EmissionCurve Gap

variable [Scale] [Params] [EmissionCurve]

abbrev tunnel := EmissionCurve.collar (base late)

/-- Displacement from the old cut to an interior level. -/
structure Shift (l : Height) : Prop where
  atCut : tunnel.Cut l
  thin {p} : p ∈ tunnel.base → ∀ z, ‖l (p, z)‖ < skirt

/-- Past the region between the cuts. -/
abbrev past (l : Height) : Set Gap.Spot :=
  tunnel.beyond tunnel.center l

/-- Declarations of side, unambiguous through the center. -/
def color (l : Height) (i : Side) : Set Gap.Spot :=
  (past l ∩ {s | onSide i 0 (rimGap s.2)}) ∪ tunnel.move '' tunnel.half l i

/-- Central and inner for the new cut. -/
def Lit (l : Height) (p : Gap.Panel) (x : AsymptoticVector3) : Prop :=
  Center x ∧ (p, x) ∈ color l .inner

open scoped Classical in
def test (l : Height) (s : Gap.Spot) : 𝓡 := if Lit l s.1 s.2 then -1 else 1

variable {l : Height} {p : Gap.Panel} {x y : AsymptoticVector3} {i : Side}

theorem past_out (hx : (p, x) ∈ past l) : x ∈ ChamberSolution.outside :=
  fun z => hx.2 z _ left_mem_uIcc

theorem past_free (hx : (p, x) ∈ past l) : (p, x) ∈ tunnel.outside l :=
  ⟨hx.1, fun z => hx.2 z _ right_mem_uIcc⟩

theorem tube_height (hy : (p, y) ∈ tunnel.tube) : ‖y 2‖ < 1 := by
  have h : |y 2 - 0| < EmissionCurve.width := hy.2
  rw [sub_zero] at h
  exact (norm_le_of_abs_le h.le).trans_lt skirt_lt

theorem in_tube (hp : p ∈ tunnel.base) (hy : ‖y 2‖ < skirt) :
    (p, y) ∈ tunnel.tube := by
  refine ⟨hp, ?_⟩
  change |y 2 - 0| < EmissionCurve.width
  rw [sub_zero]
  exact col_abs_lt (cpowN_pos _).le hy

theorem Shift.past_of_far (hl : Shift l) (hp : p ∈ tunnel.base) (hx : ¬ Near skirt x) :
    (p, x) ∈ past l := by
  refine ⟨hp, fun z h hh e => hx ⟨coord z h, ?_, e⟩⟩
  exact (dc_norm_step (show h ∈ uIcc 0 (l (p, z)) from hh)).trans_lt (hl.thin hp z)

variable [Props]

theorem valid : tunnel.Valid :=
  Track.valid (open_base open_late)

theorem Shift.open_half (hl : Shift l) (i) :
    OpenRep (tunnel.move '' tunnel.half l i) :=
  valid.open_image (valid.open_half hl.atCut.toLevel i) fun _ h => h.1

theorem Shift.open_past (hl : Shift l) : OpenRep (past l) :=
  valid.open_beyond valid.center hl.atCut

private theorem Shift.open_color (hl : Shift l) (i) : OpenRep (color l i) := by
  have ni : NearlyInternal (fun s : Gap.Spot => rimGap s.2) :=
    regular_rimGap.ni.after NearlyInternalOn.id.snd
  refine (hl.open_past.inter ?_).union (hl.open_half i)
  cases i
  · exact (OpenRep.Iio _).preimage ni
  · exact (OpenRep.Ioi _).preimage ni

private theorem Shift.cover (hl : Shift l) (hx : (p, x) ∈ tunnel.outside l)
    (hc : Center x) : (p, x) ∈ ⋃ i, color l i := by
  rw [mem_iUnion]
  rcases Collar.covered valid hl.atCut hx with h | h | h
  · rcases (hc.gap_ne (past_out h)).lt_or_gt with hi | hi
    · exact ⟨.inner, .inl ⟨h, hi⟩⟩
    · exact ⟨.outer, .inl ⟨h, hi⟩⟩
  · exact ⟨.inner, .inr h⟩
  · exact ⟨.outer, .inr h⟩

private theorem same_choice (hy : (p, y) ∈ tunnel.half l i)
    (hx : (p, chart y) ∈ past l) :
    inner (chart y) ↔ Center (chart y) ∧ i = Side.inner :=
  inner_chart (tube_height hy.1) (Collar.half_shift hx hy).2

theorem lit_past (hx : (p, x) ∈ past l) : Lit l p x ↔ inner x := by
  constructor
  · rintro ⟨hc, ⟨-, h⟩ | ⟨⟨q, y⟩, hy, e⟩⟩
    · exact ⟨hc, h⟩
    · cases e
      exact (same_choice hy hx).mpr ⟨hc, rfl⟩
  · exact fun h => ⟨h.1, .inl ⟨hx, h.2⟩⟩

theorem Shift.lit_half (hl : Shift l) (hy : (p, y) ∈ tunnel.half l i) :
    Lit l p (chart y) ↔ Center (chart y) ∧ i = Side.inner := by
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨hc, ?_⟩
    rcases hs with ⟨hp, hg⟩ | ⟨⟨q, z⟩, hz, e⟩
    · exact ((same_choice hy hp).mp ⟨hc, hg⟩).2
    · exact (valid.half_fiber hl.atCut hy hz e.symm).1
  · rintro ⟨hc, rfl⟩
    exact ⟨hc, .inr ⟨_, hy, rfl⟩⟩

private theorem Shift.not_lit (hl : Shift l) (hx : (p, x) ∈ color l .outer) :
    ¬ Lit l p x := by
  rcases hx with ⟨hp, hg⟩ | ⟨⟨q, y⟩, hy, e⟩
  · rw [lit_past hp]
    exact fun hi => lt_asymm hi.2 hg
  · cases e
    intro h
    cases ((hl.lit_half hy).mp h).2

theorem Shift.test_ni (hl : Shift l) :
    NearlyInternalOn (test l) (tunnel.outside l ∩ {s | Center s.2}) := by
  refine niOn_of_cover hl.open_color (fun s h => hl.cover h.1 h.2) ?_
  intro i
  cases i
  · refine (NearlyInternalOn.const (-1)).congr ?_
    rintro ⟨p, x⟩ ⟨⟨-, hc⟩, h⟩
    exact ite_eq_left (show Lit l p x from ⟨hc, h⟩)
  · refine (NearlyInternalOn.const 1).congr ?_
    rintro ⟨p, x⟩ ⟨-, h⟩
    exact ite_eq_right (hl.not_lit h)

end Sign

/-!
## Harmonic extrapolation of the vacuum estimates

At a radius strictly within a harmonic ball of either vacuum branch,
transfer estimates on any open subball to the corresponding **closed**
ball, with no loss. Indeed Taylor expands strictly beyond that radius:
we can bound the Taylor coefficients sharply from the open ball and
control the error from any slightly larger ball.
-/

section Harmonic

open Metric Filter
open scoped Topology

variable [Scale]

structure Harm (f : AsymptoticVector3 → AsymptoticVector3) (S : Set AsymptoticVector3) : Prop where
  reg : RegularOn f S
  lap : ∀ x ∈ S, clap univ f x = 0

variable {f g : AsymptoticVector3 → AsymptoticVector3}
  {x : AsymptoticVector3} {S S' : Set AsymptoticVector3}

theorem Harm.mono (h : Harm f S) (hs : S' ⊆ S) : Harm f S' :=
  ⟨h.reg.mono hs, fun _ hx => h.lap _ (hs hx)⟩

theorem Harm.const (v : AsymptoticVector3) : Harm (fun _ => v) S :=
  ⟨.const _, fun _ _ => clap_const ..⟩

theorem Harm.sub (hf : Harm f S) (hg : Harm g S) (hs : IsOpen S) :
    Harm (fun y => f y - g y) S := by
  refine ⟨hf.reg.sub hg.reg, fun _ hx => ?_⟩
  have h := hs.mem_nhds hx
  rw [(hf.reg.regAt h).clap_sub (hg.reg.regAt h), hf.lap _ hx, hg.lap _ hx, sub_self]

theorem Harm.scale (hf : Harm f S) (hs : IsOpen S) (c : 𝓡) :
    Harm (fun y => c • f y) S := by
  refine ⟨(RegularOn.const c).smul hf.reg, fun _ hx => ?_⟩
  have h := hf.reg.regAt (hs.mem_nhds hx)
  simpa only [smul_apply, ContinuousLinearMap.id_apply, hf.lap _ hx,
    smul_zero] using h.clap_clm (c • ContinuousLinearMap.id 𝓡 AsymptoticVector3)

theorem Harm.shift (hf : Harm f S) (v : AsymptoticVector3) (hs : MapsTo (· + v) S' S) :
    Harm (fun y => f (y + v)) S' := by
  have e (g : AsymptoticVector3 → AsymptoticVector3) (d) :
      dirDerivWithin univ d (fun y => g (y + v)) = fun y => dirDerivWithin univ d g (y + v) :=
    funext fun _ => dirDerivWithin_comp_add_right ..
  refine ⟨hf.reg.comp (RegularOn.id.add (.const v)) hs, fun y hy => ?_⟩
  unfold clap
  simp only [e]
  exact hf.lap _ (hs hy)

theorem harm_slice {U : Set Gap.Spot} {w : Gap.Water} {p : Gap.Panel}
    (hw : Gap.Fluid Prod.snd U w) (hs : IsOpen S)
    (hu : ∀ y ∈ S, (p, y) ∈ U) : Harm (fun y => (w (p, y)).2) S := by
  let f y := (w (p, y)).2
  have hf : RegularOn f S :=
    (hw.reg.comp ((RegularOn.const p).prod .id) (fun y hy => hu y hy)).snd
  refine ⟨hf, fun x hx => ?_⟩
  have n := hs.mem_nhds hx
  exact (hf.regAt n).clap_vacuum
    (eventually_of_mem n fun _ hy => Gap.harm_div_curl (hw.harm (hu _ hy)))

variable {r R A : ℝ}

private theorem rough (hf : RegularOn f (ball x R)) (hr : 0 < r) (hR : r < R) :
    ∃ B, ∀ y ∈ ball x r, ‖f y‖ ≤ B := by
  obtain ⟨K, hK, h₁, h₂⟩ := exists_kSet_between_balls x hR
  obtain ⟨_, -, hb⟩ := hK.exists_max_norm ⟨x, h₁ (mem_closedBall_self hr.le)⟩ (hf.ni.mono h₂)
  exact ⟨_, fun z hz => hb z (h₁ (ball_subset_closedBall hz))⟩

variable [NearlyInternal.ColKernelTheory]

theorem Harm.jet (hf : Harm f (ball x r)) (hr : 0 < r)
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A) :
    JetBound (closedBall 0 r) f x A :=
  NearlyInternal.cjet_harmonic_vector hr hf.reg hf.lap hb

attribute [local instance] ModelVectorSpace.ultraDist

private theorem across (hf : Harm f (ball x R)) (hr : 0 < r) (hR : r < R)
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ A)
    {y} (hy : ‖y - x‖ ≤ r) : ‖f y‖ ≤ A := by
  -- Fine bound at the center, but only at width r.
  have h := (hf.mono (ball_subset_ball hR.le)).jet hr hb
  -- Now work a bit wider, coarse bound throughout.
  obtain ⟨s, hs, hs'⟩ := exists_between hR
  have hs0 := hr.trans hs
  obtain ⟨B, hB⟩ := rough hf.reg hs0 hs'
  have harm := hf.mono (ball_subset_ball hs'.le)
  have hj z (hz : z ∈ ball x s) : JetBound (closedBall 0 s) f z B := by
    rw [IsUltrametricDist.ball_eq_of_mem hz] at harm hB
    exact harm.jet hs0 hB
  -- Reach y by an increment within the wider jet; small scalar factor for convergence.
  obtain ⟨t, v, hv, ht, hv'⟩ := NormSurj.normalize 𝓡 hs0 (y - x)
  have hlt := ht.trans_lt ((div_lt_one hs0).mpr (hy.trans_lt hs))
  have seg a (ha : a ∈ uIcc 0 t) : x + a • v ∈ ball x s :=
    step_ball_small hs0 hv' ((dc_norm_step ha).trans_lt hlt)
  have htay := harm.reg.tendsto_taylor_open' isOpen_ball
    (show y = x + t • v by rw [← hv, add_sub_cancel]) hlt seg
    (fun a ha => (hj _ (seg a ha)).bound_replicate
      (mem_closedBall_zero_iff.mpr hv'))
  -- The fine bound applies to the terms even at this increment.
  refine le_of_tendsto' htay.norm fun n =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.nonneg fun k _ => ?_
  rw [norm_smul, norm_inv, norm_natCast_col k.factorial_ne_zero, inv_one, one_mul]
  exact h.bound_replicate (mem_closedBall_zero_iff.mpr hy) k

/-- Estimate on any open subball gives sharp jets on the closed subball. -/
theorem Harm.transfer (hf : Harm f (ball x R)) (hr : 0 < r) (hR : r < R)
    {y} (hy : ‖x - y‖ ≤ r) (hb : ∀ z ∈ ball y r, ‖f z‖ ≤ A) :
    JetBound (closedBall 0 r) f x A := by
  refine (hf.mono (ball_subset_ball hR.le)).jet hr (fun z hz => ?_)
  have h : y ∈ ball x R := mem_ball_iff_norm.mpr ((um_symm hy).trans_lt hR)
  rw [IsUltrametricDist.ball_eq_of_mem h] at hf
  exact across hf hr hR hb (um_trans (mem_ball_iff_norm.mp hz).le hy)

end Harmonic


section Bridge

open Metric Filter ChamberSolution EmissionCurve Gap
open scoped Topology

theorem cap_ball [Scale] {s} (hs : feeRadius ≤ s) : Late.cap ⊆ closedBall 0 s := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_trans hx hs

variable [Scale] [Params] [EmissionCurve]

def wet (f : Water) (p : Gap.Panel) (x : AsymptoticVector3) := (f (p, x)).2

/-! ### Branch worlds -/

/-- Descend through the chart and work in physical coordinates. -/
private def branch (V : Gap.Vacuum) (i : Side) : Water :=
  V.2 i ∘ Function.invFunOn tunnel.move tunnel.tube

variable {V : Gap.Vacuum} {l : Height} {v : Water}
  {p : Gap.Panel} {i : Side} {x y : AsymptoticVector3}

section
variable [Props]

private theorem branch_eq (g : tunnel.Good V) {s : Gap.Spot} (hs : s ∈ tunnel.tube) :
    branch V i (tunnel.move s) = V.2 i s := by
  have aux : ∀ t ∈ tunnel.tube, tunnel.move t = tunnel.move s → V.2 i t = V.2 i s := by
    rcases s with ⟨p, x⟩
    rintro ⟨q, y⟩ hy e
    have eq : q = p := congrArg Prod.fst e
    subst q
    obtain ⟨hl, he⟩ := (valid.chart_eq_iff hy hs).mp (congrArg Prod.snd e)
    exact g.per i hy hs hl he
  obtain ⟨ht, e⟩ := Function.invFunOn_pos (mem_image_of_mem tunnel.move hs)
  exact aux _ ht e

private theorem branch_harm (g : tunnel.Good V) (hp : p ∈ tunnel.base)
    (hn : Near skirt x) : Harm (wet (branch V i) p) (ball x skirt) := by
  have hb : Fluid _ _ (branch V i) :=
    valid.fluid valid.open_tube Subset.rfl
      ((g.branch i).congr valid.open_tube.isOpen fun _ hs => branch_eq g hs)
  refine harm_slice hb isOpen_ball ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ := hn.of_ball skirt_lt.le hz
  exact mem_image_of_mem tunnel.move (in_tube hp hy)

private theorem branch_germ (hl : Shift l) (g : tunnel.Good V)
    (hv : tunnel.Refilled V l v) (hy : (p, y) ∈ tunnel.half l i) :
    wet v p =ᶠ[𝓝 (chart y)] wet (branch V i) p := by
  have c : Continuous (fun z : AsymptoticVector3 => (p, z)) := continuous_const.prodMk continuous_id
  filter_upwards [c.continuousAt.eventually ((hl.open_half i).isOpen.mem_nhds
    (show (p, chart y) ∈ _ from ⟨_, hy, rfl⟩))]
  rintro z ⟨s, hs, e⟩
  have h : v (tunnel.move s) = V.2 i s := hv.good.agree hs.1 hs.2
  unfold wet
  rw [← e, h, branch_eq g hs.1]

private theorem branch_old (g : tunnel.Good V) (hp : p ∈ tunnel.base)
    (hy : ‖y 2‖ < skirt) (hi : onSide i 0 (y 2)) :
    chart y ∈ ChamberSolution.outside ∧ wet (branch V i) p (chart y) = wet V.1 p (chart y) := by
  have ht := in_tube hp hy
  have ne : y 2 ≠ 0 := by cases i; exact ne_of_lt hi; exact (ne_of_lt hi).symm
  have e : V.1 (tunnel.move (p, y)) = V.2 i (p, y) := g.agree ht hi
  exact ⟨((valid.move_outside_iff valid.center ht).mpr ne).2,
    congrArg Prod.snd ((branch_eq g ht).trans e.symm)⟩

theorem Shift.agree (hl : Shift l) (g : tunnel.Good V) (hv : tunnel.Refilled V l v) :
    EqOn v V.1 (past l) :=
  valid.eq_beyond g hl.atCut hv

end

/-! ### Dry model harmonicity -/

variable [Bore.DryFlow]

/-- What we need of the model for this transfer. -/
def Tuning : Prop := ∀ t ∈ late, ∀ q i, Need t q i →
  ∀ S, IsOpen S → (q → S ⊆ Bore.bore) → Harm (i.model t) S

omit [EmissionCurve] in
theorem tuning [FarApart] [Cap.Modulation] [Cap.Ornament] [Bore.DryLaw] [Bore.DryLocal] :
    Tuning := by
  intro t ht q i hi S hs hb
  cases i
  · exact Harm.const _
  · exact Harm.const _
  have hm : t / emissionTimescale ∈ Bore.slow := by
    change emissionTimescale * (t / emissionTimescale) ∈ timeTile.dom
    rw [mul_div_cancel₀ _ Slot.emissionTimescale_pos.ne']
    exact to_emit ht hi.1
  have hd : Harm (fun y => Bore.DryFlow.dry (t / emissionTimescale, y)) Bore.bore :=
    ⟨Bore.DryLaw.sheltered.reg.comp ((RegularOn.const _).prod .id) (fun _ hy => ⟨hm, hy⟩),
      fun _ hy => Bore.DryLocal.harm ⟨hm, hy⟩⟩
  refine ((hd.shift ((U * t) • asymptoticUnitVec 2) ?_).scale hs _).sub (.const _) hs
  intro x hx
  change area (lift t x) ∈ Bore.strip
  rw [area_lift]
  exact hb hi.2 hx

/-- Three-way reading at a point, with a side test. -/
structure Reading (t : 𝓡) (q : Prop) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (r : Set AsymptoticVector3) : Prop where
  zone : q → x ∈ Bore.bore
  jet {i : Signal} : Need t q i → JetBound r (fun y => f y - i.model t y) x (i.fee t)

omit [Params] [EmissionCurve] in
theorem Reading.adjust {t q f g r r'} (h : Reading t q f x r)
    (e : g =ᶠ[𝓝 x] f) (hs : r' ⊆ r) : Reading t q g x r' :=
  ⟨h.zone, fun hi => ((h.jet hi).congr (e.sub .rfl)).mono_set hs⟩

/-- Input for passing to the new cut. -/
structure CutTransferData (l : Height) (V : Gap.Vacuum) (v : Water) : Prop where
  shift : Shift l
  old : tunnel.Good V
  refill : tunnel.Refilled V l v
  faint : ∀ p ∈ tunnel.base, Faint p.1 (wet V.1 p)
  dry : Tuning

/-! ### Away from the ribbon -/

variable [Props] [NearlyInternal.ColKernelTheory]

/-- With clearance, any required model is still required on the open
ball. Can therefore use the old estimates throughout it. -/
theorem CutTransferData.far (h : CutTransferData l V v) (hp : p ∈ tunnel.base)
    {s} (hx : ClearSpace s x) :
    Reading p.1 (inner x) (wet v p) x (closedBall 0 s) := by
  refine ⟨bore_inner, ?_⟩
  intro k hk
  have hm y (hy : y ∈ ball x s) := h.shift.past_of_far hp (hx.of_ball hy).away
  have hv : Harm (wet v p) (ball x s) := harm_slice h.refill.good.physical isOpen_ball
    (fun _ hy => past_free (hm _ hy))
  have hd := h.dry p.1 hp.1 _ _ hk (ball x s) isOpen_ball
    (fun hi _ hy => bore_inner ((hx.inner_ball hy).mpr hi))
  refine (hv.sub hd isOpen_ball).jet hx.pos ?_
  intro y hy
  have e := h.shift.agree h.old h.refill (hm y hy)
  change ‖(v (p, y)).2 - _‖ ≤ _
  rw [e]
  exact h.faint _ hp y (past_out (hm y hy)) k (by rwa [hx.inner_ball hy])

/-! ### Through the near region -/

/-- Near the Rail, for either branch: extrapolate from its test ball
(where again the required model applies, independently of the new
cut, because we are estimating the branch itself). -/
private theorem CutTransferData.on_branch (h : CutTransferData l V v) (hp : p ∈ tunnel.base)
    (hx : Near skirt x) (i : Side) :
    Reading p.1 (Center x ∧ i = Side.inner) (wet (branch V i) p) x Late.cap := by
  obtain ⟨a, s, hfee, hs, ha, ht⟩ := hx.test i
  refine ⟨fun hc => hx.bore hc.1, ?_⟩
  intro k hk
  have le := skirt_lt.le.trans one_edge
  have hv := branch_harm (i := i) h.old hp hx
  have hd := h.dry _ hp.1 _ _ hk _ isOpen_ball
    (fun hc _ hy => (hx.of_ball skirt_lt.le hy).bore
      (hc.1.of_close ((mem_ball_iff_norm.mp hy).le.trans le)))
  refine ((hv.sub hd isOpen_ball).transfer (fee_pos.trans_le hfee) hs ha ?_).mono_set
    (cap_ball hfee)
  intro z hz
  obtain ⟨y, hy, hi, rfl⟩ := ht z hz
  have hd' : ‖chart y - x‖ ≤ edge :=
    (um_trans' (mem_ball_iff_norm.mp hz).le ha).trans (hs.le.trans le)
  obtain ⟨ho, e⟩ := branch_old h.old hp hy hi
  rw [e]
  exact h.faint _ hp _ ho k (by rwa [inner_chart (hy.trans skirt_lt) hi, center_iff hd'])

/-! ### Conclusion -/

/-- Reading off-film (even off-cut) with the new side test.
Away from the Rail use clearance; near it use extrapolation
for the appropriate branch. -/
theorem CutTransferData.transfer (h : CutTransferData l V v) (hx : (p, x) ∈ tunnel.outside l) :
    Reading p.1 (Lit l p x) (wet v p) x Late.cap := by
  by_cases hn : Near skirt x
  · obtain ⟨y, hy, rfl⟩ := hn
    have ht := in_tube hx.1 hy
    obtain ⟨i, hi⟩ := valid.exists_half h.shift.atCut ht hx
    rw [h.shift.lit_half hi]
    exact (h.on_branch hx.1 ⟨y, hy, rfl⟩ i).adjust
      (branch_germ h.shift h.old h.refill hi) Subset.rfl
  · rw [lit_past (h.shift.past_of_far hx.1 hn)]
    exact (h.far hx.1 ⟨le_rfl, skirt_lt.le, hn⟩).adjust .rfl (cap_ball fee_lt.le)

/-- Reading deep in the core with improved width. -/
theorem CutTransferData.core (h : CutTransferData l V v) (hp : p ∈ tunnel.base) (hx : x ∈ heart) :
    Reading p.1 True (wet v p) x (Late.width x) := by
  obtain ⟨hi, hc⟩ := heart_clear hx
  rw [← eq_true hi]
  by_cases ha : area x ≤ 1 / 4
  · refine (h.far hp (heart_unit hx ha)).adjust .rfl ?_
    rintro z (hc | hw)
    · exact cap_ball (fee_lt.trans skirt_lt).le hc
    · rw [mem_closedBall, dist_zero_right]
      exact hw.1
  · refine (h.far hp hc).adjust .rfl ?_
    rintro z (hc | hw)
    · exact cap_ball fee_lt.le hc
    · exact False.elim (ha hw.2)

end Bridge

end HarmonicTransfer.Guard.Late

end

end OAI.MathematicalPhysics.NavierStokes
