module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Credentials
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Reading
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Binding
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Matting
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology

/-!
## Early GT joint book earns silken fees through activation
-/

@[expose] public section

variable [Scale]

open Activation Tests CapsuleExposure ReturnCalibration
open scoped FastCol

variable [p : Params]

open StableCascade in
/-- The fixed spatial probes used for clean aperture through activation. -/
def stars : Set AsymptoticVector3 := {x | ‖ns (Ex.ap - 2 * Ex.side)‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖Rc‖}

abbrev low := Real.exp (-p.S 208)

variable [Width] [Gates] [Cuts]
variable [Screens] [Engine] [WakeConstruction.Palette]
variable [Repinning.Base] [Coupon] [AmbientField.StageMaps]

/-- Darkness of the tape at the movement endpoints needed
downstream. The start rest is **within** the movement. -/
structure Edges (f : Fax.X) : Prop where
  start {t} : t ≤ 0.132 → SmTime.trace f t = 0
  finish {t} : 0.18 ≤ t → SmTime.trace f t = 0

class Joined : Prop where
  clip {x a b c M} : Stamp x → Aura.Trio sunrise a b c M → Engine.run.Ok (M, env x) →
    Edges (a + b + c) ∧ ∀ y ∈ stars,
      SilkFee 0.130 limit low
        (fun t => screen (a + b + c + Engine.run.out (M, env x)) t y)
        (Aura.budget .early)

end

/-! ## Going through a seam -/

section
open Aura ReturnCalibration
open scoped FastVector FastCol

variable [Scale] [Params]

/-- A chamber log with fees, ambient copy, and tape agreement on stars. -/
structure Passage (w : Reel) (g : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (f : CapsuleExposure.Fax.X) : Prop where
  logs : Logs w
  fees : Fees w (budget .early) groundNu 1
  per : w.L = AmbientField.P
  sky : Copies (Hyper.mk w.a) (Hyper.mk w.b) w.H (fun t => g t.col)
  tape {t} : Hyper.mk t ∈ Ico (Hyper.mk w.a) (Hyper.mk w.b) → ∀ {x X}, VRep x X → X ∈ stars →
    VRep (fun i => w.echo (clearance .early) i (t i) (x i)) (screen f (Hyper.mk t) X)

variable {w z : Reel} {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {f f' : CapsuleExposure.Fax.X}

omit [Scale] [Params] in
private theorem joined_or (ab : w.b = z.a)
    {t} (ht : t ∈ Ico (Hyper.mk w.a) (Hyper.mk z.b)) :
    t ∈ Ico (Hyper.mk w.a) (Hyper.mk w.b) ∨ t ∈ Ico (Hyper.mk z.a) (Hyper.mk z.b) := by
  rw [ab]
  exact (lt_or_ge t (Hyper.mk z.a)).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)

variable [Moment]

theorem Passage.seam (h : Passage w g f) (k : Passage z g f')
    (ab : w.b = z.a)
    (jump : ∀ x : RepresentativeSequence R3, Rapid fun i => w.J i (w.b i) (x i) - z.J i (z.a i) (x i))
    (after : ∀ t, Hyper.mk w.b ≤ t → SmTime.trace f t = 0)
    (before : ∀ t, t < Hyper.mk w.b → SmTime.trace f' t = 0) :
    Passage (w.join z) g (f + f') := by
  have L := h.per.trans k.per.symm
  have e : w.adjacent z := holds_of_all (fun _ => ⟨congrFun ab _, congrFun L _⟩)
  refine ⟨Moment.joinLogs h.logs k.logs e jump, Moment.joinFees h.fees k.fees e, h.per, ?_, ?_⟩
  · intro t ht x X hx
    rcases joined_or ab ht with ht | ht
    · refine (h.sky ht hx).congr ?_
      filter_upwards [raw_Ico.mp ht] with i hi
      simp only [Reel.join, ite_eq_left hi.2]
    · refine (k.sky ht hx).congr ?_
      filter_upwards [raw_Ico.mp ht] with i hi
      simp only [Reel.join, ab, ite_eq_right hi.1.not_gt]
  · intro t ht x X hx hX
    rw [screen, map_add, MCad.add_apply]
    rcases joined_or ab ht with ht | ht
    · rw [before _ ht.2, add_zero]
      refine (h.tape ht hx hX).congr ?_
      filter_upwards [raw_Ico.mp ht] with i hi
      simp only [Reel.echo, Reel.join, ite_eq_left hi.2]
    · rw [after _ (by rw [ab]; exact ht.1), zero_add]
      refine (k.tape ht hx hX).congr ?_
      filter_upwards [raw_Ico.mp ht] with i hi
      simp only [Reel.echo, Reel.join, ab, L, ite_eq_right hi.1.not_gt]

theorem Passage.collect [HarmonicTransfer.FarApart] (h : Passage w g f) {a b : Hyper ℝ}
    (left : Hyper.mk w.a = a) (right : Hyper.mk w.b = b) (d : Short a b)
    (weather : Warp a b low (budget .early)⁻¹ (fun t => g t.col)) :
    ∀ y ∈ stars, SilkFee a b low (fun t => screen f t y) (budget .early) := by
  subst a b
  obtain ⟨_, copy, k⟩ := (Moment.collect h.logs h.fees rfl rfl d main_terms h.sky weather).paid
  intro y hy
  apply (k.slice (x := y) (by tfast) (by tfast)).congr d.toSpan
  intro t ht
  obtain ⟨x, hx⟩ := VRep.exists_rep y
  rw [← Hyper.mk_seq t] at ht ⊢
  exact (h.tape ht hx hy).eq (copy ht hx)

end

/-!
## Star-shell clearance through early activation

On the probes used in GT we can keep using a larger
clearance radius across the activation seam.
-/

section

variable [Scale]

open Activation PhysicalCascade Metric
open scoped FastVector FastCol

variable [p : Params] [HarmonicTransfer.FarApart]

theorem outer {x X} (hx : VRep x X) (h : X ∈ stars) :
    Ev i, ‖x i‖ + 1 ≤ AmbientField.P i / 2 := by
  have ha : Fee (fun i => ‖x i‖) ‖HarmonicTransfer.Rc‖ :=
    (Fee.ofRep hx.rep.cmag).mono (by simpa [norm_cmag] using h.2)
  obtain ⟨_, hr, k⟩ := (ha.add (Fee.fixed 1)).const_mul 2
  filter_upwards [hr.eventually_lt (r := p.S 218)
    (k.trans_lt (max_lt (by tfast) (by tfast)))] with i hi
  exact (le_div_iff₀' (by norm_num)).mpr ((le_abs_self _).trans hi.le)

theorem inner {x X} (hx : VRep x X) (h : X ∈ stars) :
    Ev i, 2 * dRad i + 1 ≤ ‖x i‖ := by
  by_contra hn
  have hp := (((Fee.power (Ex.N * p.S 232)).const_mul 2).add (Fee.fixed 1)).of_norm_le
    ((holds_not.mpr hn).mono fun _ he => le_of_not_ge he)
  exact (h.1.trans (hp.vec hx)).not_gt (max_lt (by tfast) (by tfast))

variable [Almanac]

omit [HarmonicTransfer.FarApart] in
theorem barely {i t w f} [Stamped i]
    (h : R.Marks i w f) (ht : t ∈ R.life i) (hu : t ≤ 0.30) (x : R3)
    (hl : 2 * dRad i + 1 ≤ ‖x‖) (hr : ‖x‖ + 1 ≤ AmbientField.P i / 2)
    (y) (hy : y ∈ closedBall x 1) : ‖w t y‖ ≤ chilly 0.011 i := by
  have hw : t ∈ wakes i := ⟨le_trans (by norm_num) ht.1, ht.2⟩
  have hd := Stamped.rounds hw (hu.trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (scalePower_pos ..).le)))
  rw [mem_closedBall, dist_eq_norm] at hy
  apply h.paid t ht
  · intro j
    refine (PiLp.norm_apply_le y j).trans (le_trans ?_ hr)
    linarith [norm_sub_norm_le y x]
  · rw [hd]
    refine max_le (by norm_num) ((min_le_right _ _).trans ?_)
    have : 2 ≤ ‖y‖ / dRad i := by
      apply (le_div_iff₀ (scalePower_pos _ _)).mpr
      rw [norm_sub_rev] at hy
      linarith [norm_sub_norm_le x y]
    linarith

variable [Classic] [KernelTheory]

theorem clear {w : Take.Movie} {f : Take.Fax} (h : Ev i, R.Marks i (w i) (f i))
    {r t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ R.life i) (hu : Ev i, t i ≤ 0.30)
    {x X} (hx : VRep x X) (he : X ∈ stars) (hr : Ev i, r i ∈ Ioc 0 1) :
    Rapid (fun i => biotSavart (r i) (w i (t i)) (x i)) := by
  refine ((PolyGrowth.const (shellC 3 * newtonC * 1)).mul_rapid
    (rapid_chilly (a := 0.011) (by norm_num))).mono ?_
  filter_upwards [h, ht, hu, inner hx he, outer hx he, hr, Classic.good]
    with i hi hti hui hl hg hr' _
  exact (norm_biotSavart_seen one_pos (.inl ⟨hr'.1, by linarith [hr'.2]⟩)
    (barely hi hti hui _ hl hg)).trans (le_abs_self _)

end

/-!
## GT reading through the activation seam

The joins give low prices and exact readings of model tapes on
the part needed early; we need not restrict internal echoes
away from that region.
-/

section

open Activation PhysicalCascade Chamber Main ReturnCalibration Tests CapsuleExposure Cage Aura
open scoped FastVector FastCol ContDiff

section
variable [Scale] [p : Params]

section
variable [Cuts] [Cuts.OK]

public theorem limit_moderate : limit.Moderate :=
  moderate_tb.add ((Hyper.moderate_ofNat 2).mul moderate_margin)

public theorem limit_col : limit.col = tb.col + 2 * margin.col := by
  rw [limit, moderate_tb.col_add ((Hyper.moderate_ofNat 2).mul moderate_margin),
    (Hyper.moderate_ofNat 2).col_mul moderate_margin, Hyper.col_ofNat]

public theorem limit_pos : 0.18 < limit.col := by
  have ht : 0.18 ≤ tb.col := by
    rw [← Hyper.col_ofScientific]
    exact (Hyper.moderate_ofScientific ..).col_le moderate_tb tb_lower.le
  rw [limit_col, rep_margin.col]
  exact ht.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num) (cpowN_pos _)))

public theorem limit_span : Span 0.130 limit :=
  ⟨Hyper.moderate_ofScientific .., limit_moderate,
    by rw [Hyper.col_ofScientific]; exact lt_trans (by norm_num) limit_pos⟩

public theorem limit_short : Short 0.130 limit where
  toSpan := limit_span
  unit := by
    refine le_trans (norm_mono (sub_nonneg.mpr limit_span.pos.le)
      (b := 1) ?_) norm_one.le
    have : limit.col ≤ 0.30 := by
      rw [← Hyper.col_ofScientific]
      exact limit_moderate.col_le (Hyper.moderate_ofScientific ..)
        (limit_lt_right.le.trans (sub_le_self _ margin_pos.le))
    rw [Hyper.col_ofScientific]
    linarith

end

section
variable [Screens] [Engine] [Pace]

public theorem warm {x} (h : Engine.run.Ok x) {t} (ht : t < 0.18) :
    SmTime.trace (Engine.run.out x) t = 0 :=
  (Pace.timed (x := RegularStages.Dot.rest x) ⟨h, rfl⟩).val (fun he => ht.not_ge he.1)

end

abbrev dot : RepresentativeSequence ℝ := fun _ => 0.18

omit [Scale] p in
theorem dot_eq : Hyper.mk dot = 0.18 := Hyper.std_ofScientific ..

theorem nu_raw : Represents (vpow (-2)) groundNu := by
  rw [groundNu, pow_two, ← cpowN_add, ← cpowN_neg, vpow]
  rw [show Expo.visc * -2 = -(Expo.visc + Expo.visc) by ring]
  exact represents_cpowN _

section
variable [Overture] [Screens] [Width] [Gates] [WakeConstruction.Palette] [Crest] [Hush]

/-- Crest from the compiler ⇒ first Passage. The three movements
all play against the same raw book. Keep the edge credential
matching the activation data (for joining). -/
theorem first {a b c M g} (h : Trio sunrise a b c M)
    (hg : AmbientField.Records g (fun _ => Icc 0.13 0.18) (fun i => (Overture.main i).H)) :
    ∃ w, Passage w g (a + b + c) ∧ Hyper.mk w.a = 0.130 ∧ w.b = dot ∧
      Edges (a + b + c) ∧
      Edge (fun i => w.J i (w.b i)) M := by
  obtain ⟨w, hw, ha, hb, hc, he⟩ := Crest.main h rfl (fun _ => 0) Represents.zero
  have tail := (piece hb).1.add (piece hc).1
  have play := (piece ha).1.add tail
  rw [← add_assoc] at play
  simp only [Concert.Movement.start, Concert.Movement.finish, Hyper.std_ofScientific] at play tail
  rw [show (0.180 : Hyper ℝ) = 0.18 by norm_num] at play
  rw [show (0.180 : ℝ) = 0.18 by norm_num] at hw
  have left : Hyper.mk w.a = 0.130 := by rw [hw.start]; exact Hyper.std_ofScientific ..
  have right : Hyper.mk w.b = 0.18 := by rw [hw.finish]; exact dot_eq
  rw [show (0.13 : ℝ) = 0.130 by norm_num] at hg
  have sky := book_sees hw Represents.zero le_rfl hg (by norm_num [Concert.Movement.start])
  simp only [bell_zero, add_zero] at sky
  have edges : Edges (a + b + c) := by
    refine ⟨?_, fun ht => play.after ht⟩
    intro t ht
    obtain ⟨k, hk, rfl⟩ := h.entry
    rw [add_assoc, map_add, MCad.add_apply, Hush.rest hk ht,
      tail.before (ht.trans_lt (by norm_num)), zero_add]
  refine ⟨w, ⟨hw.logs, hw.fees, hw.period, sky, ?_⟩, left, hw.finish, edges, he⟩
  intro t ht x X hx _
  rw [left, right] at ht
  exact play.copy ht hx

end

variable [Cuts] [Cuts.OK]

theorem afternoon : Span 0.18 limit :=
  ⟨Hyper.moderate_ofScientific .., limit_moderate,
    by rw [Hyper.col_ofScientific]; exact limit_pos⟩

theorem late_times : Take.Times dot limit.seq := by
  have h := afternoon.lt
  rw [← limit.mk_seq, ← dot_eq] at h
  filter_upwards [limit_seq_le, show (Ev i, 0.18 < limit.seq i) from by transfer i [h]; exact h]
    with i he hi
  exact ⟨le_rfl, hi, he.trans (le_trans (by norm_num) (Age.R.good i).one_lt_last.le)⟩

abbrev Late (t : RepresentativeSequence ℝ) := Ev i, t i ∈ Ico (dot i) (limit.seq i)

omit [Cuts.OK] in
theorem afternoon_leaf {t} (ht : Late t) : Ev i, t i ∈ R.leaf i :=
  ht.mono fun _ hi => Ico_subset_Icc_self hi

variable [Downbeat] [Cloud]

abbrev strip (e : Take.Env) (w : Take.Movie) := Take.reel e w dot limit.seq

structure Dry (e : Take.Env) (g : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  clear : Ev i, (e i).2.1 = 1
  roof : Copies (Hyper.mk dot) (Hyper.mk limit.seq)
    (fun i => (R.load (e i)).H) (fun t => g t.col)

section
variable [Repinning.Base] [Coupon] [AmbientField.StageMaps] [AmbientField.TrajectoryColumnBounds] [Nominal]
variable [AmbientField.TrajectoryColumnBounds.Prices] [AmbientField.TrajectoryColumnBounds.Binding]

/-- Choose raw atmosphere data matching the nominal Col field,
with neutral speed/diffusion factors on the strip. -/
theorem fair {x g} (hx : Stamp x)
    (hg : AmbientField.Records g (fun i => Iic (AmbientField.untilTime i)) Cloud.sky) :
    ∃ e, Represents e (env x) ∧ Dry e g := by
  obtain ⟨e, he, view⟩ := (AmbientField.TrajectoryColumnBounds.Binding.book hx).view
  refine ⟨e, he, view.mono (fun _ hi => by rw [hi.1]), ?_⟩
  intro t ht y Y hy
  have live := raw_Ico.mp ht
  have hu : Ev i, t i ≤ AmbientField.untilTime i := by
    filter_upwards [live, limit_seq_half] with i hi hd using hi.2.le.trans hd
  rw [dot_eq, limit.mk_seq] at ht
  refine (hg (Hyper.projectsTo_mk.mp (afternoon.mod ht).represents) hu hy).congr ?_
  filter_upwards [view, AmbientField.TrajectoryColumnBounds.Prices.match_arm hx, hu, late_times.window live]
    with i hv he hi hw
  rw [← he _ hi, R.load, Load.H_mk, ite_eq_left hw.2, R.read]
  split
  · rw [hv.2.1 _ ⟨hw.1, by assumption⟩]
  · rw [hv.2.2 _ ⟨le_of_not_gt (by assumption), hw.2⟩]

end

variable {e : Take.Env} {w : Take.Movie}
  {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {f : Take.Fax}

omit [Downbeat] [Cloud] in
theorem still {t} (ht : Late t) : Ev i, R.speed (e i) (t i) = 1 := by
  filter_upwards [ht, limit_seq_le] with i hi hu
  rw [R.speed, R.rate, ite_eq_right, add_zero]
  exact fun h => (hi.2.trans_le (hu.trans (by norm_num : (0.30 : ℝ) ≤ 1))).not_ge h.1

variable [Almanac] [KernelTheory]

omit [Cuts.OK] in
theorem fee_vel {i : ℕ} {t} (hi : Take.Read i (e i) (w i) (f i)) (ht : t ∈ R.life i)
    (hl : t ∈ R.leaf i) (x) :
    ‖(strip e w).vel i t x‖ ≤ PhysicalCascade.cash 209 i := by
  have ha := hi.sol.reg.ambient.slice _ ht
  have hw := hi.sol.cx.slice _ ht
  have hv : SpatiallyPeriodic ∞ (AmbientField.P i) ((strip e w).vel i t) :=
    ha.add ((hw.biotSavart hi.sol.pos).smul ((R.load (e i)).σ t))
  exact ((perX_infty_iff.mp hv 1).norm_le hi.sol.pos x).trans (hi.fee.leaf.velocity _ hl)

theorem modest (h : Take.Reads e w f) (he : Dry e g) :
    Fees (strip e w) (budget .early) groundNu 1 := by
  refine ⟨inv_pos.mpr (pow_pos (cpowN_pos _) _), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine nu_raw.congr ?_
    filter_upwards [still (e := e) ht, he.clear] with i hi hw
    change _ = _ * (R.speed _ _ * (e i).2.1)
    rw [hi, hw, mul_one, mul_one]
  · intro t ht
    exact Represents.one.congr ((still ht).mono fun _ => Eq.symm)
  · intro t x ht
    refine (Fee.power (p.S 209)).of_norm_le ?_
    filter_upwards [h, late_times.life ht, afternoon_leaf ht] with i hi hu hl
    exact ((perX_infty_iff.mp (hi.sol.reg.ambient.slice _ hu) 1).norm_le hi.sol.pos _).trans
      (hi.fee.leaf.ambient _ hl)
  · intro t x ht
    refine (Fee.power (p.S 209)).of_norm_le ?_
    filter_upwards [h, afternoon_leaf ht] with i hi hl using hi.fee.leaf.swirl _ hl _
  · intro t x ht
    refine (Fee.power (p.S 209)).of_norm_le ?_
    filter_upwards [h, late_times.life ht, afternoon_leaf ht] with i hi hu hl
      using fee_vel hi hu hl _

variable [Classic] [HarmonicTransfer.FarApart]

theorem second (h : Take.Reads e w f) (he : Dry e g) {j : Fax.X} (hj : Represents f j) :
    Passage (strip e w) g j := by
  refine ⟨h.logs late_times, modest h he, rfl, he.roof, ?_⟩
  intro t ht x X hx hX
  -- Enlarge clearance from activation tape scale.
  refine VRep.iff_represents.mpr ((h.seen late_times hj ht hx).rep.congr_rapid ?_)
  have live := raw_Ico.mp ht
  have hu : Ev i, t i ≤ 0.30 := by
    filter_upwards [live, limit_seq_le] with i hi hu using hi.2.le.trans hu
  have small (r : RepresentativeSequence ℝ) :=
    clear (w := w) (f := f) (r := r) (h.mono fun _ hi => hi.marks)
      (late_times.life live) hu hx hX
  refine ((small _ cavity_terms.hear).sub (small _ main_terms.hear)).congr ?_
  exact holds_of_all (fun _ => (sub_sub_sub_cancel_left _ _ _).symm)

variable [Overture] [AmbientField.Front]
variable [Screens] [Engine] [Chronicle] [Pace]
variable [Width] [Gates] [WakeConstruction.Palette] [Crest] [Hush]
variable [Repinning.Base] [Coupon] [AmbientField.StageMaps] [AmbientField.TrajectoryColumnBounds] [Nominal]
variable [AmbientField.TrajectoryColumnBounds.Prices] [AmbientField.TrajectoryColumnBounds.Binding]

theorem joint [Moment] : Joined where
  clip {x a b c M} hx ht ok := by
    obtain ⟨_, gentle, score, sky⟩ := AmbientField.Front.main
    obtain ⟨z, hz, left, ab, fade, edge⟩ := first ht score
    obtain ⟨_, hm⟩ := exists_represents M
    obtain ⟨_, he, dry⟩ := fair hx sky
    obtain ⟨_, _, h, hf, start⟩ := Take.read ok hm he
    refine ⟨fade, ?_⟩
    -- Joined Passage (edge condition handles the jump).
    refine (hz.seam (second h dry hf) ab ?_ ?_ ?_).collect left limit.mk_seq limit_short ?_
    · intro y
      refine (edge _ hm y).congr ?_
      filter_upwards [start] with i hi
      rw [← hi]; rfl
    · rw [ab, dot_eq]
      exact fun _ => fade.finish
    · rw [ab, dot_eq]
      exact fun _ => warm ok
    · exact (ambient_warp limit_short ⟨main_terms.rate.le, by tfast⟩
        gentle.reg gentle.jet).shrink le_rfl (by tfast)

end

public theorem joinedStep [Moment] [KernelTheory] : WStep
    (Cuts Cuts.OK Downbeat Cloud Almanac Classic HarmonicTransfer.FarApart
      Overture AmbientField.Front Screens Engine Chronicle Pace
      Width Gates WakeConstruction.Palette Crest Hush Repinning.Base
        Coupon AmbientField.StageMaps AmbientField.TrajectoryColumnBounds Nominal
      AmbientField.TrajectoryColumnBounds.Prices AmbientField.TrajectoryColumnBounds.Binding)
    (: Joined) := by
  filter_upwards
  intros
  exact joint

end

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
