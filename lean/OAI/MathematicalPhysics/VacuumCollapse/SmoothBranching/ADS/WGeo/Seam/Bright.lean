module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam.Luma
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof.Shoot

/-!
# Aligning the long metric

From the two wall tests (and Puffer pump properties) to an aligned
yard on the line. See `alignment`.

* `Dawn`: start at a lab offset. Opposite cuts agree to negligible
  error at the wall. Also the cut's spatial source covector (`voice`)
  repeats at consecutive marks to negligible error (`Refrain`);
  we extract this by differencing under small spatial deviations.
* `Noon`: center at the vertices by a normal construction. Covectors
  still repeat thanks to near repetition of the frame used at the vertex.
* Put the marked cut graphs exactly on the empty sheets via
  the `Luma` diffeo (`Palette`). In fact we allow some negative-going
  ones to be placed only to negligible; here the agreement at the wall
  and optical comparison are key. The resulting conormal defects are
  negligible on the north (active time), and exactly zero in the wall
  collar. (`Noon.tender`.)
* Patch away remaining defects to have exact alignment globally. The
  metric thus obtained is `Bright`. Still have repetition of covectors
  since the final patch only changes the cuts by negligible errors.

Compare ADS optical alignment and Y setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix Ultra DiskChart
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ray
open Yard (time)

section

lemma chi_wall (y : S3) : S3.chi y = π/2 ↔ S3.z y = 0 :=
  ⟨fun e => by rw [← S3.cos_chi, e, Real.cos_pi_div_two],
    fun e => by rw [S3.chi, e, Real.arccos_zero]⟩

lemma south_heading (y : S3) : heading (-1) y = -heading 1 y := by
  rw [heading, heading, negOne_inv, inv_one, mul_one, dir_log, dir_log,
    show y * (-1) = -y from ?_, show S3.xyz (-y) = -S3.xyz y from rfl, dir_neg]
  apply Subtype.ext
  exact (mulQ_neg ..).trans (congrArg (fun z : S3 => -z.1) (mul_one y))

def Matched (g : Rep) (j : ℤ) (δ : ℝ) : Prop :=
  ∀ y : S3, S3.z y = 0 →
    |arrival (doubled g) .neg (time j) 1 y -
      arrival (doubled g) .pos (time (-1+j)) 1 y| ≤ δ

lemma from_south (f : Ray.Metric) (t : ℝ)
    (h : Graph f .pos (-1) 0 2.3 (arrival f .pos t (-1)) 0) :
    Graph f .neg 1 1 (π/2) (arrival f .pos t (-1)) 0 := by
  have m {y} (hy : y ∈ annulus 1 1 (π/2)) :
      y ∈ annulus (-1) 0 2.3 ∧ -1 ≠ y := by
    have hh : arc 1 y ∈ Icc 1 (π/2) := hy
    rw [arc_one] at hh
    have hp : 0 < arc (-1) y := (arc_south _).symm ▸ sub_pos.mpr (hh.2.trans_lt half_pi_lt)
    exact ⟨⟨hp.le, (arc_south _).trans_le ((sub_le_sub_left hh.1 π).trans pi_one)⟩,
      arc_zero_iff.not.mp hp.ne'⟩
  refine ⟨h.cont.mono (fun _ hy => (m hy).1),
    fun hy _ => h.diff (m hy).1 (m hy).2, ?_,
    fun hy _ => h.residual (m hy).1 (m hy).2⟩
  intro _ hy _
  have e := h.grad (m hy).1 (m hy).2
  rwa [south_heading, Sense.val, smul_neg, ← neg_smul] at e

lemma blend_error (r a b : ℝ) : |a - blend r a b| ≤ |a - b| := by
  have hd : dimmer r ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  rw [blend, smul_eq_mul, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg hd.1, abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) hd.2

variable {g : Rep} {j : ℤ} {ρ C δ : ℝ}

lemma PolarLamp.south_wall (hg : PolarLamp g) (k : ℤ) {y : S3} (hy : S3.z y = 0) :
    arrival (doubled g) .pos (time k) 1 y = arrival (doubled g) .pos (time k) (-1) y := by
  have e := (chi_wall _).mpr hy
  have e' : arc (-1) y = π/2 := (arc_south y).trans (by rw [e]; ring)
  have a := hg.mirror .pos k y (e'.trans_le half_small)
  rwa [S3.mirror_eq_self_iff.mpr hy, lag, lag, e', arc_one, e, sub_left_inj] at a

lemma Matched.bound [FlowTheory] (hw : Matched g j δ) (hd : 0 ≤ δ) (h : CutRadius ρ C)
    (hm : Mild (doubled g) ρ) (hg : PolarLamp g) (y : S3) (hy : S3.chi y ≤ π/2) :
    |lag g .neg 1 j y - luma g .neg j (S3.log y)| ≤ C * δ := by
  have hu := hy.trans_lt half_pi_lt
  rw [hg.neg j ((S3.rad_log hu).trans_le hy), S3.exp_log hu, S3.rad_log hu]
  rcases le_total (S3.chi y) 1 with hlo|hhi
  · rw [blend_first (hlo.trans (by norm_num)), sub_self, abs_zero]
    exact mul_nonneg h.cpos.le hd
  apply (blend_error ..).trans
  have e : time (-1+j) + 1 * arc (-1) y = time j + (-1) * arc 1 y := by
    rw [arc_south,arc_one,time_add]
    simp only [Yard.time,Int.cast_neg,Int.cast_one]; ring
  rw [lag,lag,Sense.val,Sense.val,e,sub_sub_sub_cancel_right]
  refine h.compare hm zero_le_one half_small hd (by simp : π/2 ∈ ({1,π/2}:Set ℝ))
    ((h.graph hm _ _ _ _ half_small).mono hd)
    ((from_south _ _ (h.graph hm _ _ _ _ le_rfl)).mono hd) ?_ y
    (by change arc 1 y ∈ Icc _ _; rw [arc_one]; exact ⟨hhi,hy⟩)
  intro z hz
  have hz' := (chi_wall z).mp ((arc_one z).symm.trans hz)
  rw [← hg.south_wall _ hz']
  exact hw _ hz'

end

/-- The gauge from aligned coordinates into vertex-normal coordinates. -/
def back (g : Rep) := Function.invFun (align g)

def raw (g : Rep) := get (back g) g

structure Palette (g : Rep) (ρ C : ℝ) : Prop extends Soft g where
  radius : CutRadius ρ C
  mild : Mild (doubled g) ρ
  shiny : Mild (doubled (raw g)) ρ
  fore : Dress (align g) (back g)
  rear : Dress (back g) (align g)
  orient : Oriented (doubled (raw g)) (doubled g) (castDiffeo (back g)) .pos

def spot (g : Rep) (j : ℤ) (s : Sense) (y : S3) : ESU :=
  (arrival (doubled g) s (time j) 1 y,y)

lemma lag_tag (g : Rep) (j : ℤ) (s : Sense) (y : S3) :
    lag g s 1 j y = tag s (spot g j s y) - time j := by
  rw [lag,arc_one]; simp only [spot,tag]; ring

lemma tag_small {g : Rep} {ρ C : ℝ} (h : CutRadius ρ C) (hm : Mild (doubled g) ρ)
    (j : ℤ) (s : Sense) {y : S3} (hy : S3.chi y ≤ 2.3) :
    |tag s (spot g j s y) - time j| ≤ 0.1 := by
  have ha := (arc_one y).trans_le hy
  rw [← lag_tag]
  exact (h.cuts hm s _ ha).error.trans
    ((mul_le_mul h.fine ha (arc_nonneg ..) (by norm_num)).trans (by norm_num))

lemma sphere_chi_one : S3.chi 1 = 0 := (arc_one _).symm.trans (arc_self _)

lemma soft_small : π - 1.2 ≤ 2.3 := (sub_le_sub_left (by norm_num : (1:ℝ) ≤ 1.2) _).trans pi_one

lemma fringe_mid : π/2 < π - 1.3 := by linarith only [Real.pi_gt_three]
lemma fringe_top : π - 1.3 ≤ 2.3 :=
  (sub_le_sub_left (by norm_num : (1:ℝ) ≤ 1.3) _).trans pi_one

namespace Palette

variable {g : Rep} {ρ C : ℝ} (h : Palette g ρ C) {y : S3}
include h

lemma axis (hy : S3.chi y ≤ 0.4) (t : ℝ) : castDiffeo (back g) (t,y) = (t,y) := by
  simpa only [h.vertex hy t] using h.fore.side.cast_leftInverse h.fore.left (t,y)

variable [FlowTheory] [GaugeTheory]

lemma map (j : ℤ) (s : Sense) (hy : S3.chi y ≤ π - 1.3) :
    ∃ y₁ : S3, S3.chi y₁ ≤ π - 1.2 ∧
      (S3.chi y ≤ π/2 → S3.chi y₁ ≤ π/2) ∧
      spot (raw g) j s y = castDiffeo (align g) (spot g j s y₁) := by
  let p := castDiffeo (back g) (spot (raw g) j s y)
  have e : castDiffeo (align g) p = spot (raw g) j s y :=
    h.rear.side.cast_leftInverse h.rear.left _
  have hz : S3.chi p.2 ≤ π - 1.2 := by
    have he := (abs_le.mp (h.travel h.fore.side p)).1
    rw [e] at he
    change _ ≤ S3.chi y - _ at he
    linarith only [he,hy]
  refine ⟨p.2,hz,fun he => chi_north.mpr
    (h.rear.side.cast_side.mpr (chi_north.mp he)), e.symm.trans (congrArg _ ?_)⟩
  have ht := h.radius.gauge (s := s) (s' := s) (t := time j)
    h.shiny h.mild h.orient (one_mul _).symm
    ((arc_one _).trans_le (hy.trans fringe_top))
  rw [h.axis (sphere_chi_one.trans_le (by norm_num))] at ht
  exact Prod.ext (ht ((arc_one _).trans_le (hz.trans soft_small))).symm rfl

lemma lag_pos (j : ℤ) (hy : S3.chi y ≤ π - 1.3) : lag (raw g) .pos 1 j y = 0 := by
  obtain ⟨z,hz,_,e⟩ := h.map j .pos hy
  have u := tag_small h.radius h.mild j .pos (hz.trans soft_small)
  rw [lag_tag,e,h.tag_pos h.fore.side (spot g j .pos z) hz,go,
    schedule_inner (u.trans (by norm_num))]
  change tag _ _ - lag g _ _ _ z - _ = _
  rw [lag_tag]
  ring

lemma lag_neg {j : ℤ} {δ : ℝ} (hd : 0 ≤ δ) (hw : Matched g j δ)
    (hy : S3.chi y ≤ π/2) : |lag (raw g) .neg 1 j y| ≤ C * δ := by
  obtain ⟨z,hz,hn,e⟩ := h.map j .neg (hy.trans fringe_mid.le)
  have u := tag_small h.radius h.mild j .neg (hz.trans soft_small)
  have zp : S3.chi (spot g j .neg z).2 ≤ π/2 := hn hy
  rw [lag_tag,e,h.tag_north zp, flash, label_log (zp.trans_lt half_pi_lt),
    schedule_inner (u.trans (by norm_num)), log_sp, sub_right_comm, ← lag_tag]
  exact hw.bound hd h.radius h.mild h.toPolarLamp _ (hn hy)

end Palette

/-! ## Exact nominal cuts and tones -/

section

variable {f : Ray.Metric} {ρ C : ℝ} {j : ℤ} {s : Sense} {y : S3}

lemma chi_pos_ne (hy : 0 < S3.chi y) : 1 ≠ y :=
  arc_zero_iff.not.mp ((arc_one _).symm ▸ hy.ne')

lemma incl_nonzero (y : S3) : y.1 ≠ 0 := incl_ne (0,y)

lemma unit_limit (y : S3) : Tendsto unit (𝓝 y.1) (𝓝 y) :=
  by simpa only [ContinuousAt,unit_of_sphere] using
    (Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      (cd_unit (k := ∞) contDiffAt_id (incl_nonzero y)).continuousAt :
      Tendsto unit (𝓝 y.1) (𝓝 (unit y.1)))

lemma target_nominal (h : CutRadius ρ C)
    (hy : S3.chi y ∈ Ioo 0 2.3)
    (e : arrival f s (time j) 1 =ᶠ[𝓝 y] chime j s) :
    dTarget f s (time j) 1 y = pitch s y := by
  have u : arrival f s (time j) 1 =ᶠ[𝓝 y] arrival empty s (time j) 1 := by
    filter_upwards [e,S3.continuous_chi.continuousAt.eventually (gt_mem_nhds hy.2)]
      with z he (hz : S3.chi z < _)
    rw [he, h.arrival_empty _ _ ((arc_one z).trans_le hz.le), arc_one]
    rfl
  rw [pitch_heading, ← h.target_empty s (time j) ((arc_one y).trans_le hy.2.le) (chi_pos_ne hy.1)]
  unfold dTarget Ray.frameGrad
  rw [(u.comp_tendsto (unit_limit y)).fderiv_eq]

lemma actual_zero [FlowTheory] (h : CutRadius ρ C) (hf : Mild f ρ)
    (hy : S3.chi y ∈ Ioo 0 2.3) :
    echo (f (arrival f s (time j) 1 y,y)) (dTarget f s (time j) 1 y) = 0 := by
  have a := (h.cuts hf s (time j) ((arc_one y).trans_le hy.2.le)).residual
    (chi_pos_ne hy.1) hf.good
  rwa [defect, conormal, vecT_eq_tx] at a

lemma tone_nominal [FlowTheory] (h : CutRadius ρ C) (hf : Mild f ρ)
    (hy : S3.chi y ∈ Ioo 0 2.3)
    (e : arrival f s (time j) 1 =ᶠ[𝓝 y] chime j s) :
    tone f j s y = 0 := by
  rw [tone, ← target_nominal h hy e, ← e.self_of_nhds]
  exact actual_zero h hf hy

lemma lag_eq (g : Rep) (j : ℤ) (s : Sense) (y : S3) :
    lag g s 1 j y = arrival (doubled g) s (time j) 1 y - chime j s y := by
  rw [lag,arc_one,chime]

variable [FlowTheory] [GaugeTheory] {g : Rep} (h : Palette g ρ C)
include h

lemma Palette.tonal (j : ℤ) (hy : S3.chi y ∈ Ioo 0 (π-1.3)) :
    tone (doubled (raw g)) j .pos y = 0 := by
  apply tone_nominal h.radius h.shiny ⟨hy.1,hy.2.trans_le fringe_top⟩
  filter_upwards [S3.continuous_chi.continuousAt.eventually (gt_mem_nhds hy.2)]
    with z (hz : S3.chi _ < _)
  exact sub_eq_zero.mp ((lag_eq ..).symm.trans (h.lag_pos j hz.le))

lemma Palette.collar
    (ho : ∀ p, doubled (raw g) (ESU.opposite p) = doubled (raw g) p) :
    Patch.CollarOK (raw g) := by
  intro j s y hy
  have hh : S3.chi y ∈ Ioo 0 π :=
    ⟨lt_of_lt_of_le (by norm_num) hy.1,hy.2.trans_lt half_pi_lt⟩
  rw [← tone_north _ _ _ (chi_north.mp hy.2)]
  cases s with
  | pos => exact h.tonal _ ⟨hh.1,hy.2.trans_lt fringe_mid⟩
  | neg =>
    rw [tone_minus ho hh]
    exact h.tonal _ (by
      rw [chi_minus]; exact ⟨sub_pos.mpr hh.2,
        sub_lt_sub_left (lt_of_lt_of_le (by norm_num) hy.1) _⟩)

end

/-! ## Differencing arrival estimates on small neighborhoods

Uniform second derivative bounds permit differentiation with dust error,
even if we only have a dust estimate on a neighborhood the size of some
power of m.
-/

abbrev middle : Set ℝ := Ioo 0.1 2.3

lemma apart_ne {q y : S3} (ha : arc q y ∈ middle) : q ≠ y :=
  arc_zero_iff.not.mp ((show (0:ℝ) < 0.1 by norm_num).trans ha.1).ne'

def baseline (s : Sense) (x : CutArgs) : ℝ :=
  x.1 + s.val * arc (unit x.2.1) (unit x.2.2)

lemma baseline_cd [CutTheory] (s : Sense) (t : ℝ) {q y : S3}
    (ha : arc q y ∈ middle) : ContDiffAt ℝ 2 (baseline s) (t,q.1,y.1) := by
  obtain ⟨_,_,h⟩ := CutTheory.radius
  apply ((h.empty_cut s t ha.2.le).cd (apart_ne ha)).congr_of_eventuallyEq
  have e : Tendsto (fun x : CutArgs => arc (unit x.2.1) (unit x.2.2)) (𝓝 (t,q.1,y.1)) (𝓝 (arc q y)) := by
    refine (continuous_arc.tendsto (q,y)).comp (f := fun x : CutArgs => (unit x.2.1,unit x.2.2)) ?_
    exact (((unit_limit q).comp (continuousAt_id (x := (t,q.1,y.1))).snd.fst).prodMk_nhds
        ((unit_limit y).comp (continuousAt_id (x := (t,q.1,y.1))).snd.snd))
  filter_upwards [e.eventually (gt_mem_nhds ha.2)] with z (hz : _ < _)
  exact (h.arrival_empty s _ hz.le).symm

def listen (f : Ray.Metric) (s : Sense) (t : ℝ) (x : CutArgs) : ℝ :=
  liftError f s ((t,0,0) + x) + baseline s x

lemma listen_arrival (f : Ray.Metric) (s : Sense) (t : ℝ) (q y : S3) :
    listen f s t (0,q.1,y.1) = arrival f s t q y - t := by
  simp [listen,liftError,baseline,liftArrival]
  ring

def Clear (f : Hy Ray.Metric) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → Ev (Mild f ρ)

lemma clear_empty : Clear empty :=
  fun _ h => .of_forall (Mild.empty.mono h.le)

section
variable [Request] [Design] [Scene]

namespace Clear

variable [CutTheory] {f : Hy Ray.Metric} (hf : Clear f)
  {q y : Hy S3}

include hf

lemma error (s : Sense) (t : Hy ℝ) (ha : Ev (arc q y ∈ middle)) :
    JetAt coin 2 1 (liftError f s) (t,q.1,y.1) := by
  obtain ⟨_,_,h⟩ := CutTheory.radius
  obtain ⟨ρ,C,hp,_,hC⟩ := CutTheory.jets 0.1 (by norm_num)
  apply JetAt.of_bound (.const (C*ρ))
  filter_upwards [hf _ h.pos,hf _ hp,ha] with i hm hm' ha
  exact ⟨((h.cuts hm s _ ha.2.le).cd (apart_ne ha)).sub (baseline_cd s _ ha),
    hC hm' le_rfl s _ ⟨ha.1.le,ha.2.le⟩⟩

variable {Q Y : S3}

lemma jet (s : Sense) (t : Hy ℝ) (ha : arc Q Y ∈ middle)
    (hq : Near (𝓝 Q) q) (hy : Near (𝓝 Y) y) :
    JetAt coin 2 1 (listen f s t) (0,q.1,y.1) := by
  apply JetAt.add (.comp_add_left _ _)
  · exact .of_near (baseline_cd s _ ha) ((Near.const 0).prodMk
      ((hq.map (continuous_subtype_val.tendsto _)).prodMk (hy.map (continuous_subtype_val.tendsto _))))
  · simpa using hf.error s t (((hq.prodMk hy).map (continuous_arc.tendsto _)).mem
      (isOpen_Ioo.mem_nhds ha))

lemma source (s : Sense) (t : Hy ℝ) {z : Hy (V 4)}
    (ha : arc Q Y ∈ middle) (hz : Near (𝓝 Q.1) z) (hy : Near (𝓝 Y) y) :
    JetAt coin 2 1 (fun v => arrival f s t (unit v) y - t) z := by
  have j : JetAt coin 2 1 (fun v => (unit v).1) z :=
    .of_near (cd_unit contDiffAt_id (incl_nonzero _)) hz
  have k := near_bound (hy.map_nhds continuous_subtype_val.continuousAt)
  exact ((JetAt.zero.prodMk (j.prodMk (.const k))).comp_left
    (hf.jet s t ha (hz.map (unit_limit Q)) hy) (.const 2)).congr
    (.of_forall (.of_forall (fun _ => (listen_arrival ..).symm)))

lemma target (s : Sense) (t : Hy ℝ) {z : Hy (V 4)}
    (ha : arc Q Y ∈ middle) (hq : Near (𝓝 Q) q) (hz : Near (𝓝 Y.1) z) :
    JetAt coin 2 1 (fun v => arrival f s t q (unit v) - t) z := by
  have j : JetAt coin 2 1 (fun v => (unit v).1) z :=
    .of_near (cd_unit contDiffAt_id (incl_nonzero _)) hz
  have k := near_bound (hq.map_nhds continuous_subtype_val.continuousAt)
  exact ((JetAt.zero.prodMk ((JetAt.const k).prodMk j)).comp_left
    (hf.jet s t ha hq (hz.map (unit_limit Y))) (.const 2)).congr
    (.of_forall (.of_forall (fun _ => (listen_arrival ..).symm)))

end Clear

variable [Sparse]

section

variable {E : Type} [NormedAddCommGroup E]

/-- Smaller than the displacement scale tested in WallRay. -/
def Speck (x y : Hy E) := ‖x-y‖ ≺[coin] m

lemma Speck.near {x y : Hy E} {p : E} (h : Speck x y) (hy : Near (𝓝 p) y) :
    Near (𝓝 p) x := CutProof.near_of_tiny (b := coin) hy (by unfold Speck at h; price [h])

lemma speck_ball {x y : Hy E} {k : ℕ} (h : Ev (x ∈ Metric.ball y (m ^ (k+2)))) :
    Speck x y := by
  have hu := h.mono mem_ball_iff_norm.mp
  unfold Speck; price [hu]

lemma dust_deriv [NormedSpace ℝ E] {x : Hy E} {f : Hy (E → ℝ)}
    (ha : ∀ z : Hy E, Speck z x → Dust (f z))
    (hj : ∀ z : Hy E, Speck z x → JetAt coin 2 1 f z) :
    Dust (fderiv ℝ f x) := by
  intro k
  have hr : Ev (0 < m ^ (k+2)) := by price []
  have h := iteratedFDeriv_interp_ball (.const 2) hr
    (fun z hz => ha z (speck_ball hz) ((k+2)*2))
    (fun z hz => ⟨(hj z (speck_ball hz)).cd,
      (hj z (speck_ball hz)).iter (.of_forall le_rfl)⟩)
    (j := 1) (.of_forall (by intro; decide))
  simp only [norm_iteratedFDeriv_one] at h
  price [h]

end

section

omit [Request] [Design] [Scene] [Sparse]

def put (p : (V 4 →L[ℝ] ℝ) × V 4) : V 3 :=
  fun i => p.1 (frame p.2 (Pi.single i 1))

lemma put_cd : ContDiff ℝ 1 put := by
  refine contDiff_pi.mpr fun i => ?_
  have h : ContDiff ℝ 1 (fun p : (V 4 →L[ℝ] ℝ) × V 4 => (p.2,(Pi.single i 1:V 3))) :=
    contDiff_snd.prodMk contDiff_const
  have k := frame_bilin.contDiff.comp h
  exact contDiff_fst.clm_apply k

def subtract (F : S3 → ℝ) (c : ℝ) (v : V 4) := F (unit v) - c

lemma put_f {F G : S3 → ℝ} {y : S3} {c e : ℝ}
    (hF : ContDiffAt ℝ 2 (subtract F c) y.1) (hG : ContDiffAt ℝ 2 (subtract G e) y.1) :
    Ray.frameGrad F y - Ray.frameGrad G y =
      put (fderiv ℝ (subtract F c - subtract G e) y.1, y.1) - put (0,y.1) := by
  rw [fderiv_sub (hF.differentiableAt (by decide)) (hG.differentiableAt (by decide)),
    show subtract F c = fun v => (F ∘ unit) v - c from rfl,
    show subtract G e = fun v => (G ∘ unit) v - e from rfl,
    fderiv_sub_const,fderiv_sub_const,
    show put (0,y.1) = 0 from rfl, sub_zero]
  rfl

end

lemma grad_dust {Y : S3} {y : Hy S3} (hy : Near (𝓝 Y) y)
    {F G : Hy (S3 → ℝ)} {c e : Hy ℝ}
    (hf : ∀ z : Hy (V 4), Near (𝓝 Y.1) z → JetAt coin 2 1 (subtract F c) z)
    (hg : ∀ z : Hy (V 4), Near (𝓝 Y.1) z → JetAt coin 2 1 (subtract G e) z)
    (ha : ∀ z : Hy (V 4), Speck z y.1 → Dust (F (unit z) - c - (G (unit z) - e))) :
    Dust (Ray.frameGrad F y - Ray.frameGrad G y) := by
  have yn := hy.map (continuous_subtype_val.tendsto _)
  let w : Hy (V 4 →L[ℝ] ℝ) := fderiv ℝ (subtract F c - subtract G e) y.1
  have hd : Dust (w - 0) := by
    simp only [sub_zero]
    exact dust_deriv ha fun z hz => (hf z (hz.near yn)).sub (hg z (hz.near yn))
  have zero : Dust (y.1 - y.1) := .eq (.of_forall (sub_self _))
  refine ((hd.prodMk zero).map ((Near.const _).prodMk yn) put put_cd.contDiffAt).congr ?_
  filter_upwards [(hf _ yn).cd,(hg _ yn).cd] with i h1 h2
  exact put_f h1 h2

namespace Clear

variable {f g : Hy Ray.Metric} (hf : Clear f) {q y : Hy S3}
include hf

omit [Request] [Design] [Scene] [Sparse] in
lemma here (x : Hy ESU) : Near (𝓝 ESU.eta) (f x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [hf _ (half_pos h)] with i hm
  rw [dist_eq_norm]
  exact (CutProof.value_le hm x).trans_lt (half_lt_self h)

omit [Sparse] in
lemma move (a b : Hy ℝ) (y : Hy S3) (h : Dust (a-b)) : Dust (f (a,y) - f (b,y)) := by
  intro k
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h k)
  exact (hf 1 zero_lt_one).mono fun hm => by simpa using CutProof.time_le hm a b y

variable [CutTheory]

lemma dsource (hg : Clear g) (s : Sense) (t u : Hy ℝ)
    {Q Y : S3} (hq : Near (𝓝 Q) q) (hy : Near (𝓝 Y) y) (ha : arc Q Y ∈ middle)
    (h : ∀ z : Hy (V 4), Speck z q.1 →
      Dust (arrival f s t (unit z) y - t - (arrival g s u (unit z) y - u))) :
    Dust (dSource f s t q y - dSource g s u q y) :=
  grad_dust hq (fun _ hz => hf.source s t ha hz hy) (fun _ hz => hg.source s u ha hz hy) h

lemma resonance [FlowTheory] (j : Hy ℤ) (s : Sense)
    {Y : S3} (hy : Near (𝓝 Y) y) (ha : arc 1 Y ∈ middle)
    (hh : ∀ z : Hy S3, Near (𝓝 Y) z →
      Dust (arrival f s (time j) 1 z - chime j s z)) :
    Dust (tone f j s y) := by
  obtain ⟨_,_,h⟩ := CutTheory.radius
  let t : Hy ℝ := time j
  have ok {z : Hy S3} (hz : Near (𝓝 Y) z) : Ev (arc 1 z ∈ middle) :=
    ((((Near.const (1:S3)).prodMk hz).map (continuous_arc.tendsto _)).open isOpen_Ioo ha)
  have grad : Dust (dTarget f s t 1 y - dTarget empty s t 1 y) := by
    apply grad_dust hy (fun _ hz => hf.target s t ha (.const _) hz)
      (fun _ hz => clear_empty.target s t ha (.const _) hz)
    intro z hs
    have hz := (hs.near (hy.map (continuous_subtype_val.tendsto _))).map (unit_limit Y)
    apply (hh _ hz).congr
    filter_upwards [ok hz] with i ha
    rw [h.arrival_empty s _ ha.2.le,arc_one,sub_sub_sub_cancel_right]
    rfl
  have better : Dust (dTarget f s t 1 y - pitch s y) := by
    apply grad.congr
    filter_upwards [ok hy] with i ha
    rw [pitch_heading,h.target_empty s _ ha.2.le (apart_ne ha)]
  have short : Ev (S3.chi y ∈ Ioo 0 2.3) := (ok hy).mono fun ha => by
    rw [arc_one] at ha
    exact ⟨(by norm_num : (0:ℝ) < 0.1).trans ha.1,ha.2⟩
  have hn : Ev (‖pitch s y‖ ≤ 1) := by
    apply short.mono
    rintro i ⟨hl,hr⟩
    exact (norm_le_rad _).trans (pitch_unit s
      ⟨hl,hr.trans ((show (2.3:ℝ) < 3 by norm_num).trans Real.pi_gt_three)⟩).le
  obtain ⟨_,hp⟩ := exists_near_of_norm_le hn
  have hm := hf.move _ _ y (hh _ hy)
  have hd := (hm.prodMk better).map ((hf.here _).prodMk hp) _
    ((echo_cdh (empty_good.reg (0,Y)).det_ne).of_le (by decide))
  intro k
  refine Budget.Bound.trans (.of_ev_eq ?_) (hd k)
  filter_upwards [hf _ h.pos, short] with i hc ha
  rw [actual_zero h hc ha, zero_sub,norm_neg]
  rfl

end Clear

/-! ## Gauging into alignment -/

def coat (g : Rep) (a : V 4 → ℝ) := fun x =>
  tint (back g) x * a (back g x)

omit [Request] [Design] [Scene] [Sparse] in
lemma Palette.radial {g : Rep} {a : V 4 → ℝ} {ρ C : ℝ} (h : Palette g ρ C)
    (hr : Radial g a 0.4) : Radial (raw g) (coat g a) 0.24 := by
  intro j p hp
  have hh := hr j p ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩
  have u := hp.1.trans_lt (show (0.24:ℝ) < 0.4 by norm_num)
  let x := PD (tick j + p)
  have hu : width (PD.symm x) < 0.4 := by
    rw [PD.left_inv ((disk_tick_mem j _).mpr (mem_polarToDisk.mpr
      ((u.trans_le low_small).trans half_pi_lt))), width, sp_row]
    exact u
  have e : back g =ᶠ[𝓝 x] id := by
    filter_upwards [((width_cont.continuousAt.comp (pdiff_symm x).continuousAt).eventually
      (gt_mem_nhds hu))] with y (hy : width (PD.symm y) < _)
    have ey : align g y = y := by rw [align,h.slide_low hy.le,pdr]
    simpa only [ey,id_eq] using h.fore.left y
  have one : jacmat (back g) x = 1 :=
    jac_one (v := 0) (by simp only [zero_add]; exact e)
  rw [polar_eq] at hh
  rw [polar_eq,raw,get,diskPull,one,coat,e.self_of_nhds,id_eq,pull_one,pull_scale,
    smul_mulVec,hh,mul_pow,mul_smul]

/-- Vertex coordinates with the wall matching input. -/
structure Noon (g : Hy Rep) (a : Hy (V 4 → ℝ)) : Prop extends Ready g where
  pos : Ev (∀ x, 0 < a x)
  radial : Ev (Radial g a 0.4)
  matched (j : Hy ℤ) (ht : Room 5.4 (time j)) (k : ℕ) : Ev (Matched g j (m ^ k))

namespace Noon

variable [FlowTheory] [GaugeTheory] [DoubleTheory] [CutTheory]
  {g : Hy Rep} {a : Hy (V 4 → ℝ)} (h : Noon g a)
include h

lemma lit : Lit g := by
  apply h.lightUp
  filter_upwards [h.radial,h.nice,h.pos] with i hr hn hp
  exact (hr.silent hn hp).north low_small

variable [Seeley.Theory]

lemma change : Change (back g) (align g) := h.lit.align_change.symm

lemma shiny : Ready (raw g) := h.gauge h.change

variable [GaugeBridge]

lemma paints {ρ C : ℝ} (hc : CutRadius ρ C) : Ev (Palette g ρ C) := by
  filter_upwards [h.lit.soft,h.mild hc.pos,h.shiny.mild hc.pos,h.change.symm.dressed.1,h.change.dressed.1,
    h.oriented h.change] with i h1 h2 h3 h4 h5 h6
  exact ⟨h1,hc,h2,h3,h4,h5,h6⟩

lemma lag_dust (j : Hy ℤ) (ht : Room 5.4 (time j)) (s : Sense)
    {y : Hy S3} (hy : Ev (S3.chi y ≤ π/2)) :
    Dust (arrival (doubled (raw g)) s (time j) 1 y - chime j s y) := by
  obtain ⟨ρ,C,hc⟩ := CutTheory.radius
  cases s with
  | pos =>
    apply Dust.eq
    filter_upwards [h.paints hc,hy] with i hp hy
    rw [← lag_eq]
    exact hp.lag_pos j (hy.trans fringe_mid.le)
  | neg =>
    intro k
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((Budget.Bound.const C).mul_left .rfl)
    have hn : Ev (0 ≤ m ^ k) := by price []
    filter_upwards [h.paints hc,h.matched j ht k,hy,hn] with i hp hw hy hn
    rw [← lag_eq]
    exact hp.lag_neg hn hw hy

lemma tender : Tender (raw g) (coat g a) := by
  obtain ⟨ρ,C,hc⟩ := CutTheory.radius
  have hcuff : Ev (Patch.CollarOK (raw g)) :=
    ((h.paints hc).and h.shiny.opposite).mono fun h => h.1.collar h.2
  have hr : Ev (Radial (raw g) (coat g a) 0.24) :=
    ((h.paints hc).and h.radial).mono fun h => h.1.radial h.2
  have hp : Ev (∀ x, 0 < coat g a x) :=
    ((h.paints hc).and h.pos).mono fun h x => mul_pos (h.1.rear.pos x) (h.2 _)
  refine ⟨h.shiny,hp,hr,hcuff,?_⟩
  intro j s y ht hy
  obtain ⟨Y,yn⟩ := exists_near_of_compactSpace y
  have hn := yn.map (S3.continuous_chi.tendsto _)
  rcases lt_or_ge (S3.chi Y) 0.24 with lo|lo
  · apply Dust.eq
    filter_upwards [hr,hp,h.shiny.nice,hy,hn.mem (gt_mem_nhds lo)] with i h1 h2 h3 hy
      (hb : _ < _)
    exact (h1.silent h3 h2) _ _ _ ⟨hy.1,hy.2.trans_lt half_pi_lt⟩ hb.le
  rcases lt_or_ge 1.4 (S3.chi Y) with hi|hi
  · apply Dust.eq
    filter_upwards [hcuff,hy,hn.mem (lt_mem_nhds hi)] with i he hy (hb : _ < _)
    exact he _ _ _ ⟨hb.le,hy.2⟩
  have cl : Clear (doubled (raw g)) := fun _ => h.shiny.mild
  have ha : arc 1 Y ∈ middle := (arc_one _).symm ▸
    ⟨lt_of_lt_of_le (by norm_num) lo,hi.trans_lt (by norm_num)⟩
  refine (cl.resonance j s yn ha ?_).congr
    (hy.mono fun hy => (tone_north _ _ _ (chi_north.mp hy.2)).symm)
  intro z zn
  exact h.lag_dust j ht s ((zn.map (S3.continuous_chi.tendsto _)).mem
    (ge_mem_nhds (hi.trans_lt (by linarith only [Real.pi_gt_three]))))

end Noon

/-! ## Vertex-to-wall covectors -/

section

omit [Request] [Design] [Scene] [Sparse]

variable {y : S3}

lemma wall_mid (hy : S3.z y = 0) : arc 1 y ∈ middle := by
  rw [arc_one,(chi_wall y).mpr hy]
  exact ⟨lt_of_lt_of_le (by norm_num) low_small,fringe_mid.trans_le fringe_top⟩

lemma well (j : ℤ) (s : Sense) (hy : S3.z y = 0) : ∃ i,
    time i + S3.chi y = chime j s y := by
  cases s
  · exact ⟨j,by rw [chime,Sense.val,one_mul]⟩
  · refine ⟨-1+j,?_⟩
    rw [chime,Sense.val,time_add,(chi_wall y).mpr hy]
    simp only [Yard.time,Int.cast_neg,Int.cast_one]
    ring

namespace Palette

variable {g : Rep} {ρ C : ℝ} (h : Palette g ρ C) (j : ℤ) (s : Sense) (hy : S3.z y = 0)
include h hy

lemma wall_cast : ∃ c, ∀ t, |t - chime j s y| < 0.2 →
    castDiffeo (back g) (t,y) = (t+c,y) := by
  obtain ⟨i,e⟩ := well j s hy
  let c := lag g .pos 1 i y
  have hc : |c| ≤ 0.1 := by
    rw [show c = _ from lag_tag ..]
    exact tag_small h.radius h.mild _ _ ((chi_wall _).mpr hy |>.trans_le half_small)
  refine ⟨c, fun t ht => ?_⟩
  suffices castDiffeo (align g) (t+c,y) = (t,y) by
    rw [← this,h.fore.side.cast_leftInverse h.fore.left]
  have u : |tag .pos (t+c,y) - time i| ≤ 0.5 := by
    rw [tag,Sense.val,one_mul,sub_right_comm,sub_sub,e,add_sub_right_comm]
    exact (abs_add_le ..).trans ((add_le_add ht.le hc).trans (by norm_num))
  rw [h.wall hy,go,schedule_inner u]
  exact Prod.ext (add_sub_cancel_right _ c) rfl

lemma source [FlowTheory] [GaugeTheory] :
    dSource (doubled (raw g)) s (time j) 1 y = dSource (doubled g) s (time j) 1 y := by
  obtain ⟨c,hc⟩ := h.wall_cast j s hy
  let F x := arrival (doubled (raw g)) s (time j) (unit x) y
  let G x := arrival (doubled g) s (time j) (unit x) y
  have hm := (wall_mid hy).2
  have cont : ContinuousAt F (1:S3).1 := by
    change ContinuousAt ((fun z => arrival _ s _ z y) ∘ unit) _
    rw [liftArrival_source]
    exact (h.radius.cuts h.shiny s _ hm.le).cont.comp
      (f := fun z => (time j,z,y.1)) (continuousAt_const.prodMk
        (continuousAt_id.prodMk continuousAt_const))
  have hu : |F (1:S3).1 - chime j s y| < 0.2 := by
    unfold F
    rw [unit_of_sphere, ← lag_eq,lag_tag]
    exact (tag_small h.radius h.shiny _ _ ((arc_one y).symm.trans_le hm.le)).trans_lt (by norm_num)
  suffices G =ᶠ[𝓝 (1:S3).1] (fun x => F x + c) by
    unfold dSource Ray.frameGrad
    erw [show fderiv ℝ G _ = fderiv ℝ F _ from this.fderiv_eq.trans (fderiv_add_const ..)]
    rfl
  have ev : ∀ᶠ z in 𝓝 (1:S3), S3.chi z ≤ 0.4 ∧ arc z y ≤ 2.3 :=
    (S3.continuous_chi.continuousAt.eventually
      (ge_mem_nhds (sphere_chi_one.trans_lt (by norm_num)))).and
    (((continuous_arc.tendsto (1,y)).comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually (ge_mem_nhds hm))
  filter_upwards [(unit_limit 1).eventually ev,
    (cont.sub_const _).abs.eventually (gt_mem_nhds hu)] with x hx hw
  have a := h.radius.gauge (s := s) (s' := s) (t := time j)
    h.shiny h.mild h.orient (one_mul _).symm hx.2
  rw [h.axis hx.1,hc _ hw] at a
  exact a hx.2

end Palette

def chirp (f : Ray.Metric) (s : Sense) (j : ℤ) (y : S3) (x : V 4) :=
  arrival f s (time j + co x) (S3.exp (sp x)) y

lemma hear [FlowTheory] {f : Ray.Metric} {ρ C : ℝ} (h : CutRadius ρ C)
    (hm : Mild f ρ) (s : Sense) (j : ℤ) (hy : S3.z y = 0) {v : V 4} (hv : v 0 = 0) :
    HasTan 0 v (chirp f s j y) (dSource f s (time j) 1 y ⬝ᵥ sp v) := by
  have hc := h.cuts hm s (time j) (wall_mid hy).2.le
  have hn := apart_ne (wall_mid hy)
  obtain ⟨join,en⟩ := hc.canonical hn hm.good
  have ht : HasTan 0 v co 0 := by
    rw [← hv]
    exact (HasTan.id 0 v).clm (ContinuousLinearMap.proj 0)
  have ha : HasTan 0 v sp (sp v) := (HasTan.id 0 v).clm (spCLM 3)
  have he : HasTan (sp (0:V 4)) (sp v) (fun w => (S3.exp w).1)
      (frame (1:S3).1 (sp v)) := by
    rw [sp_zero,frame,S3.val_one,mulQ_one]
    exact ⟨exp_cd.differentiable (by decide) _,S3.fderiv_incl_exp_zero _⟩
  have u := ((HasTan.const _ _ (time j)).add ht).prod
    ((ha.comp he).prod (HasTan.const _ _ y.1))
  rw [show chirp f s j y = fun x =>
    liftArrival f s (time j + co x,(S3.exp (sp x)).1,y.1) from
    funext fun _ => (liftArrival_incl ..).symm]
  apply u.comp (g := liftArrival f s)
  rw [co,Pi.zero_apply,add_zero,sp_zero,S3.exp_zero,zero_add]
  refine ⟨hc.diff hn, ?_⟩
  simpa [en,coframe_zero,coframe_frame (incl_nonzero _)] using
    hc.d hn join 0 (frame (1:S3).1 (sp v)) 0

open Align.Map (box NormalAPI)

/-- Metric after the vertex normalizations (input to `align`). -/
def central (g : Rep) := get (dial g) g

def panel (g : Rep) (j : ℤ) := Yard.polar g (tick j)
def basis (g : Rep) (j : ℤ) := Align.Map.frame (panel g j)

lemma exp_tick (j : ℤ) (x : V 4) :
    ESU.exp (tick j + x) = (time j + co x, S3.exp (sp x)) := by
  change (_, S3.exp (sp _)) = _
  rw [time_row, sp_row]; rfl

lemma cast_tick {g : Rep} (hg : Centered g) (j : ℤ) {x : V 4} (hx : x ∈ box 0.5) :
    castDiffeo (dial g) (time j + co x,S3.exp (sp x)) =
      (time j + co (center g j x), S3.exp (sp (center g j x))) := by
  have hw := hx.1.trans (show (0.5:ℝ) ≤ π/2 by linarith only [Real.pi_gt_three])
  have hz : 0 ≤ ESU.z (time j + co x,S3.exp (sp x)) :=
    chi_north.mp ((S3.chi_exp (hw.trans half_pi_lt.le)).trans_le hw)
  have hb : center g j x ∈ box 1 :=
    interior_subset ((hg.spec j).maps
      ⟨hx.1.trans (by norm_num),hx.2.trans (by norm_num)⟩)
  rw [cast_north hz, ← exp_tick, show ESU.stereo (ESU.exp (tick j + x)) = PD (tick j + x) from rfl,
    core g j hx, ← exp_tick]
  exact ESU.stereo.left_inv ((disk_tick_mem _ _).mpr (box_source hb)).2

lemma cast_wall_dial (g : Rep) (hy : S3.z y = 0) (t : ℝ) :
    castDiffeo (dial g) (t,y) = (t,y) := by
  refine (cast_congr ?_).trans (cast_id_apply _)
  apply dial_off
  rw [defZ_foldDisk, show ESU.z (t,y) = 0 from hy, abs_zero]
  norm_num

lemma arc_near (hy : S3.z y = 0) : ∀ᶠ x : V 4 in 𝓝 0, arc (S3.exp (sp x)) y ≤ 2.3 := by
  have hc : Continuous S3.exp := exp_cd.continuous.subtype_mk _
  exact (continuous_arc.comp ((hc.comp continuous_sp).prodMk continuous_const))
    |>.continuousAt |>.eventually (ge_mem_nhds (by
      change arc (S3.exp (sp 0)) y < _
      rw [sp_zero,S3.exp_zero]
      exact (wall_mid hy).2))

lemma zero_box {r : ℝ} (hr : 0 ≤ r) : 0 ∈ box r := by simp [box,hr]

namespace Centered

variable {g : Rep} (hg : Centered g)
include hg

lemma zero (j : ℤ) : center g j 0 = 0 := (hg.spec j).center

lemma tan (j : ℤ) (v : V 4) : HasTan 0 v (center g j) (basis g j *ᵥ v) := by
  refine ⟨((hg.spec j).smooth 0 (zero_box (by norm_num))).differentiableAt (by decide), ?_⟩
  rw [← jacmat_mulVec,center,(hg.spec j).jac_center,row,add_zero]; rfl

lemma dst (j : ℤ) (w : V 3) : (basis g j *ᵥ tx 0 w) 0 = 0 := by
  let L := (-eta 4).mulVecLin.toContinuousLinearMap
  have e : (fun x => center g j (L x)) =ᶠ[𝓝 0] fun x => L (center g j x) := by
    filter_upwards [box_near (by norm_num : (0:ℝ) < 0.8) (zero_box le_rfl)]
      with x hx
    change center g j (-eta 4 *ᵥ x) = -eta 4 *ᵥ _
    rw [flip_mulVec,flip_mulVec,hg.center_flip j hx]
  let v := tx 0 w
  have hh : HasTan 0 v (fun x => center g j (L x)) (basis g j *ᵥ (L v)) :=
    ((HasTan.id ..).clm L).comp (by rw [map_zero]; exact hg.tan ..)
  have h := hh.eq
  rw [e.fderiv_eq, ((hg.tan j v).clm L).eq] at h
  change -eta 4 *ᵥ _ = _ *ᵥ (-eta 4 *ᵥ _) at h
  have hv : Yard.flip v = -v := by simp only [Yard.flip,v,sp_tx,tx_zero,← tx_neg,neg_zero]
  rw [flip_mulVec,flip_mulVec,hv,mulVec_neg] at h
  have h0 := congrFun h 0
  rw [flip_0] at h0
  exact neg_eq_self.mp h0.symm

end Centered

def changeBasis (A : Mat 4 4) (p : V 3) : V 3 :=
  fun i => p ⬝ᵥ sp (A *ᵥ tx 0 (Pi.single i 1))

variable [FlowTheory] [GaugeTheory]

lemma through_center {g : Rep} (hg : Centered g) {ρ C : ℝ} (h : CutRadius ρ C)
    (hm : Mild (doubled g) ρ) (hn : Mild (doubled (central g)) ρ)
    (ho : Oriented (doubled (central g)) (doubled g) (castDiffeo (dial g)) .pos)
    (s : Sense) (j : ℤ) (hy : S3.z y = 0) :
    arrival (doubled (central g)) s (time j) 1 y = arrival (doubled g) s (time j) 1 y ∧
    dSource (doubled (central g)) s (time j) 1 y =
      changeBasis (basis g j) (dSource (doubled g) s (time j) 1 y) := by
  have e : chirp (doubled (central g)) s j y =ᶠ[𝓝 0]
      fun x => chirp (doubled g) s j y (center g j x) := by
    have hc : Tendsto (center g j) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,hg.zero] using (hg.tan j 0).diff.continuousAt
    filter_upwards [box_near (by norm_num : (0:ℝ) < 0.5) (zero_box le_rfl),
      arc_near hy,hc.eventually (arc_near hy)] with x hx ha ha'
    have u := h.gauge (s := s) (s' := s) (t := time j + co x)
      hn hm ho (one_mul _).symm ha
    rw [cast_tick hg j hx, cast_wall_dial _ hy] at u
    exact (u ha').symm
  constructor
  · simpa [hg.zero, chirp, co, S3.exp_zero] using e.self_of_nhds
  funext i
  let w : V 3 := Pi.single i 1
  have hs := hear h hn s j hy (tx_zero 0 w)
  have ht : HasTan 0 (tx 0 w) (fun x => chirp (doubled g) s j y (center g j x))
      (changeBasis (basis g j) (dSource (doubled g) s (time j) 1 y) i) :=
    (hg.tan ..).comp (by rw [hg.zero]; exact hear h hm s j hy (hg.dst j w))
  simpa [w] using hs.eq.symm.trans (show fderiv ℝ _ _ _ = changeBasis _ _ i by
    rw [e.fderiv_eq,ht.eq])

end

/-- Spatial emission data of the cut to a wall point. -/
def voice (g : Rep) (j : ℤ) (s : Sense) (y : S3) :=
  dSource (doubled g) s (time j) 1 y

/-- Repetition of the emission data at consecutive marks. -/
def Refrain (g : Hy Rep) : Prop :=
  ∀ (j : Hy ℤ), Room 5.1 (time j) → Room 5.1 (time (j+1)) →
  ∀ s (y : Hy S3), Ev (S3.z y = 0) →
    Dust (voice g j s y - voice g (j+1) s y)

structure Dawn (g : Hy Rep) : Prop extends Ready g where
  matched (j : Hy ℤ) (ht : Room 5.4 (time j)) (k : ℕ) : Ev (Matched g j (m ^ k))
  reprise (j : Hy ℤ) (ht : Room 5.1 (time j)) : Dust (g (tick j) - g (tick (j+1)))
  refrain : Refrain g

omit [Sparse] in
lemma Refrain.like {g g' : Hy Rep} (h : Refrain g)
    (hv : ∀ j : Hy ℤ, Room 5.1 (time j) → ∀ s (y : Hy S3), Ev (S3.z y = 0) →
      Dust (voice g' j s y - voice g j s y)) : Refrain g' := by
  intro j ht ht' s y hy
  apply (((hv j ht s y hy).add (h j ht ht' s y hy)).sub (hv _ ht' s y hy)).congr
  exact .of_forall (by intro; rw [sub_add_sub_cancel,sub_sub_sub_cancel_right])

variable [DoubleTheory] [CutTheory]

omit [CutTheory] in
lemma Ready.clear {g : Hy Rep} (hg : Ready g) : Clear (doubled g) :=
  fun _ => hg.mild

omit [Request] [Design] [Scene] [Sparse] [DoubleTheory] [CutTheory] in
lemma wall_limit {y : Hy S3} (hy : Ev (S3.z y = 0)) :
    ∃ Y, Near (𝓝 Y) y ∧ arc 1 Y ∈ middle := by
  obtain ⟨Y,hn⟩ := exists_near_of_compactSpace y
  have e : Ev (S3.chi y = π/2) := hy.mono (fun h => (chi_wall _).mpr h)
  exact ⟨Y,hn,wall_mid ((chi_wall _).mp
    ((hn.map (S3.continuous_chi.tendsto _)).eq_of_const e))⟩

lemma Link.refrain {g g' : Hy Rep} (h : Link g g') (hv : Refrain g') :
    Refrain g := by
  refine hv.like ?_
  intro j ht s y hy
  obtain ⟨Y,yn,ha⟩ := wall_limit hy
  refine h.clear.dsource h.other.clear s _ _ (.const 1) yn ha ?_
  intro z hz k
  have zn := (hz.near (.const _)).map (unit_limit 1)
  have he := h.other.stable h.toReady (time j) 0 (a := m^k) ?_ s
    (((zn.prodMk yn).map (continuous_arc.tendsto _)).mem (ge_mem_nhds ha.2))
  · simpa [Real.norm_eq_abs] using he.abs
  · intro x hx
    have xt : Room 5.3 (co x) := ht.more (by norm_num)
      (Budget.Bound.trans (.of_abs_le (hx.mono fun hx => hx.1.trans (le_abs_self _))) (.const 2.6))
    simpa using h.dust x xt (hx.mono fun hx => hx.2) k

omit [Request] [Design] [Scene] [Sparse] [DoubleTheory] [CutTheory] in
lemma voice_size {g : Rep} {ρ C : ℝ} (h : CutRadius ρ C) (hm : Mild (doubled g) ρ)
    (j : ℤ) (s : Sense) {y : S3} (hy : S3.z y = 0) : ‖voice g j s y‖ ≤ 1.01 := by
  have ha := wall_mid hy
  have hn := apart_ne ha
  have hu := rad_heading hn (ha.2.trans ((show (2.3:ℝ) < 3 by norm_num).trans Real.pi_gt_three))
  have hb : ‖s.val • heading 1 y‖ ≤ 1 := (norm_le_rad _).trans (by
    rw [rad_smul,Sense.abs_val,one_mul,hu])
  rw [← add_sub_cancel_right (voice g j s y) (s.val • heading 1 y)]
  exact (norm_sub_le ..).trans
    ((add_le_add (((h.cuts hm s _ ha.2.le).source_err hn).trans h.fine) hb).trans (by norm_num))

lemma Ready.voice_near {g : Hy Rep} (h : Ready g) (j : Hy ℤ) (s : Sense)
    {y : Hy S3} (hy : Ev (S3.z y = 0)) :
    ∃ p, Near (𝓝 p) (voice g j s y) := by
  obtain ⟨_,_,hc⟩ := CutTheory.radius
  exact exists_near_of_norm_le (((h.mild hc.pos).and hy).mono
    (fun hh => voice_size hc hh.1 j s hh.2))

section
omit [Request] [Design] [Scene] [Sparse] [DoubleTheory] [CutTheory]

def readVoice (x : Mat 4 4 × V 3) :=
  changeBasis (Align.Map.frame (pull x.1 (jacmat PD 0))) x.2

lemma readVoice_eq (g : Rep) (j : ℤ) (p : V 3) :
    readVoice (g (tick j),p) = changeBasis (basis g j) p := by
  have hh : panel g j = row (Yard.polar g) j 0 := by rw [row,add_zero]; rfl
  rw [basis, hh, polar_row, polar_eq, polarToDisk_center sp_zero,row,add_zero]
  rfl

open Align.Map (NormalAPI)

lemma readVoice_cd [NormalAPI] (p : V 3) : ContDiffAt ℝ 1 readVoice (bg 0,p) := by
  have h : pull (bg 0) (jacmat PD 0) = eta 4 := by
    have hh := polar_bg (box_source (zero_box zero_le_one))
    rwa [polar_eq,polarToDisk_center sp_zero,Canvas.emptyMetric_zero] at hh
  unfold readVoice
  generalize jacmat PD 0 = J at h ⊢
  have aux (x : Mat 4 4 × V 3) (hx : pull x.1 J = eta 4) :
      ContDiffAt ℝ 1 (fun z => Align.Map.frame (pull z.1 J)) x := by
    have hz : ContDiff ℝ 1 (fun x : Mat 4 4 × V 3 => pull x.1 J) :=
      (contDiff_const.matrix_mul contDiff_fst).matrix_mul contDiff_const
    refine ContDiffAt.comp (g := Align.Map.frame) x ?_ hz.contDiffAt
    rw [hx]
    exact NormalAPI.frame_ok.smooth.self_of_nhds.of_le (by decide)
  have hk := aux (bg 0,p) h
  have hh : ContDiff ℝ 1 (fun x : Mat 4 4 × V 3 => changeBasis x.1 x.2) :=
    contDiff_pi.mpr fun _ => contDiff_snd.dotProduct
      (contDiff_sp.comp (contDiff_fst.matrix_mulVec contDiff_const))
  exact hh.contDiffAt.comp (bg 0,p) (hk.prodMk contDiffAt_snd)

end

variable [FlowTheory] [GaugeTheory] [GaugeBridge]

lemma Noon.raw_refrain [Seeley.Theory] {g : Hy Rep} {a : Hy (V 4 → ℝ)}
    (h : Noon g a) (hv : Refrain g) : Refrain (raw g) := by
  obtain ⟨_,_,hc⟩ := CutTheory.radius
  refine hv.like fun _ _ _ _ hy => .eq ?_
  exact ((h.paints hc).and hy).mono fun h => sub_eq_zero.mpr (h.1.source _ _ h.2)

namespace Dawn

variable [Align.Map.NormalAPI] {g : Hy Rep} (h : Dawn g)
include h

omit [FlowTheory] [GaugeBridge] [DoubleTheory] [CutTheory] in
lemma center_ready : Ready (central g) := h.gauge h.dial_change

lemma voice_center :
    Ev (∀ s j y, S3.z y = 0 →
      arrival (doubled (central g)) s (time j) 1 y = arrival (doubled g) s (time j) 1 y ∧
      voice (central g) j s y = readVoice (g (tick j),voice g j s y)) := by
  obtain ⟨_,_,hc⟩ := CutTheory.radius
  filter_upwards [h.centered,h.mild hc.pos,h.center_ready.mild hc.pos,
    h.oriented h.dial_change] with i hc' hm hn ho s j y hy
  rw [readVoice_eq]
  exact through_center hc' hc hm hn ho s j hy

lemma refrain_center : Refrain (central g) := by
  intro j ht ht' s y hy
  obtain ⟨p,hp⟩ := h.voice_near (j+1) s hy
  have hn : Near (𝓝 (bg 0)) (g (tick (j+1))) := by
    simpa only [row,add_zero] using (h.read 0).near (j+1) (.const 0)
  refine (((h.reprise j ht).prodMk (h.refrain j ht ht' s y hy)).map (hn.prodMk hp)
    readVoice (readVoice_cd p)).congr ?_
  filter_upwards [h.voice_center,hy] with i hc hy
  rw [(hc s j _ hy).2,(hc s _ _ hy).2]

lemma noon : Noon (central g) (tint (dial g)) := by
  refine ⟨h.center_ready,h.dial_change.dressed.1.mono fun h => h.pos, ?_, ?_⟩
  · filter_upwards [h.centered,h.dial_change.dressed.1] with i hc hd
    exact hc.radial hd.cd
  intro j ht k
  filter_upwards [h.voice_center,h.matched j ht k] with i hc hm y hy
  rw [(hc _ _ _ hy).1,(hc _ _ _ hy).1]
  exact hm y hy

end Dawn

end

/-! ## Starting in the lab -/

def slideTime (r : ℝ) (x : V 4) := tx r 0 + x

lemma slide_line (r : ℝ) : Line (slideTime r) (slideTime (-r)) where
  cd := contDiff_const.add contDiff_id
  cd_inv := contDiff_const.add contDiff_id
  left _ := by simp [slideTime, ← add_assoc, ← tx_add]
  right _ := by simp [slideTime, ← add_assoc, ← tx_add]
  flip x := by
    rw [slideTime,slideTime,flip_add,show Yard.flip (tx r 0) = _ from ?_]
    simp [Yard.flip]
  wall x hx := (z_add (sp_tx ..) x).trans hx

lemma slide_cast (r : ℝ) : castDiffeo (slideTime r) = ESU.shift r := by
  funext p
  refine Eq.trans ?_ (congrArg (ESU.shift r) (cast_id_apply p))
  simp only [castDiffeo,slideTime,id_eq]
  rw [add_comm _ (foldDisk p),unstereo_shift]
  split <;> rfl

lemma slide_tint {r : ℝ} (h : Dress (slideTime r) (slideTime (-r))) :
    tint (slideTime r) = fun _ => 1 :=
  h.unique continuous_const (by intro x; rw [one_mul,slideTime,z_add (sp_tx ..)])

variable [Request] [Design] [Scene]

lemma slide_change [Sparse] {r : Hy ℝ} (hr : r ≲[coin] √M) :
    Change (slideTime r) (slideTime (-r)) := by
  have hb : ‖tx r (0 : V 3)‖ ≲[coin] √M := by simpa [norm_tx] using hr.abs
  have hl : Light (fun _ => tx r (0:V 3)) := by
    apply Light.make (.of_forall (by intro; exact contDiff_const))
    intro _ _
    simp only [jnorm_const]
    refine ⟨hb, fun _ _ => .trans (.of_ev_eq ?_) .zero⟩
    exact .of_forall (by intro; rw [show beat (fun _ => tx r (0:V 3)) = 0 from
      funext fun _ => sub_self _,jnorm_zero_fun])
  have hs (s : ℝ) : slideTime s - id = fun _ => tx s 0 := by
    funext x; exact add_sub_cancel_right ..
  have hg : Gentle (slideTime r) (slideTime (-r)) :=
    ⟨.of_forall (slide_line r), by simpa only [hs], _, hb, .of_forall (by
      intro; exact ⟨sp_tx ..,fun _ _ => rfl⟩)⟩
  refine ⟨hg,hg.dressed.1.mono fun h => ⟨h.side, ?_⟩⟩
  rw [slide_cast]; exact ESU.cd_shift _

variable [Sparse]

lemma small_displacement {z : Hy (V 4)} (hs : Speck z (1:S3).1) :
    Ev (∃ v : V 3, rad v ≤ 1 ∧ unit z = S3.exp (m • v)) := by
  have hn := hs.near (.const _)
  have ha := sphere_chi_one.trans_lt Real.pi_pos
  have hb : ‖S3.log (unit z)‖ ≲[coin] ‖z - (1:S3).1‖ := by
    have e : S3.log 1 = 0 := by
      simpa [S3.exp_zero] using S3.log_exp (show rad (0:V 3) < π by rw [rad_zero]; exact Real.pi_pos)
    simpa [e] using (PairAt.of_near (b := coin) (k := 0)
      ((CutProof.log_unit 1 ha).of_le (by decide)) hn (.const _) .rfl).val
  have hz : Ev (rad (S3.log (unit z)) ≤ m) := by
    have h : Ev (rad (S3.log (unit z)) ≤ √↑(3:ℕ) * ‖S3.log (unit z)‖) := .of_forall (rad_le _)
    have hb' := (Budget.Bound.const √↑(3:ℕ)).mul_left hb
    have hx : Ev (√↑(3:ℕ) * ‖S3.log (unit z)‖ ≤ m) := by
      unfold Speck at hs; price [hb',hs]
    exact (h.and hx).mono fun h => h.1.trans h.2
  filter_upwards [hz, ((hn.map (unit_limit 1)).map (S3.continuous_chi.tendsto _)).mem
    (gt_mem_nhds ha)] with i hz ha
  refine ⟨m⁻¹ • S3.log (unit z),?_, (by rw [smul_inv_smul₀ m_pos.ne',S3.exp_log ha])⟩
  rwa [rad_smul,abs_of_pos (inv_pos.mpr m_pos),inv_mul_le_iff₀ m_pos,mul_one]

open Wave

variable [Puffer]

/-- Lab offset satisfying the two alignment tests. -/
structure Wake (v : Hy ℝ) : Prop where
  small : v ≲[coin] √M
  test (k : ℕ) : Ev (WallCuts (doubled preface) v k)

omit [Sparse] in
lemma wake [WallRay] : ∃ v, Wake v := by
  obtain ⟨v,hv,h⟩ := WallRay.cuts
  exact ⟨v,coin_iff.mpr ⟨_,by simpa [abs_of_nonneg (Real.sqrt_nonneg _)]⟩,h⟩

def past [UIdx] := Canvas.rev preface

def launchpad [UIdx] (v : ℝ) := get (slideTime (-v)) past

omit [Request] [Design] [Scene] [Sparse] [Puffer] in
lemma time_neg (j : ℤ) : time (-j) = -time j := by simp [Yard.time]

namespace Wake

variable {v : Hy ℝ} (h : Wake v)
include h

lemma reset : Change (slideTime (-v)) (slideTime (- -v)) :=
  slide_change (by price [h.small])

lemma room {r : ℝ} {j : Hy ℤ} (ht : Room r (time j)) (hr : r < 6) :
    Room 6 (v + time (-j)) := by
  simp only [time_neg]
  have ht' : Room r (- time j) := by simpa only [Room,abs_neg]
  refine ht'.more hr ?_
  simp only [add_sub_cancel_right]
  price [h.small]

lemma axis :
    Ev (∀ j, |v + time (-j)| ≤ 6/m →
      launchpad v (tick j) = pull (Puffer.g (tx (v + time (-j)) 0)) (eta 4)) := by
  filter_upwards [h.reset.dressed.1] with i hd j hj
  let x := tx (v + time (-j)) (0:V 3)
  have e : Canvas.timeFlip (slideTime (-v) (tick j)) = x := by
    rw [Canvas.timeFlip,slideTime,tick,← tx_add,eta_tx,add_zero]
    unfold x
    rw [time_neg,neg_add,neg_neg]
  have hx : 0 ≤ defZ x := by norm_num [defZ,x,sph.factor]
  have ht : |x 0| ≤ 14/m := hj.trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le)
  rw [launchpad,get,diskPull, slide_tint hd, one_pow,one_smul,past,Canvas.rev,e,
    jac_one (φ := slideTime (-v)) (.of_forall (fun _ => rfl)), pull_one,
    (Preface.agrees_disk ht hx).self_of_nhds]

omit h [Request] [Design] [Scene] [Sparse] [Puffer] in
lemma lapse (j : ℤ) : time (-(j+1)) + π = time (-j) := by
  rw [time_neg,time_add,time_neg,show time 1 = π by simp [Yard.time]]; ring

variable [PufferOK]

lemma reprise (j : Hy ℤ) (ht : Room 5.1 (time j)) :
    Dust (launchpad v (tick j) - launchpad v (tick (j+1))) := by
  have ht' : Room 5.2 (time (j+1)) := ht.more (by norm_num)
    (by simpa only [time_add,add_sub_cancel_left] using Budget.Bound.const (time 1))
  let s : Hy ℝ := v + time (-(j+1))
  have u : Room 6 s := h.room ht' (by norm_num)
  have hd : Dust (Puffer.diff π Puffer.g (tx s 0) - 0) := by
    intro k
    simp only [sub_zero]
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [PufferOK.center 0 k,u] with i hc hu
    exact (norm_le_jnorm 0 (Puffer.diff _ _) _).trans
      (hc _ (hu.trans (div_le_div_of_nonneg_right (by norm_num) m_pos.le)))
  refine (hd.map (.const _) (fun A => pull A (eta 4))
    ((contDiffAt_const.matrix_mul contDiffAt_id).matrix_mul contDiffAt_const)).congr ?_
  filter_upwards [h.axis,h.room ht (by norm_num),u] with i he ha hu
  rw [he _ ha,he _ hu,Puffer.diff,← tx_add,add_zero,
    show s+π = v + time (-j) from (add_assoc ..).trans (congrArg _ (lapse j))]
  simp [pull,s, Matrix.mul_sub, Matrix.sub_mul]

variable [DoubleTheory] [GaugeTheory]

lemma ready : Ready (launchpad v) :=
  ready_preface.reverse.gauge h.reset

variable [FlowTheory] [GaugeBridge] [CutTheory]

lemma arrive :
    Ev (∀ j s q y, arc q y ≤ 2.3 →
      arrival (doubled (launchpad v)) s (time j) q y =
        v - arrival (doubled preface) (-s) (v + time (-j)) q y) := by
  obtain ⟨_,_,hc⟩ := CutTheory.radius
  have hp : Ready past := ready_preface.reverse
  filter_upwards [hp.mild hc.pos,h.ready.mild hc.pos,ready_preface.mild hc.pos,
    hp.oriented h.reset] with i hg hl hm ho j s q y ha
  have ho' : Oriented (doubled (launchpad v)) (doubled past) (ESU.shift (-v)) .pos := by
    rwa [slide_cast] at ho
  have e : arrival (doubled past) s (time j + -v) q y =
      arrival (doubled (launchpad v)) s (time j) q y + -v :=
    hc.gauge (t := time j) (s := s) (s' := s) hl hg ho' (one_mul _).symm ha ha
  rw [show v + time (-j) = -(time j + -v) from by rw [time_neg]; ring,
    hc.reverse_eq (show ∀ p, doubled past p = _ from doubled_rev _) hg hm s _ ha,e]
  ring

lemma matched (j : Hy ℤ) (ht : Room 5.4 (time j)) (k : ℕ) :
    Ev (Matched (launchpad v) j (m ^ k)) := by
  filter_upwards [h.test k,h.room ht (by norm_num),h.arrive] with i hc hj he y hy
  have ha := (wall_mid hy).2.le
  rw [he _ _ _ _ ha, he _ _ _ _ ha, sub_sub_sub_cancel_left, abs_sub_comm,
    show -(-1+j) = -j+1 by omega]
  exact hc.cut _ hj _ hy

lemma refrain : Refrain (launchpad v) := by
  intro j _ ht s y hy
  obtain ⟨_,yn,ha⟩ := wall_limit hy
  refine h.ready.clear.dsource h.ready.clear _ _ _ (.const _) yn ha ?_
  intro z hz k
  have zn := (hz.near (.const _)).map (unit_limit _)
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [h.test k,h.room ht (by norm_num),h.arrive,hy,small_displacement hz,
    ((zn.prodMk yn).map (continuous_arc.tendsto _)).mem (ge_mem_nhds ha.2)] with
    i hc hj he hy hw ha
  obtain ⟨w,hw,hz⟩ := hw
  have h0 := hc.step _ hj _ hy _ hw (-s)
  dsimp only at h0
  rw [show -(j+1)+1 = -j by omega] at h0
  rw [he _ _ _ _ ha, he _ _ _ _ ha, hz,time_add,
    show time 1 = π by simp [Yard.time],Real.norm_eq_abs]
  convert h0 using 2
  ring

lemma dawn : Dawn (launchpad v) :=
  ⟨h.ready,h.matched,h.reprise,h.refrain⟩

end Wake

/-! ## Alignment conclusion -/

abbrev Tran := V 4 → V 4

structure Bright (g g' : Hy Rep) (φ ψ : Hy Tran) : Prop extends Link g g' where
  change : Change φ ψ
  origin : Ev (g' = get φ past)
  radial : Ev (Radial g (tint φ) 0.24)
  refrain : Refrain g

omit [Puffer] in
lemma Change.layer {φ ψ φ' ψ' : Hy Tran} (h : Change φ ψ) (h' : Change φ' ψ') :
    Ev (tint (φ ∘ φ') = fun x => tint φ' x * tint φ (φ' x)) := by
  filter_upwards [h.dressed.1,h'.dressed.1,(h.comp h').dressed.1] with i h h' hc
  exact funext (h.tint_comp h' hc)

variable [FlowTheory] [GaugeTheory] [GaugeBridge] [CutTheory] [DoubleTheory] [Seeley.Theory]

lemma Noon.bright {g : Hy Rep} {a : Hy (V 4 → ℝ)} (h : Noon g a)
    {φ ψ : Hy Tran} (hc : Change φ ψ) (hg : Ev (g = get φ past)) (ha : Ev (a = tint φ))
    (hv : Refrain g) : ∃ g g' φ ψ, Bright g g' φ ψ := by
  exact ⟨_,_,_,_,h.tender.link,hc.comp h.change,
    ((hc.nested h.change past).and hg).mono (fun h => (congrArg (get _) h.2).trans h.1),
    (by
      filter_upwards [hc.layer h.change,h.tender.radial_project,ha] with i he hr ha
      rw [he,← ha]; exact hr),
    h.tender.link.refrain (h.raw_refrain hv)⟩

lemma alignment [Align.Map.NormalAPI] [WallRay] [PufferOK] :
    ∃ g g' φ ψ, Bright g g' φ ψ := by
  obtain ⟨v,h⟩ := wake
  have hd := h.dawn
  refine hd.noon.bright (h.reset.comp hd.dial_change)
    (h.reset.nested hd.dial_change past) ?_ hd.refrain_center
  filter_upwards [h.reset.layer hd.dial_change,h.reset.dressed.1] with i e hs
  rw [e,slide_tint hs]
  exact funext fun _ => (mul_one _).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam
