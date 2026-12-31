module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Harbor
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MotionJet.GermDictionary.Inversion


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.MotionJet
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Align

open Analysis.AsymptoticField
open scoped FastCol Matrix

namespace Shuttle

open Workshop Filter
open scoped Topology

variable [Scale]

section
variable [Params]

/-! ### Per-slot amplification factor and log speed -/

def bell := cgate (1 / 6) (5 / 6) (1 / 6)

/-- Magnification bell. -/
def arch (t) := slider 1 mag (bell t)

def rush (t) := pace 1 mag (bell t) * dirDerivWithin univ 1 bell t

lemma mag_pos : 0 < mag := cpowN_pos _

omit [Params] in
lemma regular_bell : Regular bell := cgate.reg _ _ _

lemma regular_arch : Regular arch := (regular_slider _ _).after regular_bell

lemma regular_rush : Regular rush :=
  ((regular_pace _ _).after regular_bell).mul (regular_bell.cd uniqueDiffOn_univ 1)

lemma jet_rush (t) : JetBound (closedBall 0 1) rush t 1 := by
  have h : JetBound (closedBall 0 1) bell t 1 := by rw [← um_box_eq]; exact cgate.jetNorm (by trop [])
  exact (((jet_pace ..).comp (ball_map h.toOffset)).mul (h.cd (by simp))).mono (one_mul _).le

lemma deriv_arch (t) : HasDerivAt arch (rush t * arch t) t := by
  have h : HasDerivAt bell (dirDerivWithin univ 1 bell t) t :=
    hasDerivAt_dirDerivWithin (regular_bell.regAt Filter.univ_mem).diff
  exact ((hasDerivAt_slider ..).comp t h).congr_deriv (mul_right_comm ..)

variable {t : 𝓡}

lemma arch_rest (ht : t ∉ Ioo (1 / 6) (5 / 6)) : arch t = 1 ∧ rush t = 0 := by
  have e : bell t = 0 := by_contra fun hn => ht (cgate.support (by norm_num) hn)
  rw [arch, rush, e, slider_left zero_lt_one _ le_rfl, pace_silent _ _ (by simp), zero_mul]
  exact ⟨rfl, rfl⟩

lemma plateau (ht : t ∈ Ioo (1 / 3) (2 / 3)) : arch t = mag :=
  slider_right _ mag_pos (cgate.one (by norm_num)
    ((by norm_num : (1 : 𝓡) / 6 + 1 / 6 = 1 / 3).trans_le ht.1.le)
    (ht.2.le.trans (by norm_num))).ge

lemma arch_ne (t) : arch t ≠ 0 := (slider_pos zero_lt_one mag_pos _).ne'

lemma arch_cost [FarApart] (t) :
    1 ≤ ‖arch t‖ ∧ ‖arch t‖ ≤ ‖mag‖ := by
  have hle : 1 ≤ mag := le_of_not_gt fun h => by trop [norm_mono mag_pos.le h.le]
  have ht : arch t ∈ Icc 1 mag := by
    rw [← uIcc_of_le hle]
    exact slider_mem zero_lt_one mag_pos _
  exact ⟨(by simpa only [norm_one] using norm_mono zero_le_one ht.1),
    norm_mono (zero_le_one.trans ht.1) ht.2⟩

end

/-! ### Hyperinteger slot clocks and sums -/

open GermDictionary

abbrev slots := irange 0 (d.L - 1)
def phase (j t : 𝓡) := d.L * t - j

lemma ends : 0 ∈ slots ∧ d.L - 1 ∈ slots := by
  have h0 : 0 ∈ cInt := zero_mem _
  have h : 0 ≤ d.L - 1 :=
    le_sub_iff_add_le.mpr ((cInt_succ_le_iff h0 good.L_int).mpr good.L_pos)
  exact ⟨⟨h0, le_rfl, h⟩, sub_mem good.L_int (one_mem _), h, le_rfl⟩

lemma schedule {t} (ht : t ∈ I) : ∃ j ∈ slots, phase j t ∈ I := by
  rcases ht.2.lt_or_eq with h | rfl
  · let z := d.L * t
    have l : 0 ≤ z := mul_nonneg good.L_pos.le ht.1
    have r : z < d.L := mul_lt_of_lt_one_right good.L_pos h
    exact ⟨cfloor z,
      ⟨cfloor_mem _, (le_cfloor (zero_mem _)).mpr l, le_sub_iff_add_le.mpr
        ((cInt_succ_le_iff (cfloor_mem _) good.L_int).mpr ((cfloor_le _).trans_lt r))⟩,
      Ico_subset_Icc_self (sub_cfloor_mem z)⟩
  · exact ⟨_, ends.2, by simp [phase]⟩

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Schedule by hyperinteger sum to preserve NI. -/
def program (f : 𝓡 → 𝓡 → E) (t) := isum 0 (d.L - 1) (fun j => f j (phase j t))

/-- Quiet at both edges of each slot. So near any time in a slot,
the program agrees with that slot's contribution. -/
def Quiet (f : 𝓡 → 𝓡 → E) :=
  ∀ j ∈ slots, ∀ t, t ∉ Ioo (1 / 6) (5 / 6) → f j t = 0

variable {f : 𝓡 → 𝓡 → E} {j t : 𝓡}

lemma Quiet.local_eq (hf : Quiet f) (hj : j ∈ slots) (ht : phase j t ∈ I) :
    program f =ᶠ[𝓝 t] (fun u => f j (phase j u)) := by
  have hh : phase j t ∈ Ioo (-(1 / 6)) (1 + 1 / 6) :=
    ⟨(by norm_num : -(1 / 6 : 𝓡) < 0).trans_le ht.1,
      ht.2.trans_lt (by norm_num)⟩
  have hc : ContinuousAt (phase j) t := by unfold phase; fun_prop
  filter_upwards [hc (isOpen_Ioo.mem_nhds hh)] with u hu
  change phase j u ∈ Ioo (-(1 / 6)) (1 + 1 / 6) at hu
  refine isum_eq_single hj (fun k hk hn => hf k hk _ ?_)
  rintro ⟨a, b⟩
  obtain ⟨l, r⟩ := hu
  rw [phase] at l r a b
  rcases lt_or_gt_of_ne hn with h | h
  · linarith [(cInt_succ_le_iff hk.1 hj.1).mpr h]
  · linarith [(cInt_succ_le_iff hj.1 hk.1).mpr h]

lemma Quiet.rest (hf : Quiet f) (ht : ¬∃ j ∈ slots, phase j t ∈ I) :
    program f t = 0 :=
  (isum_congr (g := fun _ => 0) (fun j hj => hf j hj _ fun hh =>
    ht ⟨j, hj, (by norm_num : (0 : 𝓡) ≤ 1 / 6).trans hh.1.le, hh.2.le.trans (by norm_num)⟩)).trans
    (isum_zero ..)

omit [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
private lemma atPhase (hn : NearlyInternalOn (uncurry f) (slots ×ˢ univ)) :
    NearlyInternalOn (fun p => f p.2 (phase p.2 p.1)) (univ ×ˢ slots) :=
  hn.comp (NearlyInternalOn.id.snd.prod
    (((NearlyInternalOn.const _).mul (NearlyInternalOn.id.fst)).sub (NearlyInternalOn.id.snd)))
    (fun _ hx => ⟨hx.2, trivial⟩)

lemma ni_program (hn : NearlyInternalOn (uncurry f) (slots ×ˢ univ)) : NearlyInternal (program f) :=
  NearlyInternalOn.isum (atPhase hn)

lemma regular_program (hn : NearlyInternalOn (uncurry f) (slots ×ˢ univ))
    (hr : ∀ j ∈ slots, Regular (f j))
    (hj : ∀ j ∈ slots, ∀ t, JetBound (closedBall 0 1) (f j) t 1) :
    Regular (program f) ∧ ∀ t, JetBound (closedBall 0 1) (program f) t 1 := by
  have hd : DiscRegion 𝓡 (univ : Set 𝓡) (closedBall 0 1) :=
    ⟨closedBall_mem_nhds _ one_pos, by intros; trivial⟩
  have h (j) (hj' : j ∈ slots) (t) :
      JetBound (closedBall 0 1) (fun u => f j (phase j u)) t 1 := by
    have eqn : phase j = fun u => -j + d.L * u := by funext; rw [phase]; ring
    rw [eqn]
    exact (hj j hj' _).comp_affine_one _ _ (fun y hy =>
      mem_closedBall_zero_iff.mpr (by trop [good.L_norm, mem_closedBall_zero_iff.mp hy]))
  obtain ⟨a, b⟩ := regularOn_cjet_isum (f := fun t j => f j (phase j t)) hd (atPhase hn)
    (fun j hj => (hr j hj).after (by unfold phase; fun_prop)) (fun j hj t _ => h j hj t)
  rw [isize_zero good.L_int good.L_pos.le, good.L_norm, one_mul] at b
  exact ⟨a, fun t => b t trivial⟩

/-! ### The matrix path and its generator -/

open scoped Matrix.Norms.Elementwise

abbrev proj (j) := d.P j
def compProj (j) := 1 - proj j
def field (j) := (2 : 𝓡) • proj j - compProj j

def liftMat (j) (z : 𝓡) := z ^ 2 • proj j + z⁻¹ • compProj j

lemma liftMat_one (j) : liftMat j 1 = 1 := by simp [liftMat, compProj]

variable [Params]

def shiftFrame (j u) := liftMat j (arch u) - 1
def windUp (j u) := (d.L * rush u) • field j

/-- Amplifying frame: identity plus scheduled perturbations. -/
def frame (t : 𝓡) : AsymptoticMatrix3 := program shiftFrame t + 1
/-- Frame velocity matrix (logarithmic derivative). -/
def driver (t : 𝓡) : AsymptoticMatrix3 := program windUp t

lemma quiet_shift : Quiet shiftFrame :=
  fun _ _ _ h => by rw [shiftFrame, (arch_rest h).1, liftMat_one, sub_self]

lemma quiet_wind : Quiet windUp :=
  fun _ _ _ h => by rw [windUp, (arch_rest h).2, mul_zero, zero_smul]

lemma local_frame (hj : j ∈ slots) (ht : phase j t ∈ I) :
    frame =ᶠ[𝓝 t] (fun u => liftMat j (arch (phase j u))) := by
  filter_upwards [quiet_shift.local_eq hj ht] with u hu
  rw [frame, hu]
  exact sub_add_cancel ..

lemma slot_frame (hj : j ∈ slots) (ht : phase j t ∈ I) :
    frame t = liftMat j (arch (phase j t)) :=
  (local_frame hj ht).self_of_nhds

lemma slot_driver (hj : j ∈ slots) (ht : phase j t ∈ I) :
    driver t = (d.L * rush (phase j t)) • field j :=
  (quiet_wind.local_eq hj ht).self_of_nhds

lemma frame_zero : frame 0 = 1 := by
  have e : phase 0 0 = 0 := by simp [phase]
  rw [slot_frame ends.1 (e.symm ▸ zero_I), e, (arch_rest (by norm_num)).1, liftMat_one]

lemma frame_one : frame 1 = 1 := by
  have e : phase (d.L - 1) 1 = 1 := by simp [phase]
  rw [slot_frame ends.2 (e.symm ▸ one_I), e, (arch_rest (by norm_num)).1, liftMat_one]

section
omit [Params]

lemma proj_bound (hj : j ∈ slots) : ‖proj j‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i k => ?_
  have h := norm_mono (abs_nonneg _) (good.bound j hj i k)
  rwa [norm_abs_eq_norm, norm_one] at h

lemma complement_bound (hj : j ∈ slots) : ‖compProj j‖ ≤ 1 := by
  have h1 := norm_one (α := AsymptoticMatrix3)
  rw [compProj]
  trop [h1, proj_bound hj]

lemma field_bound (hj : j ∈ slots) : ‖field j‖ ≤ 1 := by
  rw [field]
  trop [proj_bound hj, complement_bound hj]

lemma ni_proj : NearlyInternalOn proj slots := good.ni_P
lemma ni_complement : NearlyInternalOn compProj slots := (NearlyInternalOn.const 1).sub ni_proj
lemma ni_field : NearlyInternalOn field slots :=
    ((NearlyInternalOn.const _).smul ni_proj).sub ni_complement

end

lemma ni_frame : NearlyInternal frame := by
  refine (ni_program ?_).add (.const _)
  have ha := (regular_arch.after (S := slots ×ˢ univ) (.snd .id)).ni
  exact (((ha.pow 2).smul ni_proj.liftLeft).add
    ((ha.inv (fun _ _ => arch_ne _)).smul ni_complement.liftLeft)).sub (.const _)

lemma frame_bound [FarApart] (ht : t ∈ I) : ‖frame t‖ ≤ ‖mag‖ ^ 2 := by
  obtain ⟨j, hj, h⟩ := schedule ht
  rw [slot_frame hj h, liftMat]
  trop [arch_cost (phase j t), proj_bound hj, complement_bound hj]

lemma driver_price : Regular driver ∧ ∀ t, JetBound (closedBall 0 1) driver t 1 := by
  refine regular_program ?_ (fun j _ => ((RegularOn.const _).mul regular_rush).smul (.const _))
    (fun j hj t => (((JetBound.const _).mul (jet_rush t)).smul (.const _)).mono
      (by trop [good.L_norm, field_bound hj]))
  exact ((NearlyInternalOn.const _).mul (regular_rush.after (.snd .id)).ni).smul ni_field.liftLeft

lemma trace_driver (t) : (driver t).trace = 0 := by
  by_cases ht : ∃ j ∈ slots, phase j t ∈ I
  · obtain ⟨j, hj, h⟩ := ht
    have htr : (proj j).trace = 1 := good.trace j hj
    rw [slot_driver hj h]
    norm_num [field, compProj, Matrix.trace_sub, Matrix.trace_smul, htr]
  rw [driver, quiet_wind.rest ht, Matrix.trace_zero]

section
omit [Params]

lemma proj_proj (hj : j ∈ slots) : proj j * proj j = proj j := good.projector j hj
lemma proj_comp (hj : j ∈ slots) : proj j * compProj j = 0 := by
  rw [compProj, mul_sub, mul_one, proj_proj hj, sub_self]

lemma proj_lift (hj : j ∈ slots) (z) : proj j * liftMat j z = z ^ 2 • proj j := by
  rw [liftMat, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    proj_proj hj, proj_comp hj, smul_zero, add_zero]

lemma field_lift (hj : j ∈ slots) (z) :
    field j * liftMat j z = (2 * z ^ 2) • proj j + (- z⁻¹) • compProj j := by
  rw [field, sub_mul, Matrix.smul_mul, proj_lift hj, compProj, sub_mul, one_mul, proj_lift hj,
    liftMat]
  unfold compProj
  module

end

lemma frame_deriv (ht : t ∈ I) :
    HasDerivAt frame (driver t * frame t) t := by
  obtain ⟨j, hj, h⟩ := schedule ht
  rw [slot_frame hj h, slot_driver hj h, Matrix.smul_mul, field_lift hj]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (local_frame hj h)
  have hp : HasDerivAt (phase j) d.L t := by
    unfold phase
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d.L).sub_const j
  have hz : HasDerivAt (arch ∘ phase j) ((d.L * rush (phase j t)) * arch (phase j t)) t :=
    ((deriv_arch _).comp t hp).congr_deriv (by ring)
  obtain ⟨hi, hq⟩ := log_pair (z := arch ∘ phase j) (t := t) (arch_ne _) hz
  exact ((hq.smul_const _).add (hi.smul_const _)).congr_deriv
    (by simp only [Function.comp_apply]; module)

end Shuttle

/-! ## Enter, in arrival units -/

namespace Shuttle

open Workshop GermDictionary
open scoped Matrix.Norms.Elementwise

variable [Scale] [Params] [FarApart] {l : Shore} {B : ReturnData} {q : Q}

abbrev R := wi 0.92
/-- Position without amplification. -/
def station (l : Shore) (q : Q) (t : 𝓡) : ReturnData := fun x => lens • route l q t x

lemma no_reserve {x} (hx : ‖x‖ ≤ wi 0.87) : x ∉ reserve :=
  fun h => by trop [hx, reserve_norm h]

lemma room : ∃ s : Room R, ∀ x, ¬s.mask.off x → x ∉ reserve := by
  obtain ⟨s, h⟩ := Room.ball (r := wi 0.87) (R := R)
    (by trop []) (by trop []) (by trop []) (by trop [])
  exact ⟨s, fun x hx => no_reserve (h x hx)⟩

section
variable (h : Ok l B) (hq : Seal l B q)
include h hq

lemma route_tests (t) : Tests cargo (price 304) (route l q t) :=
  fun _ hx _ hy => hq.rig h.shore t (tests_id hx hy)
    (fun _ hz => cargo_basin.add_smul hx (mem_closedBall_zero_iff.mpr hy) hz)

lemma pier (t) : Here (station l q t) R :=
  ⟨(NearlyInternalOn.const _).smul
    (hq.ni.comp ((NearlyInternalOn.const _).prod .id) (mapsTo_univ ..)),
    fun _ hx _ hy => (Disc.const _).smul (route_tests h hq t hx hy),
    fun x hx => by rw [station]; trop [unit_iff.mp (hq.in_unit h.shore hx t)]⟩

lemma start_staged : Staged R lens⁻¹ (station l q 0) :=
  ⟨pier h hq _, fun x hx => by
    unfold station
    trop [(dilate lens⁻¹).le_opNorm (lens • route l q 0 x),
      hq.small_start h.shore hx, dilate_norm lens⁻¹],
    inv_pos.mpr lens_pos⟩

omit hq in
lemma scaled_mark : dilate lens⁻¹ (mark l B) = lens • mark l B := by
  rw [dilate_apply, plane_tan h.mark_last, h.mark_last, inv_inv, mul_zero, map_zero, add_zero]

lemma arrival_staged : Staged R lens⁻¹ (arrival l B q) := by
  have s := pier h hq 0
  refine ⟨⟨(NearlyInternalOn.const _).add s.ni, fun _ hx _ hy => (Disc.const _).add (s.tests hx hy),
      fun x hx => ?_⟩, fun x hx => ?_, inv_pos.mpr lens_pos⟩
  · show ‖mark l B + station l q 0 x‖ ≤ R
    trop [core_iff.mp h.mark_mem, s.bound x hx]
  · show ‖dilate lens⁻¹ (mark l B + station l q 0 x)‖ ≤ R
    rw [map_add, scaled_mark h]
    trop [core_iff.mp h.mark_mem, (start_staged h hq).reach x hx]

end

/-! ### Enter by a tiny amplified translation -/

def nudge (k : Knob) : Wind := fun _ _ => -lens • k.2.2.1

variable (s : Room R)
def embark (k : Knob) := s.amplify lens⁻¹ (nudge k)

lemma embark_device : Device (embark s) := by
  refine s.amplify_device _ (s.variable_device nudge (fun k => budget_translation _ ?_)
    (fun _ _ => funext fun _ => funext fun _ => smul_add ..)
    (fun c _ => funext fun _ => funext fun _ => smul_comm _ c _))
  have hb : ‖k.2.2.1‖ ≤ ‖k‖ := (norm_fst_le k.2.2).trans ((norm_snd_le k.2).trans (norm_snd_le k))
  show ‖ - lens • k.2.2.1‖ ≤ _
  trop [hb]

lemma embark_pass (h : Ok l B) (hq : Seal l B q) :
    Freight (embark s (knobs l B q)) (arrival l B q) (station l q 0) := by
  refine s.amplify_freight (arrival_staged h hq) (start_staged h hq) (fun x _ t _ => ?_)
  change -lens • mark l B = _
  rw [station, arrival, ← sub_sub, sub_right_comm,
    sub_self, zero_sub, map_neg, scaled_mark h, neg_smul]

/-! ### Engine prices -/

def motor : Wind := fun t x => driver t *ᵥ x

/-- Actuator: scaled dictionary on a bigger ball than the one we steer. -/
def flare (q : Q) : Wind := fun t x => (lens / mag) • d.v q t (porthole⁻¹ • x)
def engine (k : Knob) := s.cut motor + flare k.2.2.2

lemma motor_price : Budget motor 1 where
  reg := (driver_price.1.after (.fst .id)).mulVec (.snd .id)
  jet p hx := by
    have hi := (CJetOffset.id_closedBall p
      (show 0 ≤ widthJet by trop [])).mono (by trop [] : widthJet ≤ 1)
    exact (((driver_price.2 p.1).comp (ball_map hi.fst)).mulVec (hi.snd.cjet hx)).mono (by simp)
  div t x := by
    unfold motor
    rw [← trace_jacobianWithin, jacobianWithin_mulVec_id, trace_driver]

lemma flare_support {t x} (hf : flare q t x ≠ 0) : ‖x‖ ≤ R := by
  have he : d.v q t (porthole⁻¹ • x) ≠ 0 := fun he => hf (by rw [flare, he, smul_zero])
  have h := norm_mono (cmag_nonneg _) (good.supp he).1.le
  rw [norm_cmag] at h
  trop [h]

lemma flare_soft (k : Knob) : Soft (flare k.2.2.2) (noise * ‖k‖) := by
  refine soft ((RegularOn.const _).smul ((good.reg _).after
    (RegularOn.id.fst.prod ((RegularOn.const _).smul RegularOn.id.snd)))) ?_ ?_
    (fun _ _ _ hf => (flare_support hf).trans (by trop []))
  · have hk : ‖k.2.2.2‖ ≤ ‖k‖ :=
      (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))
    intro p
    have hj := CJetOffset.id_closedBall p (show 0 ≤ widthJet by trop [])
    exact ((JetBound.const _).smul ((good.jetNorm _ _).comp (ball_map
      ((hj.fst.prod (hj.snd.const_smul _)).mono (by trop []))))).mono (by trop [hk])
  · intro t x
    have hv := cdiv_on_affine (d.v k.2.2.2 t) 0 porthole⁻¹ x
    simp only [zero_add, good.div, smul_zero] at hv
    unfold flare
    rw [cdiv_smul_post, hv, smul_zero]

lemma engine_device : Device (engine s) := by
  refine lifted (s.constant motor_price) flare_soft (fun k k' => funext fun t => funext fun x => ?_)
    (fun a k => funext fun t => funext fun x => ?_)
  · simp [flare, good.add, smul_add]
  · simp only [Prod.smul_snd, Pi.smul_apply, flare, good.smul]
    exact smul_comm _ a _

lemma engine_clears (hs : ∀ x, ¬s.mask.off x → x ∉ reserve) (k) : Clears (engine s k) := by
  intro t ht x hx
  by_cases hm : s.cut motor t x = 0
  · rw [engine, Pi.add_apply, Pi.add_apply, hm, zero_add] at hx
    exact no_reserve ((flare_support hx).trans (by trop []))
  exact s.cut_local (R := reserveᶜ) hs _ ht _ hm

/-! ### Slot identity -/

/-- Amplified position (`z` is prior to amplification, lens units). -/
def rider (t z) := lens • (frame t *ᵥ z)

variable {t j : 𝓡} {z : AsymptoticVector3}

lemma rider_norm (ht : t ∈ I) (hz : z ∈ unit) : ‖rider t z‖ < ‖porthole‖ := by
  rw [rider]
  trop [norm_mulVec_le (frame t) z, frame_bound ht, unit_iff.mp hz]

omit [FarApart] in
/-- At plateau, reading at the flare scale doesn't change the P component. -/
lemma rider_proj (hj : j ∈ slots) (hm : frame t = liftMat j mag) (z) :
    proj j *ᵥ (porthole⁻¹ • rider t z) = proj j *ᵥ z := by
  have hr : porthole⁻¹ * lens * mag ^ 2 = 1 := by
    rw [mul_assoc, lens, div_mul_cancel₀ _ (pow_ne_zero _ mag_pos.ne'),
      inv_mul_cancel₀ (cpowN_pos _).ne']
  rw [rider, smul_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hm, proj_lift hj,
    Matrix.smul_mulVec, smul_smul, hr, one_smul]

omit [FarApart] in
lemma rider_transverse (hm : frame t = liftMat j mag) (hz : proj j *ᵥ z = 0) :
    rider t z = (lens / mag) • z := by
  rw [rider, hm, liftMat, Matrix.add_mulVec, Matrix.smul_mulVec, hz, smul_zero, zero_add,
    Matrix.smul_mulVec, compProj, Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_zero,
    smul_smul, div_eq_mul_inv]

lemma rider_velocity (ht : t ∈ I) (hz : z ∈ unit) :
    rider t (d.v q t z) = flare q t (rider t z) := by
  obtain ⟨j, hj, h⟩ := schedule ht
  rw [flare]
  by_cases hp : phase j t ∈ Ioo (1 / 3) (2 / 3)
  · have hm : frame t = liftMat j mag := by rw [slot_frame hj h, plateau hp]
    have hu : porthole⁻¹ • rider t z ∈ unit := unit_iff.mpr (by trop [rider_norm ht hz])
    rw [rider_transverse hm (good.shear hj h q hz).1, ← (good.shear hj h q hu).2,
      show d.P j = proj j from rfl, rider_proj hj hm]
    exact congrArg _ (good.shear hj h q hz).2.symm
  · have e x : d.v q t x = 0 := by_contra fun hn => hp (good.slot hj h hn)
    rw [e, e, rider, Matrix.mulVec_zero, smul_zero, smul_zero]

lemma rider_road (k : Knob) (ht : t ∈ I) {y : 𝓡 → AsymptoticVector3} (hz : y t ∈ unit)
    (hy : HasDerivWithinAt y (d.v k.2.2.2 t (y t)) univ t) :
    HasDerivWithinAt (fun u => rider u (y u)) (engine s k t (rider t (y t))) univ t := by
  refine ((hasDerivWithinAt_cmulVec
    (frame_deriv ht).hasDerivWithinAt hy).const_smul lens).congr_deriv ?_
  rw [engine, Pi.add_apply, Pi.add_apply,
    s.cut_on (s.core ((rider_norm ht hz).le.trans (by trop []))),
    ← rider_velocity ht hz, motor, rider, rider, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    smul_add]

lemma engine_pass (h : Ok l B) (hq : Seal l B q) :
    Freight (engine s (knobs l B q)) (station l q 0) (station l q 1) := by
  refine ⟨fun t x => rider t (route l q t x),
    ⟨(NearlyInternalOn.const _).smul ((ni_frame.comp (.fst .id) (mapsTo_univ ..)).mulVec
      (hq.ni.mono (subset_univ _))),
      fun t _ _ hx _ hy => (Disc.const _).smul ((route_tests h hq t hx hy).map
        (Matrix.mulVecLin (frame t)).toContinuousLinearMap),
      fun t ht _ hx => (rider_norm ht (hq.in_unit h.shore hx t)).le.trans (by trop []),
      fun x hx t ht =>
        (rider_road s (knobs l B q) ht (y := fun u => route l q u x) (hq.in_unit h.shore hx t)
          ((hq.drives x).deriv t trivial)).mono (subset_univ _)⟩, ?_, ?_⟩
  · intro x _
    simp only [rider, frame_zero, Matrix.one_mulVec, station]
  · intro x _
    simp only [rider, frame_one, Matrix.one_mulVec, station]

/-! ### Assemble -/

theorem enters (l : Shore) {a : 𝓡} (hz : 0 < a)
    (h₀ : ‖a‖⁻¹ ≤ price 100) (h₁ : ‖a‖ ≤ price 100) :
    ∃ F, Enters l (fun x => dilate a (Nscl • x)) F := by
  obtain ⟨s, hs⟩ := room
  refine ⟨_, (embark_device s).finish
    ((engine_device s).link (s.saddle_device 1 (a * (m l)⁻¹))), fun B h q hq => ⟨?_, ?_⟩⟩
  · have e (x) : dilate (a * (m l)⁻¹) (station l q 1 x) = dilate a (Nscl • x) := by
      rw [station, hq.finish, dilate_mul, dock_close h.shore]
    have p : Staged R (a * (m l)⁻¹) (station l q 1) :=
      ⟨pier h hq _, fun x hx => by
        rw [e]
        trop [cargo_bound hx, h₀, h₁, dilate_norm a, (dilate a).le_opNorm (Nscl • x)],
        mul_pos hz (inv_pos.mpr (m_pos h.shore))⟩
    rw [← show dilated _ _ = _ from funext e]
    exact (embark_pass s h hq).link ((engine_pass s h hq).link (p.forward s))
  · exact LocalTo.link (s.amplify_local hs) ((engine_clears s hs _).link (s.cut_local hs))

end Shuttle

variable [Scale] [Params] [FarApart]
  {l : Shore}

/-- A ready machine; with a possible final adjustment by a
volume-preserving dilate. -/
theorem machine_stretch (hl : l.Good) {z : 𝓡} (hz : 0 < z)
    (h₀ : ‖z‖⁻¹ ≤ price 100) (h₁ : ‖z‖ ≤ price 100) :
    ∃ m, Ready l m (fun x => dilate z (Nscl • x)) := by
  obtain ⟨r⟩ := recoding_exists l
  obtain ⟨_, h⟩ := placement hl
  obtain ⟨_, g⟩ := Shuttle.enters l hz h₀ h₁
  exact seal_ready hl r h g

/-- Ready for isotropic registration. -/
theorem machine (hl : l.Good) : ∃ m, Ready l m := by
  simpa only [dilate_one] using machine_stretch hl zero_lt_one (by trop []) (by trop [])

end HarmonicTransfer.TwoRegionControl.Align

end

end

end OAI.MathematicalPhysics.NavierStokes
