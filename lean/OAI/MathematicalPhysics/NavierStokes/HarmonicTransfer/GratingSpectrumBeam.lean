module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrum.Scan
import OAI.Analysis.AsymptoticField.Offset
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol

/-!
# Injecting the grating

The speed profiles give freely streaming beams, and an auxiliary family
where the profile's time argument doesn't incur the travel delay.
For both we want the full compact symbol property. Separate out the
chirp to reduce to directional estimates on the envelope and a support
condition, via `Compact.beam`. The estimates follow from the jet bounds
and localization for the speed profiles.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.GratingSpectrum

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {w : Width} {b : Skt} {i : Label}

open Compact

/-! ## Age and spatial cutoff -/

/-- The live injection or its frozen version. See `frost`. -/
public inductive Method where
  | live
  | frozen

open Method

variable {m : Method} {x : Coord}

/-- Time for sampling the profile. -/
@[expose] public def age : Method → Coord → 𝓡
  | live, x => Frame.t x - Frame.z x / x.2
  | frozen, x => Frame.t x

/-- Supported spatial width (smaller for frozen by explicit cutoff `hood`). -/
@[expose] public def breadth : Method → Label → ℝ
  | live, _ => ‖emissionTimescale‖
  | frozen, i => radius i

theorem breadth_lb : radius i ≤ breadth m i := by
  cases m
  · exact radius_lt.le
  · exact le_rfl

theorem breadth_le : breadth m i ≤ ‖emissionTimescale‖ := by
  cases m
  · exact le_rfl
  · exact radius_lt.le

theorem breadth_one : 1 ≤ breadth m i :=
  le_trans (by tfast) (radius_lb.trans breadth_lb)

def hood : Method → Label → 𝓡 → 𝓡
  | live, _ => fun _ => 1
  | frozen, i => ccut (cpowN (Real.log (radius i)))

theorem size : ‖cpowN (Real.log (radius i))‖ = radius i := by
  rw [norm_cpowN, Real.exp_log radius_pos]

theorem hood_neg : hood m (-i) = hood m i := by
  classical
  have h : radius (-i) = radius i := if_congr Label.isK_neg rfl rfl
  cases m
  · rfl
  · rw [hood, hood, h]

theorem hood_one {z : 𝓡} (hz : ‖z‖ < radius i) : hood m i z = 1 := by
  cases m
  · rfl
  · exact ccut_eq_one_of_lt (cpowN_pos _) (size.symm ▸ hz)

theorem hood_zero {z : 𝓡} (hz : radius i < ‖z‖) : hood frozen i z = 0 :=
  ccut_eq_zero_of_lt (cpowN_pos _) (size.trans_lt hz)

theorem jet_hood (m i z) :
    JetBound {v | ‖v‖ ≤ max ‖z‖ (breadth m i)} (hood m i) z 1 := by
  cases m
  · exact (JetBound.const _).mono norm_one.le
  · have h := cjet_ccut (cpowN_pos (Real.log (radius i))) z
    rw [size] at h
    exact h

theorem reg_age : RegularOn (age m) qSlab.dom := by
  cases m
  · exact RegularOn.id.fst.fst.fst.sub
      (RegularOn.id.fst.fst.snd.div RegularOn.id.snd (fun _ hx => qBand.ne hx.2))
  · exact RegularOn.id.fst.fst.fst

theorem cap_age (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ ‖emissionTimescale‖) :
    PositiveOrderJetBound qSlab.cap (age m) x zTile.cap := by
  have h := PositiveOrderJetBound.id (x := x) (mem_of_mem_nhds qSlab.cap_mem) le_rfl
  cases m with
  | frozen => exact h.fst.fst.fst
  | live =>
    have hn := norm_of_mem_qBand hx.2
    have hq := h.snd.toOffset qBand.radius_pos.le
    have ht := h.fst.fst.fst.toOffset Time.cap_pos.le
    have hz' : CJetOffset qSlab.cap Frame.z x ‖K‖⁻¹ := h.fst.fst.snd.toOffset Time.cap_pos.le
    refine ((ht.sub (hz'.div hq (qBand.ne hx.2) (by rw [hn]; tfast))).mono ?_).toMap
    rw [hn, inv_one, mul_one, one_mul, mul_one]
    exact max_le le_rfl (max_le le_rfl
      ((mul_le_mul_of_nonneg_right hz qBand.radius_pos.le).trans (by tfast)))

/-! ## Pulses and injections -/

variable {f : TrigonometricField slab}

/-- Unchirped pulse. -/
def rawBeam (m : Method) (i : Label) (f : TrigonometricField slab) (x : Coord) : 𝓒 :=
  hood m i (Frame.z x) • prism i f (age m x, x.2)

theorem rawBeam_prism (hn : rawBeam m i f x ≠ 0) : prism i f (age m x, x.2) ≠ 0 :=
  fun h => hn (by rw [rawBeam, h, smul_zero])

theorem rawBeam_width (hx : x ∈ qSlab.dom) (hn : rawBeam m i f x ≠ 0) :
    ‖Frame.z x‖ ≤ breadth m i := by
  cases m with
  | frozen =>
    by_contra! h
    exact hn (by rw [rawBeam, hood_zero h, zero_smul])
  | live =>
    have ha := prism_time hx.2 (rawBeam_prism hn)
    have ht := Time.norm_le (Panel.t_dom hx)
    unfold breadth
    rw [age] at ha
    trop [ha, ht, norm_of_mem_qBand hx.2]

theorem rawBeam_far (hx : x ∈ qSlab.dom) (hz : ‖emissionTimescale‖ < ‖Frame.z x‖) :
    rawBeam m i f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [ev_dom hx, (isOpen_lt continuous_const Frame.z.continuous.norm).mem_nhds hz]
    with y hy hz'
  by_contra hn
  exact (not_lt_of_ge ((rawBeam_width hy hn).trans breadth_le)) hz'

theorem fits_beam (m i f) : qSlab.Fits (rawBeam m i f) := by
  constructor
  · have hh : Regular (hood m i) := by
      cases m
      · exact RegularOn.const _
      · exact regular_ccut _
    exact (hh.after RegularOn.id.fst.fst.snd).smul
      ((prism i f).reg.comp (reg_age.prod RegularOn.id.snd) (fun x hx => qmem _ hx.2))
  refine ⟨‖prism i f‖, fun x hx => ?_⟩
  rcases le_or_gt ‖Frame.z x‖ ‖emissionTimescale‖ with hz | hz
  · have h := PositiveOrderJetBound.id (x := x) (mem_of_mem_nhds qSlab.cap_mem) le_rfl
    have hh : JetBound qSlab.cap (fun y => hood m i (Frame.z y)) x 1 :=
      (jet_hood ..).comp (f := Frame.z) (h.fst.fst.snd.mono (fun _ hv =>
        le_trans hv (le_trans (le_trans (by tfast) breadth_one) (le_max_right ..))))
    exact (hh.smul (((prism i f).jet (qmem _ hx.2)).comp (f := fun y => (age m y, y.2))
      ((cap_age hx hz).prod h.snd))).mono (one_mul _).le
  · exact (JetBound.zero (norm_nonneg _)).congr (rawBeam_far hx hz)

def beam (m : Method) (i : Label) : TrigonometricField slab →ₗ[𝓒] TrigonometricField qSlab where
  toFun f := TrigonometricField.of _ (fits_beam m i f)
  map_add' f g := by
    apply TrigonometricField.ext; intro x hx
    simp only [TrigonometricField.add_apply,
      TrigonometricField.of_apply _ _ hx, rawBeam, map_add, smul_add]
  map_smul' d f := by
    apply TrigonometricField.ext; intro x hx
    simp only [TrigonometricField.smul_apply, TrigonometricField.of_apply _ _ hx, rawBeam, map_smul]
    exact smul_comm ..

theorem beam_apply (m i f) (hx : x ∈ qSlab.dom) : beam m i f x = rawBeam m i f x :=
  TrigonometricField.of_apply _ (fits_beam ..) hx

/-- Chirped injection from grating data. -/
public def send (m : Method) (i : Label) : TrigonometricField slab →ₗ[𝓒] TrigonometricField qSlab :=
  (LinearMap.mulLeft 𝓒 (star (chirp i))).comp (beam m i)

theorem send_eq (m i f) (hx : x ∈ qSlab.dom) :
    send m i f x = wave (-Label.ω i * age live x) * rawBeam m i f x := by
  change star (chirp i x) * beam m i f x = _
  rw [beam_apply _ _ _ hx]
  by_cases hn : rawBeam m i f x = 0
  · rw [hn, mul_zero, mul_zero]
  rw [chirp_apply _ hx ((rawBeam_width hx hn).trans breadth_le),
    star_wave, neg_neg, phase, neg_mul, ← mul_neg, age, neg_sub]

public theorem send_live (i f) (hx : x ∈ qSlab.dom) :
    send live i f x = wave (-Label.ω i * age live x) * prism i f (age live x, x.2) := by
  rw [send_eq _ _ _ hx, rawBeam, hood, one_smul]

public theorem send_frozen (i f) (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < radius i) :
    send frozen i f x =
      wave (-Label.ω i * age live x) * prism i f (Frame.t x, x.2) := by
  rw [send_eq _ _ _ hx, rawBeam, hood_one hz, one_smul]
  rfl

public theorem send_nonzero (hx : x ∈ qSlab.dom) (hn : send m i f x ≠ 0) :
    ‖Frame.z x‖ ≤ breadth m i ∧ prism i f (age m x, x.2) ≠ 0 :=
  have h : rawBeam m i f x ≠ 0 := fun e => hn (by rw [send_eq _ _ _ hx, e, mul_zero])
  ⟨rawBeam_width hx h, rawBeam_prism h⟩

public theorem norm_send_apply (m i f) (hx : x ∈ qSlab.dom) :
    ‖send m i f x‖ ≤ ‖prism i f (age m x, x.2)‖ := by
  rw [send_eq _ _ _ hx, norm_mul, norm_wave, one_mul, rawBeam, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (jet_hood ..).norm

public theorem norm_send (m i f) : ‖send m i f‖ ≤ ‖prism i f‖ :=
  TrigonometricField.norm_le fun _ hx => (norm_send_apply _ _ _ hx).trans
    ((prism i f).norm_apply_le _)

public theorem star_send (m i f) : send m (-i) (star f) = star (send m i f) := by
  apply TrigonometricField.ext; intro x hx
  rw [TrigonometricField.star_apply, send_eq _ _ _ hx,
    send_eq _ _ _ hx, star_mul', star_wave, map_neg,
    ← neg_mul, rawBeam, rawBeam, prism_star, hood_neg, star_smul, star_trivial (hood ..)]
  rfl

/-! ## Line computations -/

variable {v : Coord}

theorem age_line (hv : v.2 = 0) (x : Coord) (s : 𝓡) : age live (x + s • v) =
    age live x + s * (Frame.t v - Frame.z v / x.2) := by
  rw [age, q_fixed hv, age]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem invariant (i f) (hx : x ∈ qSlab.dom)
    (hv : v.2 = 0) (hd : Frame.t v = Frame.z v / x.2) :
    TrigonometricField.pd v (send live i f) x = 0 := by
  apply (pd_dir _ hx v).unique
  refine (hasDerivAt_const (0 : 𝓡) (send live i f x)).congr_of_eventuallyEq ?_
  filter_upwards [dir_mem v hx] with s hs
  rw [send_live i f hs, send_live i f hx, age_line hv, q_fixed hv, hd, sub_self, mul_zero,
    add_zero]

public theorem rate_y (i f) :
    TrigonometricField.Rate ((0, 1), 0) (fun _ => 1) (send live i f) :=
  .of_pd_eq_zero (fun _ _ => zero_le_one) (TrigonometricField.ext fun x hx =>
    invariant i f hx rfl (zero_div x.2).symm)

public theorem send_free (i f) (hx : x ∈ qSlab.dom) :
    TrigonometricField.pd Frame.et (send live i f) x +
      (x.2 : 𝓒) * TrigonometricField.pd Frame.ez (send live i f) x = 0 := by
  have h : TrigonometricField.pd (Frame.et + x.2 • Frame.ez) (send live i f) x = 0 := by
    apply invariant _ _ hx
    · change 0 + x.2 • (0 : 𝓡) = 0
      simp
    · rw [map_add, map_smul, Frame.t_et, Frame.t_ez, map_add, map_smul, Frame.z_et, Frame.z_ez]
      simp [qBand.ne hx.2]
  rwa [TrigonometricField.pd_add_dir, TrigonometricField.pd_smul_dir,
    TrigonometricField.add_apply, TrigonometricField.smul_apply, Algebra.smul_def] at h

/-! ## Symbol estimates -/

variable {r m₀ : ℝ}

theorem line (hx : x ∈ qSlab.dom) (hr : 0 < r) {g : TrigonometricField qSlab}
    (h : JetBound {u | ‖u‖ ≤ r⁻¹} (fun s : 𝓡 => g (x + s • v)) 0 m₀) :
    TrigonometricField.RateAt v r g x m₀ := by
  have hx' : x + (0 : 𝓡) • v ∈ qSlab.dom := by rwa [zero_smul, add_zero]
  simpa using (TrigonometricField.rateAt_iff_cjet_line hr hx').mpr h

theorem linearMap (a d : 𝓡) (hr : 0 < r) (hd : r⁻¹ * ‖d‖ ≤ m₀) :
    PositiveOrderJetBound {u | ‖u‖ ≤ r⁻¹} (fun s => a + s * d) 0 {u | ‖u‖ ≤ m₀} := by
  have h := CJetOffset.id_box (0 : 𝓡) (inv_pos.mpr hr).le
  exact (((h.mul_const d).const_add a).mono hd).toMap

/-- Constant-direction test for a line along which age varies affinely. -/
theorem beam_line (hb : GrateShape w b) (hx : x ∈ qSlab.dom) (hr : 0 < r)
    (d : 𝓡)
    (ha : ∀ᶠ s : 𝓡 in 𝓝 0, age m (x + s • v) = age m x + s * d)
    (hd : r⁻¹ * ‖d‖ ≤ (tr w i)⁻¹)
    (hz : r⁻¹ * ‖Frame.z v‖ ≤ max ‖Frame.z x‖ (breadth m i))
    (hq : r⁻¹ * ‖v.2‖ ≤ ‖B‖⁻¹) :
    TrigonometricField.RateAt v r (beam m i (b i)) x (‖B‖ * ‖b i‖) := by
  let P := {u : 𝓡 | ‖u‖ ≤ r⁻¹}
  let e (s : 𝓡) := (age m x + s * d, x.2 + s * v.2)
  have he : PositiveOrderJetBound P e 0 (jetBox w i ‖B‖) :=
    (linearMap _ _ hr hd).prod (linearMap _ _ hr hq)
  have pr := prism_jet hb i (age m x) hx.2
  rw [← show e 0 = (age m x, x.2) by simp [e]] at pr
  have hoodJet : JetBound P (fun s => hood m i (Frame.z x + s * Frame.z v)) 0 1 := by
    have j := jet_hood m i (Frame.z x)
    apply JetBound.comp (x := 0) (g := hood m i)
      (f := fun s => Frame.z x + s * Frame.z v) _ (linearMap _ _ hr hz)
    simpa using j
  apply line hx hr
  refine ((hoodJet.smul (pr.comp he)).mono (one_mul _).le).congr ?_
  filter_upwards [ha, dir_mem v hx] with s hs h
  rw [beam_apply _ _ _ h, rawBeam, hs, map_add, map_smul]
  rfl

theorem beam_zero (hx : x ∈ qSlab.dom) (hr : 0 < r)
    (h : ∀ᶠ s : 𝓡 in 𝓝 0, rawBeam m i (b i) (x + s • v) = 0) :
    TrigonometricField.RateAt v r (beam m i (b i)) x (‖B‖ * ‖b i‖) := by
  apply line hx hr
  refine (JetBound.zero (by positivity)).congr ?_
  filter_upwards [h, dir_mem v hx] with s hs h'
  rw [beam_apply _ _ _ h']
  exact hs

theorem beam_far (hx : x ∈ qSlab.dom) (hr : 0 < r) (hz : ‖emissionTimescale‖ < ‖Frame.z x‖) :
    TrigonometricField.RateAt v r (beam m i (b i)) x (‖B‖ * ‖b i‖) := by
  exact beam_zero hx hr ((dir_lim x v).eventually (rawBeam_far hx hz))

theorem beam_t (hb : GrateShape w b) (m i) :
    TrigonometricField.Rate Frame.et (fun _ => w.tRate) (beam m i (b i)) := by
  refine ⟨_, fun x hx => beam_line hb hx w.tRate_pos 1 (Eventually.of_forall fun s => ?_) ?_ ?_ ?_⟩
  · cases m with
    | live => rw [age_line rfl, Frame.t_et, Frame.z_et, zero_div, sub_zero]
    | frozen => rw [age, age, map_add, map_smul, Frame.t_et, smul_eq_mul]
  · rw [norm_one, mul_one]
    exact inv_anti₀ tr_pos tr_le
  · rw [Frame.z_et, norm_zero, mul_zero]
    exact le_max_of_le_left (norm_nonneg _)
  · change _ * ‖(0 : 𝓡)‖ ≤ _
    rw [norm_zero, mul_zero]; tfast

/-- Radial direction moves z and speed proportionally; no age variation. -/
theorem radial_hold (hz : ‖Frame.z x‖ ≤ ‖emissionTimescale‖) :
    ∀ᶠ s : 𝓡 in 𝓝 0, age m (x + s • radial x) = age m x + s * 0 := by
  have h : ∀ᶠ s : 𝓡 in 𝓝 0, 1 + s ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
  filter_upwards [h] with s hs
  rw [mul_zero, add_zero]
  cases m with
  | frozen => rw [age, age, map_add, map_smul, t_radial, smul_zero, add_zero]
  | live =>
    rw [age, age, map_add, map_smul, t_radial, smul_zero, add_zero,
      map_add, map_smul, z_radial, arm, ite_eq_left hz]
    rw [Prod.snd_add, Prod.smul_snd, snd_radial, smul_eq_mul, smul_eq_mul,
      ← one_add_mul, ← one_add_mul, mul_div_mul_left _ _ hs]

theorem beam_rad (hb : GrateShape w b) (m i) :
    Radial w (beam m i (b i)) := by
  refine ⟨‖B‖ * ‖b i‖, fun x hx => ?_⟩
  have hp := rad_pos w (Frame.z x)
  rcases lt_or_ge ‖emissionTimescale‖ ‖Frame.z x‖ with hz | hz
  · exact beam_far hx hp hz
  refine beam_line hb hx hp 0 (radial_hold hz) ?_ ?_ ?_
  · rw [norm_zero, mul_zero]; exact inv_nonneg.mpr tr_pos.le
  · rw [z_radial, arm, ite_eq_left hz]
    exact le_max_of_le_left (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (rad_one ..).le))
  · rw [snd_radial, norm_of_mem_qBand hx.2, mul_one]
    exact inv_anti₀ (by tfast) (rad_le ..)

abbrev zBeam (w : Width) (x : Coord) := min (envRate w x) (xRate w (Frame.z x) x.2)

theorem zpos : 0 < zBeam w x :=
  lt_min (env_pos ..) (x_pos ..)

theorem ztime (hz : ‖Frame.z x‖ ≤ ‖emissionTimescale‖) (hc : Central x.2) :
    tr w i ≤ zBeam w x := by
  apply tr_le.trans
  apply le_min
  · exact w.tRate_le.trans (le_trans (by tfast) (env_lower ..))
  cases w with
  | wide =>
    rw [xRate, ite_eq_left ⟨rfl, hz, hc⟩]
    exact le_max_right ..
  | narrow =>
    exact le_trans (by tfast) ((phase_near hz).trans (phase_le_x ..))

/-- The era condition can force a small rate. A frozen high mode
cutoff would be too narrow, but the mode is then absent. -/
theorem zhood
    (he : w = .narrow → Era (Frame.t x) → m = frozen → ¬ Label.isK i) :
    (zBeam w x)⁻¹ ≤ max ‖Frame.z x‖ (breadth m i) := by
  have ha : (eraRate w (Frame.t x))⁻¹ ≤ breadth m i := by
    unfold eraRate
    split
    next h =>
      cases m with
      | live => tfast
      | frozen => rw [breadth, radius, ite_eq_right (he h.1 h.2 rfl)]; tfast
    · exact (inv_anti₀ (by tfast) w.rho_le_zMax).trans (radius_lb.trans breadth_lb)
  have hb : min (eraRate w (Frame.t x)) (‖B‖ / max 1 ‖Frame.z x‖) ≤ zBeam w x :=
    min_le_min (era_env ..) (phase_le_x ..)
  trop [hb, ha, eraRate_pos w (Frame.t x), breadth_one (m := m) (i := i)]

theorem central (hb : GrateShape w b) {q a} (hq : q ∈ qBand.dom)
    (hn : prism i (b i) (a, q) ≠ 0) : Central q := by
  have hp := (prism_pitch hb hq hn).1
  rcases hb.k_or_d (prism_ne hn) with k | d
  · exact Or.inl ((hp.nearK k).trans_lt (by tfast))
  · exact Or.inr ((hp.nearD d).trans_lt (by tfast))

theorem beam_z (hb : GrateShape w b) (m i) :
    TrigonometricField.Rate Frame.ez (zBeam w) (beam m i (b i)) := by
  refine ⟨‖B‖ * ‖b i‖, fun x hx => ?_⟩
  rcases lt_or_ge ‖emissionTimescale‖ ‖Frame.z x‖ with hz | hz
  · exact beam_far hx zpos hz
  -- Unless the whole axial line is zero for these times and speeds,
  -- the speed is central (so axial rate budget covers age variation),
  -- and in the narrow era we're not asking for a frozen high mode
  -- (so we can cover the spatial cutoff too).
  by_cases h : ∀ s : 𝓡, rawBeam m i (b i) (x + s • Frame.ez) = 0
  · exact beam_zero hx zpos (Eventually.of_forall h)
  obtain ⟨s, hn⟩ := not_forall.mp h
  have hp := rawBeam_prism hn
  rw [q_fixed rfl] at hp
  have hc := central hb hx.2 hp
  have he : w = .narrow → Era (Frame.t x) → m = frozen → ¬ Label.isK i := by
    rintro rfl ht rfl hi
    rw [age, map_add, map_smul, Frame.t_ez, smul_zero, add_zero] at hp
    exact hp (prism_era hb hi ht hx.2)
  obtain ⟨d, hd, ha⟩ : ∃ d : 𝓡, ‖d‖ ≤ 1 ∧ ∀ s : 𝓡,
      age m (x + s • Frame.ez) = age m x + s * d := by
    cases m with
    | live =>
      refine ⟨_, ?_, age_line rfl x⟩
      rw [Frame.t_ez, zero_sub, norm_neg, norm_div, norm_of_mem_qBand hx.2, Frame.z_ez,
        norm_one, div_one]
    | frozen =>
      refine ⟨0, by simp, fun s => ?_⟩
      rw [age, age, map_add, map_smul, Frame.t_ez, smul_eq_mul]
  refine beam_line hb hx zpos d (Eventually.of_forall ha) ?_ ?_ ?_
  · exact (mul_le_of_le_one_right (inv_nonneg.mpr zpos.le) hd).trans
      (inv_anti₀ tr_pos (ztime hz hc))
  · rw [Frame.z_ez, norm_one, mul_one]
    exact zhood he
  · change _ * ‖(0 : 𝓡)‖ ≤ _
    rw [norm_zero, mul_zero]; tfast

public theorem send_symbol (hb : GrateShape w b) (m i) :
    Symbol w i (send m i (b i)) := by
  refine Compact.beam (beam_t hb m i) (beam_z hb m i) (beam_rad hb m i) ?_
  intro x hx hn
  rw [beam_apply _ _ _ hx] at hn
  refine ⟨fun _ => (rawBeam_width hx hn).trans breadth_le, ?_⟩
  apply (prism_pitch hb hx.2 (rawBeam_prism hn)).2.trans
  cases m
  · exact le_max_right ..
  · exact le_max_left ..

end HarmonicTransfer.GratingSpectrum

end

end OAI.MathematicalPhysics.NavierStokes
