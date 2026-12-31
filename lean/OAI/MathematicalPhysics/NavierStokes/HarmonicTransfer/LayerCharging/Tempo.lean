module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params] [FarApart]

theorem hours_lo : hours.lo = ChargingGeometry.entry := by
  change (0.4 : 𝓡) = 2 / 5
  norm_num

theorem join_mem : ChargingGeometry.join ∈ hours.dom :=
  hours.Icc_dom ⟨by rw [hours_lo]; norm_num [ChargingGeometry.entry, ChargingGeometry.join],
    le_trans (by norm_num [ChargingGeometry.join]) hours_core⟩

theorem calm_mem : ChargingGeometry.calm ∈ hours.dom :=
  hours.Icc_dom ⟨by rw [hours_lo]; norm_num [ChargingGeometry.entry, ChargingGeometry.calm],
    le_trans (by norm_num [ChargingGeometry.calm]) hours_core⟩

private theorem late {t} (ht : t ∈ hours.dom) : Slot.t0 / 4 ≤ 1 - t := by
  obtain ⟨s, ⟨_, hs⟩, hn⟩ := ht
  change ‖t - s‖ ≤ scalePowerNorm (-10) at hn
  have h : t - s < Slot.t0 / 4 :=
    col_lt (div_nonneg Slot.t0_pos.le (by norm_num)) (hn.trans_lt (by trop []))
  change s ≤ 1 - Slot.t0 / 2 at hs
  linarith only [hs, h]

theorem one_sub_pos {t} (ht : t ∈ hours.dom) : 0 < 1 - t :=
  (div_pos Slot.t0_pos (by norm_num)).trans_le (late ht)

theorem hours_left {t} (ht : t ∈ hours.dom) : ‖Slot.t0‖ ≤ ‖1 - t‖ := by
  simpa only [norm_div, norm_ofNat_col, div_one] using
    norm_mono (div_nonneg Slot.t0_pos.le (by norm_num)) (late ht)

theorem norm_one_sub_le {t} (ht : t ∈ hours.dom) : ‖1 - t‖ ≤ 1 :=
  um_sub norm_one.le (hours.norm_le ht)

variable {slow : Bool}

theorem tempo_one_le {t} (ht : t ∈ hours.dom) : 1 ≤ tempo slow t := by
  unfold tempo
  split
  · exact le_rfl
  · exact (one_le_inv₀ (norm_pos_iff.mpr (one_sub_pos ht).ne')).mpr (norm_one_sub_le ht)

theorem tempo_pos {t} (ht : t ∈ hours.dom) : 0 < tempo slow t :=
  lt_of_lt_of_le zero_lt_one (tempo_one_le ht)

theorem tempo_le {t} (ht : t ∈ hours.dom) : tempo slow t ≤ ‖Slot.t0‖⁻¹ := by
  unfold tempo
  split
  · trop []
  · exact inv_anti₀ (norm_pos_iff.mpr Slot.t0_pos.ne') (hours_left ht)

omit [Params] [FarApart] in
theorem tempo_eq {t u} (h : ‖u - t‖ < (tempo slow t)⁻¹) : tempo slow u = tempo slow t := by
  unfold tempo at *
  split_ifs at *
  · rfl
  · rw [inv_inv] at h
    rw [← sub_sub_sub_cancel_right (1 : 𝓡) u t]
    trop [h]

private theorem tempo_mono :
    MonotoneOn (tempo slow) hours.dom := by
  intro _ hx _ hy h
  unfold tempo
  split
  · exact le_rfl
  exact inv_anti₀ (norm_pos_iff.mpr (one_sub_pos hy).ne')
    (norm_mono (one_sub_pos hy).le (sub_le_sub_left h 1))

/-- A full time-scale step, into a region of no larger rate:
the rate sublevel set is an interval, and contains the core times. -/
private theorem tempo_step {t} (ht : t ∈ hours.dom) :
    ∃ s : 𝓡, ‖s‖ = (tempo slow t)⁻¹ ∧
      ∀ z ∈ Icc (0 : 𝓡) 1, t + z * s ∈ hours.dom ∧ tempo slow (t + z * s) ≤ tempo slow t := by
  let S := {u ∈ hours.dom | tempo slow u ≤ tempo slow t}
  have ord : OrdConnected S := by
    constructor
    intro x hx y hy z hz
    have m := hours.ordConnected.out hx.1 hy.1 hz
    exact ⟨m, (tempo_mono m hy.1 hz.2).trans hy.2⟩
  have c : tempo slow ChargingGeometry.calm = 1 := by
    rw [tempo, show 1 - ChargingGeometry.calm = (2 : 𝓡) / 5 by norm_num [ChargingGeometry.calm]]
    simp only [norm_div, norm_ofNat_col, div_one, inv_one, ite_self]
  have m := c.trans_le (tempo_one_le (slow := slow) ht)
  have j := tempo_mono (slow := slow) join_mem calm_mem
    (by norm_num [ChargingGeometry.calm, ChargingGeometry.join])
  refine col_inward ord ⟨join_mem, j.trans m⟩ ⟨calm_mem, m⟩
    (inv_pos.mpr (tempo_pos ht)) ?_ ⟨ht, le_rfl⟩
  rw [show ChargingGeometry.calm - ChargingGeometry.join =
    (1 : 𝓡) / 10 by norm_num [ChargingGeometry.calm, ChargingGeometry.join],
    norm_div, norm_one, norm_ofNat_col, div_one]
  exact inv_le_one_of_one_le₀ (tempo_one_le ht)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}
variable [Screen a]

theorem tempo_ok : a.RateOK Frame.et (fun x => tempo slow (Frame.t x)) where
  pos _ hx := tempo_pos (Screen.point_mem hx).1
  step x hx := by
    have ht : Frame.t x ∈ hours.dom := (Screen.point_mem hx).1
    obtain ⟨s, hs, h⟩ := tempo_step (slow := slow) ht
    refine ⟨s, hs, fun z hz => ?_⟩
    rw [show x + (z * s) • Frame.et = Frame.setT x (Frame.t x + z * s) by simp [Frame.setT],
      Frame.t_setT]
    exact ⟨Screen.setT_mem hx (h z hz).1, (h z hz).2⟩
  stable x hx w hw z hz := by
    apply (tempo_eq _).le
    rw [map_add, map_smul, add_sub_cancel_left, norm_smul]
    have ht : Frame.t x ∈ hours.dom := (Screen.point_mem hx).1
    have hw' : ‖Frame.t w‖ ≤ scalePowerNorm (-10) := (Screen.point_cap hw).1
    trop [hw', hz, tempo_le (slow := slow) ht, tempo_pos (slow := slow) ht]

theorem q_ok {r : ℝ} (hr : 1 ≤ r) : plain.RateOK (0, 1) (fun _ => r) :=
  (qBand.rateOK (by change (1 : 𝓡) ≤ 4 - 1 / 2; norm_num) hr).right

/-! ## Time primitive -/

theorem pd_since (f : TrigonometricField a) {v : X} (hv : Frame.t v = 0) :
    TrigonometricField.pd v (since f) = since (TrigonometricField.pd v f) := by
  rw [since_def]
  exact (clockAxis a).pd_prim_perp join_mem f hv

theorem since_star (f : TrigonometricField a) : since (star f) = star (since f) := by
  rw [since_def]
  exact (clockAxis a).prim_star join_mem f

theorem ni_setT (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    NearlyInternalOn (fun t => f (Frame.setT x t)) hours.dom :=
  (clockAxis a).ni_set _ hx

theorem hours_interval {x} (hx : x ∈ a.dom) : uIcc ChargingGeometry.join (Frame.t x) ⊆ hours.dom :=
  hours.ordConnected.uIcc_subset join_mem (Screen.point_mem hx).1

theorem hours_dist {t u} (ht : t ∈ hours.dom) (hu : u ∈ hours.dom) : ‖t - u‖ ≤ 1 :=
  um_sub (hours.norm_le ht) (hours.norm_le hu)

theorem since_apply (f : TrigonometricField a) {x} (hx : x ∈ a.dom) :
    since f x = intervalIntegral ChargingGeometry.join (Frame.t x) (fun t => f (Frame.setT x t)) := by
  rw [since_def]
  exact (clockAxis a).prim_apply join_mem _ hx

theorem norm_since (f : TrigonometricField a) : ‖since f‖ ≤ ‖f‖ := by
  rw [since_def]
  simpa using (clockAxis a).norm_prim_le join_mem f (fun _ ht => hours_dist ht join_mem)

theorem dt_since (f : TrigonometricField a) : TrigonometricField.dt (since f) = f := by
  rw [since_def]
  exact (clockAxis a).pd_prim join_mem f

theorem dz_since (f : TrigonometricField a) :
    TrigonometricField.dz (since f) = since (TrigonometricField.dz f) :=
  pd_since _ Frame.t_ez

theorem dqP_since (f : Plain) : dqP (since f) = since (dqP f) :=
  pd_since _ (by rfl)

/-- Pointwise time loss like inverse distance integrates at unit cost. -/
theorem norm_intervalIntegral_le_time {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {t u} (ht : t ∈ hours.dom) (hu : u ∈ hours.dom)
    {f : 𝓡 → Y} (hf : NearlyInternalOn f (uIcc t u)) {A : ℝ}
    (h : ∀ s ∈ uIcc t u, ‖f s‖ ≤ A * ‖1 - s‖⁻¹) :
    ‖intervalIntegral t u f‖ ≤ A := by
  have pos (s) (hs : s ∈ uIcc t u) := one_sub_pos (hours.ordConnected.uIcc_subset ht hu hs)
  have hA : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h _ left_mem_uIcc))
      (inv_pos.mpr (norm_pos_iff.mpr (one_sub_pos ht).ne'))
  have hn : NearlyInternalOn (fun s => 1 - s) (uIcc t u) := .sub (.const _) .id
  have hg := hn.inv (fun s hs => (pos s hs).ne')
  have hl := (niOn_clog.comp hn (fun s hs => (pos s hs).ne')).neg
  refine (norm_intervalIntegral_le_norm_intervalIntegral hf hg
    (fun s hs => inv_nonneg.mpr (pos s hs).le) hA
    (fun s hs => by rw [norm_inv]; exact h s hs)).trans (mul_le_of_le_one_right hA ?_)
  rw [hg.intervalIntegral_eq_sub hl]
  · exact um_sub ((norm_neg _).trans_le (norm_clog_le _)) ((norm_neg _).trans_le (norm_clog_le _))
  · intro s hs
    simpa using! ((hasDerivAt_clog (pos s (uIoo_subset_uIcc_self hs)).ne').comp s
      ((hasDerivAt_id' s).const_sub 1)).neg

theorem since_bound (f : TrigonometricField a) {x} (hx : x ∈ a.dom) {A : ℝ}
    (h : ∀ t ∈ uIcc ChargingGeometry.join (Frame.t x), ‖f (Frame.setT x t)‖ ≤ A * ‖1 - t‖⁻¹) :
    ‖since f x‖ ≤ A := by
  rw [since_apply _ hx]
  exact norm_intervalIntegral_le_time join_mem (Screen.point_mem hx).1
    ((ni_setT f hx).mono (hours_interval hx)) h

/-!
## Spatial scale for the symbolic calculus

Persistence of the scales, and promoted caps.
-/

theorem tempo_relax {t} (ht : t ∈ hours.dom) : tempo slow t ≤ tempo false t := by
  cases slow
  · exact le_rfl
  · exact tempo_one_le ht

omit [Params] [FarApart] in
theorem Bc_le_inv_q : ‖Bc‖ ≤ qBand.radius⁻¹ := by
  change ‖Bc‖ ≤ (Real.exp (-1e26))⁻¹
  trop []

variable {r : ℝ}

variable [MovingLoop]

theorem horizCap_sub {p} (hp : p ∈ skin.dom) : horizCap slow p ⊆ MovingLoop.cap p :=
  fun _ h => ⟨le_trans h.1 (inv_le_one_of_one_le₀ (tempo_one_le hp.1)), h.2⟩

theorem horizNear.norm_g {p p'} (h : horizNear slow p p') (hp : p ∈ skin.dom) :
    ‖MovingLoop.g p'‖ = ‖MovingLoop.g p‖ :=
  MovingLoop.norm_g_eq (h.1.trans_le (inv_le_one_of_one_le₀ (tempo_one_le hp.1))) h.2

theorem horizNear_self {p} (hp : p ∈ skin.dom) : horizNear slow p p := by
  simp [horizNear, tempo_pos hp.1, (MovingLoop.g_pos p).ne']

theorem plainNear_self {x} (hx : x ∈ plain.dom) (hr : 1 ≤ r) : plainNear slow r x x := by
  have : 0 < r := zero_lt_one.trans_le hr
  simp [plainNear, yBand.radius_pos, this]
  exact horizNear_self hx.1.1

theorem plainNear.strengthen {x y} (h : plainNear false r x y) (hx : x ∈ plain.dom) :
    plainNear slow r x y :=
  ⟨⟨⟨h.1.1.1.trans_le (inv_anti₀ (tempo_pos hx.1.1.1) (tempo_relax hx.1.1.1)), h.1.1.2⟩,
    h.1.2⟩, h.2⟩

omit [Params] [FarApart] in
-- Use internal first hitting to get a full-sized step. Any shorter
-- displacement is strictly inside the rate box, where the change
-- doesn't yet reach the original metric value (in valuation).
private theorem space_step (p) : ∃ s : 𝓡, ‖s‖ = ‖MovingLoop.g p‖⁻¹ ∧
    ∀ t ∈ Icc (0 : 𝓡) 1, ‖MovingLoop.g (p.1, p.2 + t * s)‖ ≤ ‖MovingLoop.g p‖ := by
  let f (a : 𝓡) := MovingLoop.g (p.1, p.2 + a)
  let r := (MovingLoop.g p)⁻¹
  let G := ‖MovingLoop.g p‖
  have i {s} (x : ∀ a ∈ uIcc 0 s, ‖f a‖ ≤ G) (t) (ht : t ∈ Icc (0 : 𝓡) 1) :
      ‖f (t * s)‖ ≤ G :=
    x _ (by simpa using lerp_uIcc ht 0 s)
  by_cases h : ∀ a ∈ uIcc 0 r, ‖f a‖ ≤ G
  · exact ⟨r, norm_inv _, i h⟩
  push Not at h
  obtain ⟨a, ha, large⟩ := h
  have hf : NearlyInternal f := MovingLoop.regular_g.ni.after
    ((NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).add NearlyInternalOn.id))
  have hn := (hf.sub (NearlyInternalOn.const (MovingLoop.g p))).mono (subset_univ (uIcc 0 a))
  obtain ⟨s, hs, e, m⟩ := hn.norm_hit (R := G) (by simp [f, G]) (by unfold G at *; trop [large])
  refine ⟨s, le_antisymm ((dc_norm_step hs).trans ((dc_norm_step ha).trans_eq
    (norm_inv _))) (not_lt.mp ?_), i (fun x hx => um_stay le_rfl (m x hx))⟩
  intro l
  exact e.not_lt (MovingLoop.norm_g_sub_lt (by simp) (by simpa using l))

section
variable [MovingLoop.Wind] [MovingLoop.Room]

theorem horizNear.norm_r {p p'} (h : horizNear slow p p') (hp : p ∈ skin.dom) :
    ‖MovingLoop.r p'‖ = ‖MovingLoop.r p‖ :=
  MovingLoop.norm_r_eq (h.1.trans_le (inv_le_one_of_one_le₀ (tempo_one_le hp.1))) h.2

theorem horizNear.weight_eq {p p'} (h : horizNear slow p p') (hp : p ∈ skin.dom) :
    MovingLoop.weight p' = MovingLoop.weight p := by
  rw [MovingLoop.weight_eq, MovingLoop.weight_eq, h.norm_g hp, h.norm_r hp]

theorem skin_cap_sub {p} (hp : p ∈ skin.dom) : skin.cap ⊆ horizCap slow p := by
  have h₁ : scalePowerNorm (-10) ≤ (tempo slow p.1)⁻¹ := by
    trop [tempo_pos (slow := slow) hp.1, tempo_le (slow := slow) hp.1]
  have h₂ : scalePowerNorm (-10) ≤ ‖MovingLoop.g p‖⁻¹ := by
    trop [MovingLoop.one_le_g p, MovingLoop.Room.g_upper p]
  exact fun v hv => ⟨le_trans hv.1 h₁, le_trans hv.2 h₂⟩

theorem plain_cap_sub' {x} (hx : x ∈ plain.dom)
    (hr : 1 ≤ r) (hr' : r ≤ qBand.radius⁻¹) :
    plain.cap ⊆ plainCap slow r x := fun v hv =>
  ⟨⟨skin_cap_sub hx.1.1 hv.1.1, hv.1.2⟩, le_trans hv.2 (by
    simpa using inv_anti₀ (zero_lt_one.trans_le hr) hr')⟩

theorem plain_cap_sub {x} (hx : x ∈ plain.dom)
    (hr : 1 ≤ r) (hr' : r ≤ ‖Bc‖) :
    plain.cap ⊆ plainCap slow r x :=
  plain_cap_sub' hx hr (hr'.trans Bc_le_inv_q)

theorem space_ok : a.RateOK Frame.ez (fun x => ‖MovingLoop.g (point x)‖) where
  pos _ _ := norm_pos_iff.mpr (MovingLoop.g_pos _).ne'
  step x hx := by
    obtain ⟨s, he, h⟩ := space_step (point x)
    refine ⟨s, he, fun t ht => ?_⟩
    rw [show x + (t * s) • Frame.ez = Frame.setZ x (Frame.z x + t * s) by simp [Frame.setZ]]
    refine ⟨Screen.setZ_mem hx _, ?_⟩
    simpa only [point, Frame.t_setZ, Frame.z_setZ] using h t ht
  stable x hx w hw t ht := by
    have cap := skin_cap_sub (slow := true) (Screen.point_mem hx) (Screen.point_cap hw)
    apply (MovingLoop.norm_g_eq _ _).le
    · change ‖Frame.t _ - Frame.t x‖ < 1
      rw [map_add, map_smul, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa [tempo] using cap.1)).trans_lt ht
    · change ‖Frame.z _ - Frame.z x‖ < _
      rw [map_add, map_smul, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left cap.2 (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (inv_pos.mpr (norm_pos_iff.mpr (MovingLoop.g_pos _).ne')) ht)

end

/-! ## Near boxes -/

theorem horizNear.cap_eq {p q} (h : horizNear slow p q) (hp : p ∈ skin.dom) :
    horizCap slow q = horizCap slow p := by
  rw [horizCap, horizCap, h.norm_g hp, tempo_eq h.1]

theorem horizNear.trans {p q z} (h : horizNear slow p q) (k : horizNear slow q z)
    (hp : p ∈ skin.dom) : horizNear slow p z := by
  unfold horizNear at k
  rw [tempo_eq h.1, h.norm_g hp] at k
  exact ⟨um_trans_lt k.1 h.1, um_trans_lt k.2 h.2⟩

theorem horizNear.symm {p q} (h : horizNear slow p q) (hp : p ∈ skin.dom) :
    horizNear slow q p := by
  rw [horizNear, tempo_eq h.1, h.norm_g hp, norm_sub_rev p.1, norm_sub_rev p.2]
  exact h

theorem plainNear.cap_eq {x y} (h : plainNear slow r x y) (hx : x ∈ plain.dom) :
    plainCap slow r y = plainCap slow r x := by
  rw [plainCap, plainCap, h.1.1.cap_eq hx.1.1]

theorem plainNear.trans {x y z} (h : plainNear slow r x y) (k : plainNear slow r y z)
    (hx : x ∈ plain.dom) : plainNear slow r x z :=
  ⟨⟨h.1.1.trans k.1.1 hx.1.1, um_trans_lt k.1.2 h.1.2⟩, um_trans_lt k.2 h.2⟩

theorem plainNear.symm {x y} (h : plainNear slow r x y) (hx : x ∈ plain.dom) :
    plainNear slow r y x :=
  ⟨⟨h.1.1.symm hx.1.1, (norm_sub_rev ..).trans_lt h.1.2⟩, (norm_sub_rev ..).trans_lt h.2⟩

omit [MovingLoop] in
theorem plain_chord {x y} (hx : x ∈ plain.dom) (hy : y ∈ plain.dom)
    (t : 𝓡) (ht : t ∈ Icc 0 1) : x + t • (y - x) ∈ plain.dom := by
  have aux {b : Band} {u v} (hu : u ∈ b.dom) (hv : v ∈ b.dom) : u + t * (v - u) ∈ b.dom := by
    exact b.ordConnected.uIcc_subset hu hv
      ((convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ht)
  exact ⟨⟨⟨aux hx.1.1.1 hy.1.1.1, trivial⟩, aux hx.1.2 hy.1.2⟩, aux hx.2 hy.2⟩

omit [Params] [FarApart] [MovingLoop] in
private theorem short {u v t : 𝓡} (ht : ‖t‖ ≤ 1) {A : ℝ} (h : ‖v - u‖ < A) :
    ‖u + t * (v - u) - u‖ < A := by
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt h

omit [Params] [FarApart] in
theorem plainNear.chord {x y} (h : plainNear slow r x y) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    plainNear slow r x (x + t • (y - x)) :=
  ⟨⟨⟨short ht h.1.1.1, short ht h.1.1.2⟩, short ht h.1.2⟩, short ht h.2⟩

theorem plainNear.stable_local {x y} (h : plainNear slow r x y)
    (hx : x ∈ plain.dom) (hy : y ∈ plain.dom) {f : Plain}
    (hj : ∀ z ∈ plain.dom, plainNear slow r x z → JetBound (plainCap slow r z) f z ‖f z‖) :
    ‖f y‖ = ‖f x‖ ∧ (0 < ‖f x‖ → ‖f y - f x‖ < ‖f x‖) := by
  refine chord_stable f.reg plain.isOpen (plain_chord hx hy) (fun t ht B hB _ hb => ?_)
  have hn := h.chord ((norm_mono ht.1 ht.2).trans_eq norm_one)
  refine (hj _ (plain_chord hx hy t ht) hn).dirDerivWithin_lt hB ?_
  rw [hn.cap_eq hx]
  have hr := (div_le_one hB).mpr hb
  exact SlackAt.prod (.prod
    (.prod (.ball_one hr h.1.1.1) (.ball_one hr h.1.1.2))
    (.ball_one hr h.1.2)) (.ball_one hr h.2)

theorem plainNear.stable {x y} (h : plainNear slow r x y)
    (hx : x ∈ plain.dom) (hy : y ∈ plain.dom) {f : Plain}
    (hj : ∀ z ∈ plain.dom, JetBound (plainCap slow r z) f z ‖f z‖) :
    ‖f y‖ = ‖f x‖ :=
  (h.stable_local hx hy (fun z hz _ => hj z hz)).1

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
