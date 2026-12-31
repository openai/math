module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPipeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark.Estimates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryComplete
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Changing the marking

Amend the surface in the asymptotically flat chart of the spacetime cap.
We carry its defining function along by the ambient extension of the tilt,
checking the temporal condition in the only region affected, the far zone.
Thus the same global arguments apply to the new data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open Cone.Extensions SmoothBranching.Extensions

open _root_.Filter _root_.Set Ultra News
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

variable {r : Rig} {Z Y : V 4} {a : ℝ}

/-! ## Patch of physical Cartesian coordinates -/

def spacelike : Set (V 4) := {Z | 0 < R Z ∧ |clock Z| < 1}

lemma open_spacelike : IsOpen spacelike := by
  refine isOpen_iff_mem_nhds.mpr fun Z h => ?_
  exact inter_mem (cR.continuousAt (lt_mem_nhds h.1))
    ((cd_clock h.1).continuousAt.abs (gt_mem_nhds h.2))

lemma slope_iff (h : 0 < R Z) : |clock Z| < a ↔ |Z 0| < a * R Z := by
  rw [clock, abs_div, abs_of_pos h, div_lt_iff₀ h]

lemma spacelike_smul (ha : 0 < a) (hz : Z ∈ spacelike) : a • Z ∈ spacelike := by
  constructor
  · rw [R_smul]; exact mul_pos (abs_pos.mpr ha.ne') hz.1
  · rw [clock_smul ha]; exact hz.2

abbrev flip : Map4 := invert 1

lemma flip_eq (Z) : flip Z = (Q Z)⁻¹ • Z := invert_one Z

lemma q_eq (Z) : Q Z = (R Z ^ 2 - (Z 0) ^ 2) / 2 := Q_eq Z

lemma q_pos (hz : Z ∈ spacelike) : 0 < Q Z := by
  have h := (slope_iff hz.1).mp hz.2
  rw [one_mul] at h
  exact Q_pos.mpr h

lemma flip_flip (hz : Z ∈ spacelike) : flip (flip Z) = Z :=
  invert_one_invol (q_pos hz).ne'

lemma flip_big (Z) : flip (a⁻¹ • Z) = a • flip Z := by
  rw [flip, invert_smul, inv_inv]

lemma flip_spacelike (hz : Z ∈ spacelike) : flip Z ∈ spacelike :=
  flip_eq Z ▸ spacelike_smul (inv_pos.mpr (q_pos hz)) hz

lemma flip_clean (hz : Z ∈ spacelike) : clean flip Z :=
  ⟨cd_invert 1 (q_pos hz).ne', det_jacmat_invert (pull_one _) (q_pos hz).ne'⟩

lemma clock_flip (hz : Z ∈ spacelike) : clock (flip Z) = clock Z := by
  rw [flip_eq, clock_smul (inv_pos.mpr (q_pos hz))]

def region (r : Rig) : Set (V 4) := spacelike ∩ (flip ⁻¹' r.buffer)

lemma patch (hr : r.Good) : Patch (region r) (chart r) where
  op := isOpen_iff_mem_nhds.mpr fun _ h => inter_mem (open_spacelike.mem_nhds h.1)
    ((flip_clean h.1).1.continuousAt (r.isOpen_buffer.mem_nhds h.2))
  inj X hx Z hz e := by
    rw [← flip_flip hx.1, ← flip_flip hz.1, hr.inj_YZ hx.2 hz.2 e]
  good Z hz := (show clean r.YZ (flip Z) from
    ⟨hr.cd_YZ _ hz.2, hr.det_YZ _ hz.2⟩).comp (flip_clean hz.1)

lemma face_YZ (hr : r.Good) (hy : Y ∈ r.buffer) : r.F (r.YZ Y) = -clock Y := by
  rw [hr.F_YZ _ hy, neg_div]; rfl

lemma face (hr : r.Good) (hz : Z ∈ region r) : r.F (chart r Z) = -clock Z := by
  change r.F (r.YZ (flip Z)) = _
  rw [face_YZ hr hz.2, clock_flip hz.1]

lemma late_mem (hr : r.Good) (hz : Z ∈ r.K)
    (ht : topTime - r.cap ≤ Z 0) (hs : |r.F Z| < 1) :
    Z ∈ chart r '' region r := by
  obtain ⟨y, hy, rfl⟩ := hr.K_tail.subset ⟨hz, ht⟩
  have hb := hr.sector_subset (hr.sector_wall hy)
  rw [face_YZ hr hb, abs_neg] at hs
  have hsp : y ∈ spacelike := ⟨hy.1.1, hs⟩
  exact ⟨flip y, ⟨flip_spacelike hsp, show flip (flip y) ∈ r.buffer by rwa [flip_flip hsp]⟩,
    congrArg r.YZ (flip_flip hsp)⟩

lemma enters (hr : r.Good) :
    ∃ s, ∀ x, s < rad x → r.σ x = chart r (iota x) := by
  obtain ⟨s, hs⟩ := hr.σ_tail
  refine ⟨s, fun x hx => ?_⟩
  rw [hs _ hx]
  change r.YZ _ = r.YZ (flip (iota x))
  rw [flip_eq, q_eq, R_iota, iota, tx_zero, zero_pow (by decide), sub_zero, inv_div,
    ← tx_smul, mul_zero]

lemma wall_lt (hr : r.Good) : r.wall < 1 :=
  hr.wall_lt.trans (hr.a_lt.trans (by norm_num))

def narrow (r : Rig) : Set (V 4) :=
  {Y | 0 < R Y ∧ |clock Y| < r.wall}

lemma open_narrow (r : Rig) : IsOpen (narrow r) :=
  isOpen_iff_mem_nhds.mpr fun _ h => inter_mem (cR.continuousAt (lt_mem_nhds h.1))
    ((cd_clock h.1).continuousAt.abs (gt_mem_nhds h.2))

lemma narrow_sp (hr : r.Good) : narrow r ⊆ spacelike :=
  fun _ h => ⟨h.1, h.2.trans (wall_lt hr)⟩

structure Safe (r : Rig) (Z : V 4) : Prop where
  patch : Z ∈ region r
  late : topTime - r.cap ≤ chart r Z 0
  cap : chart r Z ∈ r.K
  slope : |r.F (chart r Z)| < r.wall
  off : chart r Z ∉ scri

lemma safe_point (hr : r.Good) (hz : Z ∈ narrow r) (hg : gap (flip Z) ≤ r.cap) :
    Safe r Z := by
  have sp := narrow_sp hr hz
  have fy := flip_spacelike sp
  have hs : |ratioY (flip Z)| < r.wall :=
    show |clock (flip Z)| < _ from (clock_flip sp).symm ▸ hz.2
  have hmem : flip Z ∈ sector r.wall r.cap :=
    ⟨(mem_zone_iff_ratioY (rad_pos_iff.mp fy.1)).mpr
      ⟨(abs_lt.mp fy.2).1.le, (abs_lt.mp hs).2.le⟩, hg⟩
  have hb := hr.sector_subset (hr.sector_wall hmem)
  have hu : Z ∈ region r := ⟨sp, hb⟩
  refine ⟨hu, sub_le_sub_left hg _, hr.YZ_K hmem, ?_, fun hz' => ?_⟩
  · rw [face hr hu, abs_neg]; exact hz.2
  · have hh := (slope_iff fy.1).mp fy.2
    rw [one_mul] at hh
    exact (abs_lt.mp hh).1.ne ((hr.scri_YZ _ hb).mp hz')

abbrev Original (r : Rig) (C : Collar) (q : News) : Prop :=
  C.Cap q r.K r.F r.σ r.wall

lemma Safe.body {C : Collar} {q : News} (h : Safe r Z) (hc : Original r C q) :
    chart r Z ∈ C.body :=
  (hc.boundary _ h.cap (abs_lt.mp h.slope).1).resolve_left h.off

variable {d : Hy ℝ} {X : Hy (V 4)}

lemma late_gap (hd : Scale d) (hx : Near (𝓝 Y) X) (hy : Y ∈ spacelike) :
    Near (𝓝 0) (gap (flip (d⁻¹ • X))) := by
  have hn := hd.near.mul ((hx.map_nhds (flip_clean hy).1.continuousAt).map_nhds
    continuous_gap.continuousAt)
  rw [zero_mul] at hn
  apply hn.congr
  filter_upwards [hd.pos] with i hp
  rw [flip_big, gap_smul hp.le]

lemma near_top (r : Rig) (hd : Scale d) (hx : Near (𝓝 Y) X) (hy : Y ∈ spacelike) :
    Near (𝓝 topTime) (chart r (d⁻¹ • X) 0) := by
  have hn := (Near.const topTime).sub (late_gap hd hx hy)
  rw [sub_zero] at hn
  exact hn

lemma safe (hr : r.Good) (hd : Scale d) (hx : Near (𝓝 Y) X) (hy : Y ∈ narrow r) :
    Ev (Safe r (d⁻¹ • X)) := by
  have h := (late_gap hd hx (narrow_sp hr hy)).ev_lt (.const _) hr.cap_pos
  filter_upwards [hd.pos, hx.open (open_narrow r) hy, h] with i hp hn h
  refine safe_point hr ⟨?_, ?_⟩ h.le
  · rw [R_big hp]; exact mul_pos (inv_pos.mpr hp) hn.1
  · rw [clock_smul (inv_pos.mpr hp)]; exact hn.2

/-! ## Orientation

The original temporal coordinate z.0 is topTime plus height. Its
derivative along the positive time coordinate is positive at the
limit of any zoom, hence also through transparent adjustments.
-/

def height (Z : V 4) : ℝ := -gap (flip Z)

lemma time (r : Rig) (Z : V 4) : chart r Z 0 = topTime + height Z := rfl

lemma cd_height (hz : Z ∈ spacelike) : ContDiffAt ℝ ∞ height Z :=
  ((contDiffAt_gap (rad_pos_iff.mp (flip_spacelike hz).1)).comp Z (flip_clean hz).1).neg

lemma height_big (ha : 0 < a) (Z) : height (a⁻¹ • Z) = a * height Z := by
  rw [height, flip_big, gap_smul ha.le, height, mul_neg]

lemma height_eq (hz : Z ∈ spacelike) :
    height Z = (Z 0 - 0.4 * R Z) / Q Z := by
  rw [height, flip_eq, gap_smul (inv_pos.mpr (q_pos hz)).le,
    div_eq_inv_mul, ← mul_neg, gap, neg_sub]
  rfl

lemma uphill {x : V 3} {t : ℝ} (hz : tx t x ∈ spacelike) :
    0 < pd 0 height (tx t x) := by
  let b := rad x
  let f (s : ℝ) := s - 0.4 * b
  let q (s : ℝ) := (b ^ 2 - s ^ 2) / 2
  have rx (s) : R (tx s x) = b := congrArg rad (sp_tx ..)
  have qx (s) : Q (tx s x) = q s := by rw [q_eq, tx_zero, rx]
  have hb : 0 < b := rx t ▸ hz.1
  have hq : 0 < q t := qx t ▸ q_pos hz
  have he : (fun s => height (tx s x)) =ᶠ[𝓝 t] f / q := by
    have hc : ContinuousAt (fun s => tx s x) t :=
      (continuous_id.tx continuous_const).continuousAt
    filter_upwards [hc (open_spacelike.mem_nhds hz)] with s hs
    change tx s x ∈ spacelike at hs
    rw [height_eq hs, tx_zero, rx, qx]
    rfl
  have hf : HasDerivAt f 1 t := (hasDerivAt_id' t).sub_const _
  have hd := ((((hasDerivAt_id' t).pow 2).const_sub (b ^ 2)).div_const 2)
  norm_num at hd
  have hd' : HasDerivAt q (-t) t := by
    rwa [show -t = -(2 * t) / 2 by ring]
  rw [← (hasDerivAt_tx_left ((cd_height hz).differentiableAt (by simp))).deriv, he.deriv_eq,
    (hf.div hd' hq.ne').deriv]
  refine div_pos ?_ (sq_pos_of_pos hq)
  unfold f q
  linarith only [sq_nonneg (t - 0.4 * b), sq_pos_of_pos hb]

lemma grad_big (ha : 0 < a) (f : V 4 → ℝ) (Z) :
    grad f (a⁻¹ • Z) = a • grad (fun X => f (a⁻¹ • X)) Z := by
  apply eq_of_dot
  intro w
  rw [smul_dotProduct, grad_dot, grad_dot, fderiv_comp_smul, smul_apply,
    smul_inv_smul₀ ha.ne']

lemma grad_height_big (ha : 0 < a) (Z) :
    grad height Z = a ^ 2 • grad height (a • Z) := by
  have e := grad_big ha height (a • Z)
  rwa [inv_smul_smul₀ ha.ne', funext (height_big ha), grad_const_mul, smul_smul, ← sq] at e

lemma grad_clock_big (ha : 0 < a) (Z) :
    grad clock (a⁻¹ • Z) = a • grad clock Z := by
  rw [grad_big ha, show (fun X => clock (a⁻¹ • X)) = clock from
    funext (fun _ => clock_smul (inv_pos.mpr ha))]

abbrev axis : V 4 := Pi.single 0 1

abbrev view (r : Rig) (T : Map4) : Map4 := chart r ∘ T

lemma axis_forward {T : Map4} (ha : 0 < a) (hz : T Z ∈ spacelike)
    (hT : clean T Z) (h : clean (view r T) Z)
    (hs : 0 < ((jacmat T Z)ᵀ *ᵥ grad height (a • T Z)) 0) :
    0 < (jacmat (view r T) Z *ᵥ axis) 0 := by
  rw [jacmat_mulVec]
  change 0 < pd 0 (view r T) Z 0
  rw [← pd_apply h.diff, show (fun X => view r T X 0) = (fun X => topTime + height (T X))
    from rfl, pd_const_add]
  change 0 < grad (fun X => height (T X)) Z 0
  rw [grad_comp_transpose ((cd_height hz).differentiableAt (by simp)) hT.diff,
    grad_height_big ha, Matrix.mulVec_smul]
  exact mul_pos (sq_pos_of_pos ha) hs

variable {T : Hy Map4}

lemma slope_pos (ht : Transparent d T X Y) (hy : Y ∈ spacelike) :
    Ev (0 < ((jacmat T (d⁻¹ • X))ᵀ *ᵥ grad height (focus d T X)) 0) := by
  have hg := ht.val.map_nhds ((cd_height hy).grad (k := ∞) (by simp)).continuousAt
  have hn := ht.jac.tendsto.matrix_transpose.matrix_mulVec hg.tendsto
  rw [Matrix.transpose_one, Matrix.one_mulVec] at hn
  apply (Near.apply hn 0).ev_pos
  rw [← tx_sp Y] at hy ⊢
  exact uphill hy

/-! ## Occupancy: charts adapted to transparent adjustments -/

abbrev raw (r : Rig) (C : Collar) : Field :=
  Coord.pullback (chart r) C.physical

abbrev seen (r : Rig) (C : Collar) (T : Map4) : Field :=
  Coord.pullback T (raw r C)

abbrev coneAt (r : Rig) (C : Collar) (T : Map4) (Z : V 4) : Cone 4 :=
  (Cone.ofSlice (C.physical (view r T Z))).pull (jacmat (view r T) Z)

structure Look (r : Rig) (C : Collar) (T : Map4) (Z : V 4) : Prop where
  body : view r T Z ∈ C.body
  clean_view : clean (view r T) Z
  metric : seen r C T =ᶠ[𝓝 Z] Coord.pullback (view r T) C.physical
  good : (coneAt r C T Z).Good
  forward : 0 < (jacmat (view r T) Z *ᵥ axis) 0

structure Aligned (r : Rig) (C : Collar) (T : Map4) (Z : V 4) : Prop
    extends Look r C T Z where
  axis_temporal : (coneAt r C T Z).temporal axis
  temporal : (coneAt r C T Z).temporal (grad clock Z)

section

variable {C : Collar} {T : Map4} {q : News}

lemma look_point (hr : r.Good) (hc : Original r C q)
    (hs : Safe r (T Z)) (ht : clean T Z)
    (ha : 0 < a) (hf : 0 < ((jacmat T Z)ᵀ *ᵥ grad height (a • T Z)) 0) :
    Look r C T Z := by
  have hv := ((patch hr).good _ hs.patch).comp ht
  refine ⟨hs.body hc, hv, ?_, (hc.sliced_physical _ (hs.body hc)).good.pull hv.2,
    axis_forward ha hs.patch.1 ht hv hf⟩
  have hd := ht.1.of_le (m := 1) (by simp)
  filter_upwards [hd.eventually (by simp),
    ht.1.continuousAt ((patch hr).op.mem_nhds hs.patch)] with Y hY h
  exact (Coord.pullback_comp ((patch hr).good _ h).diff (hY.differentiableAt (by simp)) _).symm

lemma Look.value (h : Look r C T Z) : seen r C T Z = (coneAt r C T Z).g :=
  h.metric.eq_of_nhds

lemma Look.time (h : Look r C T Z)
    (hn : bil (coneAt r C T Z).g axis axis < 0) : (coneAt r C T Z).time axis :=
  ⟨(bil_pull ..).symm.trans_lt hn, h.forward⟩

lemma Aligned.slice (h : Aligned r C T Z) : Sliced (seen r C T Z) :=
  h.value.symm ▸ h.good.sliced h.axis_temporal

lemma Aligned.eq (h : Aligned r C T Z) : Cone.ofSlice (seen r C T Z) = coneAt r C T Z :=
  h.value.symm ▸ h.good.slice_eq h.axis_temporal

end

structure Room (r : Rig) (C : Hy Collar) (q : Hy News) : Prop where
  rig : r.Good
  cap : Ev (Original r C q)
  uniform : Uniform r.wall (raw r C)

variable {C : Hy Collar} {q : Hy News}

lemma look (h : Room r C q) (hd : Scale d) (ht : Transparent d T X Y) (hy : Y ∈ narrow r) :
    Ev (Look r C T (d⁻¹ • X)) := by
  filter_upwards [h.cap, hd.pos, safe h.rig hd ht.val hy, ht.cd,
    near_det ht.jac, slope_pos ht (narrow_sp h.rig hy)]
    with i hc hp hs ht hj hf
  rw [focus, inv_smul_smul₀ hp.ne'] at hs
  exact look_point h.rig hc hs ⟨ht, hj⟩ hp hf

lemma aligned (h : Room r C q) (hd : Scale d) (hx : Near (𝓝 Y) X) (hy : Y ∈ narrow r)
    (ht : Transparent d T X Y) :
    Ev (Aligned r C T (d⁻¹ • X)) := by
  let D : Hy (Cone 4) := coneAt r C T (d⁻¹ • X)
  have hl := look h hd ht hy
  have hn : Near (𝓝 (Cone.minkowski 4)) D := by
    have hm : Near (𝓝 (eta 4)) D.g :=
      (h.uniform.near hd ht ((slope_iff hy.1).mp hy.2)).congr (hl.mono fun l => l.value)
    have ha := Cone.minkowski_time_single_zero 4
    refine ((Cone.good_minkowski 4).tendsto_iff ha).mpr
      ⟨hm, hl.mono (fun l => l.good), ?_⟩
    have hb : Near (𝓝 (bil (eta 4) axis axis)) (bil D.g axis axis) :=
      hm.tendsto.bil tendsto_const_nhds tendsto_const_nhds
    filter_upwards [hl, hb.ev_lt (.const 0) ha.1] with i l lt
    exact l.time lt
  have ha := hn.tendsto.eventually_temporal tendsto_const_nhds (sliced_eta 4).temporal
  have hp : Ev (D.temporal (grad clock X)) :=
    hn.tendsto.eventually_temporal
      (hx.map_nhds ((cd_clock hy.1).grad (k := ∞) (by simp)).continuousAt)
      (temporal_grad_ratioY (rad_pos_iff.mp hy.1) (narrow_sp h.rig hy).2)
  filter_upwards [hl, ha, hp, hd.pos] with i l a t p
  exact ⟨l, a, by rw [grad_clock_big p]; exact t.smul p⟩

/-! ## Moving a cap -/

abbrev drag (r : Rig) (P : Map4) : Map4 := conjugate (region r) (chart r) P

def level (r : Rig) (P : Map4) : V 4 → ℝ := r.F ∘ Function.invFun (drag r P)

/-- License to shift a cap hypersurface in the end patch, keeping
a defining function temporal on and to the future of the new
hypersurface. -/
structure Move (r : Rig) (C : Collar) (q : News) (S : Set (V 4)) (P : Map4) : Prop where
  rig : r.Good
  old : Original r C q
  safe : ∀ Z ∈ S, Safe r Z
  closed : IsClosed S
  push : Push S P
  aligned : ∀ Z ∈ S, Aligned r C P Z

lemma clean.rank {φ : Map4} (h : clean φ Z) : Function.Injective (fderiv ℝ φ Z) := by
  intro u v huv
  apply mulVec_injective_iff_det_ne.mpr h.2
  rwa [jacmat_mulVec, jacmat_mulVec]

namespace Move

open Function

variable {C : Collar} {q : News} {S : Set (V 4)} {P : Map4} (h : Move r C q S P)
include h

lemma shift : Shift r.K (chart r '' S) (drag r P) := by
  apply (patch h.rig).transfer h.push h.closed (fun _ hz => (h.safe _ hz).patch)
  intro z hz hno
  by_cases ht : topTime - r.cap ≤ z 0
  · have hs : r.wall < |r.F z| :=
      lt_of_not_ge fun le => hno (late_mem h.rig hz ht (le.trans_lt (wall_lt h.rig)))
    filter_upwards [(h.old.cdF _ hz).continuousAt.abs (lt_mem_nhds hs)] with x hx
    rintro ⟨X, hX, rfl⟩
    exact (h.safe X hX).slope.not_gt hx
  · filter_upwards [(continuous_apply 0).continuousAt (gt_mem_nhds (not_le.mp ht))] with x hx
    rintro ⟨X, hX, rfl⟩
    exact (h.safe X hX).late.not_gt hx

lemma in_body : chart r '' S ⊆ C.body := by
  rintro _ ⟨X, hX, rfl⟩
  exact (h.safe X hX).body h.old

lemma in_cap : chart r '' S ⊆ r.K := h.in_body.trans h.old.body_sub

lemma level_drag (Z) : level r P (drag r P Z) = r.F Z :=
  congrArg r.F (h.shift.left Z)

lemma level_away (hz : Z ∈ r.K) (hs : Z ∉ chart r '' S) :
    level r P =ᶠ[𝓝 Z] r.F :=
  (h.shift.away_inv hz hs).mono fun _ => congrArg r.F

lemma cd_level (hz : Z ∈ r.K) : ContDiffAt ℝ 1 (level r P) Z :=
  (h.old.cdF _ ((h.shift.mem_inv h.in_cap).mpr hz)).comp Z
    ((h.shift.inverse h.in_cap hz).1.of_le (by simp))

lemma surface : range (drag r P ∘ r.σ) = r.K ∩ {Z | level r P Z = 0} := by
  rw [range_comp, h.old.surface]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨(h.shift.mem h.in_cap).mpr hx, (h.level_drag x).trans he⟩
  · rintro x ⟨hx, he⟩
    exact ⟨_, ⟨(h.shift.mem_inv h.in_cap).mpr hx, he⟩, h.shift.right x⟩

lemma commute (hz : Z ∈ region r) : drag r P (chart r Z) = view r P Z :=
  (patch h.rig).commute P hz

lemma match_clock (hz : Z ∈ region r) :
    (fun Y => -level r P (view r P Y)) =ᶠ[𝓝 Z] clock := by
  filter_upwards [(patch h.rig).op.mem_nhds hz] with Y hy
  rw [← h.commute hy, h.level_drag, face h.rig hy, neg_neg]

lemma temporal_at (hz : Z ∈ S) :
    (Cone.ofSlice (C.physical (view r P Z))).temporal
      (grad (fun x => -level r P x) (view r P Z)) := by
  have a := h.aligned _ hz
  have df := (h.cd_level (h.old.body_sub a.body)).differentiableAt (by simp)
  have e := grad_comp_transpose df.fun_neg a.clean_view.diff
  rw [grad_congr (h.match_clock (h.safe Z hz).patch)] at e
  rw [← Cone.pull_temporal _ a.clean_view.2, ← e]
  exact a.temporal

lemma temporal (hz : Z ∈ r.K) (hl : level r P Z ≤ 0)
    (v : V 4) (hv : (Cone.ofSlice (C.g Z)).causal v) (hn : v ≠ 0) :
    fderiv ℝ (level r P) Z v < 0 := by
  by_cases hs : Z ∈ chart r '' S
  · have : ∃ X ∈ S, view r P X = Z := by
      obtain ⟨X, hX, he⟩ := (h.shift.mem_inv (Subset.refl _)).mpr hs
      exact ⟨X, hX, by rw [← h.commute (h.safe X hX).patch, he, h.shift.right]⟩
    obtain ⟨X, hX, rfl⟩ := this
    have hp := h.temporal_at hX v ((h.old.causal_iff (h.in_body hs) v).mpr hv) hn
    rwa [grad_neg, neg_dotProduct, grad_dot, neg_pos] at hp
  · have he := h.level_away hz hs
    rw [he.fderiv_eq]
    exact h.old.temporal _ hz (he.eq_of_nhds ▸ hl) v hv hn

lemma cap : C.Cap q r.K (level r P) (drag r P ∘ r.σ) r.wall :=
  { h.old with
    cdF := fun _ => h.cd_level
    before := fun _ hz => h.old.before _ ((h.shift.mem_inv h.in_body).mpr hz)
    F_pos := by
      intro z hz
      have hs : z ∉ chart r '' S := by
        rintro ⟨X, hX, rfl⟩; exact (h.safe _ hX).off hz
      rw [(h.level_away (h.old.lower hz) hs).eq_of_nhds]
      exact h.old.F_pos z hz
    boundary := by
      intro z hz hl
      by_cases hs : z ∈ chart r '' S
      · exact .inr (h.in_body hs)
      · exact h.old.boundary _ hz ((h.level_away hz hs).eq_of_nhds ▸ hl)
    temporal := fun _ => h.temporal
    surface := h.surface
    cd := contDiff_iff_contDiffAt.mpr fun x =>
      (h.shift.good _ (h.rig.σ_mem x).1).1.comp x h.old.cd.contDiffAt
    embedding := h.shift.embedding h.old.embedding (by rw [h.old.surface]; exact inter_subset_left)
      h.in_cap
    rank := by
      intro x
      have hc := h.shift.good _ (h.rig.σ_mem x).1
      rw [fderiv_comp x hc.diff (h.old.cd.differentiable (by simp) x)]
      exact hc.rank.comp (h.old.rank x) }

end Move

/-! ## Marking for a tilted analyzer -/

abbrev width (r : Rig) := r.wall / 2

abbrev patchMap (r : Rig) := twist (width r)

def marking (r : Rig) (T : Map4) : V 3 → V 4 :=
  drag r (patchMap r T) ∘ r.σ

lemma marking_id (hr : r.Good) : marking r id = r.σ := by
  rw [marking, patchMap, twist_id, drag, (patch hr).neutral, Function.id_comp]

lemma marking_germ (hr : r.Good) {T : Map4} {x : V 3}
    (he : r.σ =ᶠ[𝓝 x] chart r ∘ iota) (hx : iota x ∈ region r) :
    marking r T =ᶠ[𝓝 x] view r T ∘ iota := by
  filter_upwards [he, cd_iota.continuous.continuousAt ((patch hr).op.mem_nhds hx)] with y h hy
  change r.σ y = chart r (iota y) at h
  rw [marking, Function.comp_apply, h, drag, (patch hr).commute _ hy, patchMap, twist_iota]
  rfl

variable {α : Hy ℝ} {B : Hy (Mat 4 4)}

lemma band_narrow (hr : r.Good) (hy : 0 < R Y) (hy' : |Y 0| ≤ width r * R Y) : Y ∈ narrow r :=
  ⟨hy, (slope_iff hy).mpr (hy'.trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hr.wall_pos) hy))⟩

lemma move (h : Room r C q) (ht : Tilt α B T) :
    Ev (Move r C q (band (width r) α) (patchMap r T)) := by
  have all : Ev (∀ Z ∈ band (width r) α,
      Safe r Z ∧ Aligned r C (patchMap r T) Z) := by
    refine ev_forall.mpr fun Z => ev_imp.mpr fun hz => ?_
    obtain ⟨d, X, Y, hd, hx, hr, hw, he⟩ := band_zoom ht.scale hz
    have hy := band_narrow h.rig hr hw
    filter_upwards [he, safe h.rig hd hx hy,
      aligned h hd hx hy (ht.clear_twist (width r) hd hx hr)] with i he hs ha
    rw [he]
    exact ⟨hs, ha⟩
  filter_upwards [h.cap, ht.push (half_pos h.rig.wall_pos), all] with i hc hp hh
  exact ⟨h.rig, hc, fun _ hz => (hh _ hz).1, closed_band .., hp, fun _ hz => (hh _ hz).2⟩

lemma mark_cap (h : Room r C q) (ht : Tilt α B T) :
    Ev (C.Cap q r.K (level r (patchMap r T)) (marking r T) r.wall) :=
  (move h ht).mono fun m => m.cap

variable {x : Hy (V 3)} {y : V 3}

lemma mark_bulk (h : Room r C q) (ht : Tilt α B T) (hx : Near (𝓝 y) x) :
    Ev (marking r T =ᶠ[𝓝 x] r.σ) := by
  have hout : Ev (r.σ x ∉ chart r '' band (width r) α) := by
    refine ev_not.mpr fun hh => ?_
    obtain ⟨Z, hz⟩ := ev_exists.mp hh
    obtain ⟨d, X, Y, hd, hX, hr, hw, he⟩ := band_zoom ht.scale hz.left
    have hy := band_narrow h.rig hr hw
    have hn : Near (𝓝 topTime) (r.σ x 0) := by
      apply (near_top r hd hX (narrow_sp h.rig hy)).congr
      filter_upwards [he, hz.right] with i he hz
      rw [← he, hz]
    have ht' := (hx.map_nhds h.rig.cd_σ.continuous.continuousAt).apply 0
    exact (h.rig.σ_inside y).2.ne (ht'.unique hn)
  filter_upwards [move h ht, hout] with i hm hs
  exact (hm.shift.away _ (h.rig.σ_mem x).1 hs).comp_tendsto h.rig.cd_σ.continuous.continuousAt

lemma mark_tail (h : Room r C q) (ht : Tilt α B T) (hd : Scale d) (hx : rad x ≐ 1) :
    Ev ((marking r T =ᶠ[𝓝 (d⁻¹ • x)] view r T ∘ iota) ∧
      Aligned r C T (iota (d⁻¹ • x))) := by
  obtain ⟨s, hs⟩ := enters h.rig
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  have hi := hn.map_nhds cd_iota.continuous.continuousAt
  have hy' : iota y ∈ narrow r := by
    constructor
    · rw [R_iota]; exact rad_pos_iff.mpr hy
    · rw [clock, iota, tx_zero, zero_div, abs_zero]; exact h.rig.wall_pos
  filter_upwards [Read.far_germ s hd hn hy, safe h.rig hd hi hy',
    aligned h hd hi hy' (ht.clear hd hn hy)] with i hg hs' ha
  rw [← iota_smul] at hs' ha
  refine ⟨marking_germ h.rig ?_ hs'.patch, ha⟩
  exact (continuous_rad.continuousAt.eventually
    (lt_mem_nhds hg.self_of_nhds)).mono fun _ hz => hs _ hz

/-! ## The marked data -/

abbrev marked (r : Rig) (C : Collar) (T : Map4) : Data :=
  sliceData C.physical (marking r T)

abbrev previous (r : Rig) (C : Collar) : Data :=
  sliceData C.physical r.σ

lemma marked_id (hr : r.Good) (C : Collar) : marked r C id = previous r C := by
  rw [marked, marking_id hr, previous]

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable [SurfaceAPI]

lemma bulk_data (h : Room r C q) (ht : Tilt α B T) (hx : Near (𝓝 y) x) :
    Ev (marked r C T =ᶠ[𝓝 x] previous r C) := by
  filter_upwards [mark_bulk h ht hx] with i hi
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  exact data_congr hz

variable [Lor.PathTheory] [Lor.LimitAPI]

lemma marked_vac (h : Room r C q) (ht : Tilt α B T) :
    Ev ((marked r C T).SmoothVac) :=
  (mark_cap h ht).mono fun hc => smoothVac_dev hc.dev

lemma previous_vac (h : Room r C q) : Ev ((previous r C).SmoothVac) :=
  h.cap.mono fun hc => smoothVac_dev hc.dev

variable [SecondAPI]

omit [Lor.PathTheory] [Lor.LimitAPI] in
lemma read_point {C : Collar} {T : Map4} {x : V 3} {q : News}
    (hc : C.Valid q) (ha : Aligned r C T (iota x))
    (he : marking r T =ᶠ[𝓝 x] view r T ∘ iota) (hv : (marked r C T).SmoothVac) :
    marked r C T x = Read.data (seen r C T) x := by
  have hp : (sliceData C.physical (view r T ∘ iota) x).1.PosDef := by
    rw [← data_congr he]
    exact (hv.vac _).pos
  have hm : Coord.IsMetricAt 1 C.physical (view r T (iota x)) :=
    (hc.regular_lor.of_le (by simp)).isMetricAt_flat ha.body
  rw [marked, data_congr he, ← data_ambient hm (hc.sliced_physical _ ha.body)
    (cd_iota.contDiffAt.of_le (by decide)) (ha.clean_view.1.of_le (by decide)) ha.clean_view.2
    ha.metric ha.eq hp]
  exact Read.data_lor ha.slice

lemma reads (h : Room r C q) (ht : Tilt α B T) :
    Reads (raw r C) T (marked r C T) := by
  intro d x hd hx
  filter_upwards [h.cap, mark_tail h ht hd hx, marked_vac h ht] with i hc h hv
  exact read_point hc.toValid h.2 h.1 hv

lemma previous_reads (h : Room r C q) (ha : Scale α) :
    Reads (raw r C) id (previous r C) := by
  intro d x hd hx
  filter_upwards [reads h (Tilt.identity ha) hd hx] with i hi
  rwa [marked_id h.rig] at hi

lemma wide_change (h : Room r C q) (ht : Tilt α B T) (hb : Ev (pull (eta 4) B = eta 4)) (j : ℕ) :
    Near (𝓝 0) (wideSq j (marked r C T - previous r C)) := by
  apply Decay.wide_small (ht.scale.rpow (t := 0.01) (by norm_num)).tiny
  · intro x y hx
    apply AllJetAt.zero.congr
    filter_upwards [bulk_data h ht hx] with i hi
    exact hi.mono fun _ he => sub_eq_zero.mpr he
  · intro d x y p
    simp only [zoom_sub]
    exact compare (reads h ht) ht (previous_reads h ht.scale) h.uniform hb ⟨p.pos, p.tiny⟩
      (near_same (p.near.map_nhds continuous_rad.continuousAt) (rad_pos_iff.mpr p.ne).ne')

variable [WideAPI]

omit [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [Lor.LimitAPI] in
lemma nudge {d : Data} {D E : Hy Data} {j : ℕ} {u : Set Data}
    (hu : WideOpen j u) (h : d ∈ u)
    (hd : Ev (D.SmoothVac)) (hv : Ev (E.SmoothVac))
    (hd' : Near (𝓝 0) (wideSq j (D - d))) (hn : Near (𝓝 0) (wideSq j (E - D))) :
    Ev (E ∈ u) := by
  have hw := hu.wide _ h
  obtain ⟨δ, hδ, he⟩ := hu.isOpen _ h
  have hadd := hn.add hd'
  have hsum := hadd.add hadd
  rw [zero_add, zero_add] at hsum
  filter_upwards [hv, hd, hsum.ev_lt (.const δ) hδ] with i hv hd h
  have hc := hd.contDiff j
  have lt : wideSq j (E - d) < δ := by
    rw [← sub_add_sub_cancel E D d]
    apply (WideAPI.add_le ((hv.contDiff j).sub hc) (hc.sub (hw.contDiff j))).trans_lt
    rwa [two_mul]
  exact he _ (Wide.of_sub hv hw (lt.trans_le le_top)) lt

/-! ## Combined input: coarse uniform decay + per-solution gauged expansion -/

end

section

open Filter Set Ultra News
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open Cartan (Conn GeometryAPI)

abbrev input (r : Rig) (A : Conn) (I : V 4 → V 6) :=
  Coord.pullback (chart r) (physical A I)

def Gauged (g : Field) (b : Blueprint) : Prop :=
  ∃ W, Decline W ∧ Models g b (fun Z => b.B *ᵥ W Z)

variable {r : Rig} {ε : Hy ℝ} {g : Hy Field} {b : Hy Blueprint}

lemma from_gauge (he : Scale ε) (hg : Ev (Gauged g b)) (hb : ‖b.B - 1‖ ≺ 1) :
    ∃ (α : Hy ℝ) (T : Hy Map4), Tilt α b.B T ∧ Ev (Models g b T) := by
  obtain ⟨W, hw⟩ := ev_exists.mp hg
  let α : Hy ℝ := ‖b.B - 1‖ + ε
  have ha : Scale α :=
    ⟨he.pos.mono (fun hp => add_pos_of_nonneg_of_pos (norm_nonneg _) hp), hb.add he.tiny⟩
  have le : ‖b.B - 1‖ ≲ α := .of_le (.of_forall (norm_nonneg _))
    (he.pos.mono fun hp => le_add_of_nonneg_right hp.le)
  obtain ⟨T, ht, hm⟩ := tilt ha le hw.left
  refine ⟨α, T, ht, ?_⟩
  filter_upwards [hw.right, hm] with i h h'
  exact h.germ h'

lemma after_adjust {A : Conn} {I : V 4 → V 6} {b : Blueprint} {W : Map4}
    (ha : Gauge.Accurate (Pipe.metric r b.B A I) b.H W)
    (hl : pull (eta 4) b.B = eta 4) (hd : b.B.det ≠ 0) :
    Gauged (input r A I) b := by
  refine ⟨W, ?_, ?_⟩
  all_goals
    intro d x hd' hx
    obtain ⟨y, hn, hy⟩ := spatial_shadow hx
    have t := ha d (iota x) (iota y) hd'.pos hd'.tiny
      (hn.map_nhds cd_iota.continuous.continuousAt) (tx_zero ..)
      (by rwa [iota, sp_tx])
  · refine ⟨t.1.congr ?_, t.2.2⟩
    filter_upwards [hd'.nz] with i h
    exact .of_forall fun _ => by
      simp only [Pi.sub_apply, focus, id_eq, smul_sub, smul_inv_smul₀ h]
  · simp only [input, change_frame hl hd]
    exact t.2.1

theorem markingAPI [G.GAPI] [PipeAPI] [GaugeAPI] [GeometryAPI] [SurfaceAPI] [SecondAPI]
    [WideAPI] [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [CurvatureAPI] [UAPI] [Cau.CBG40] :
    MarkAPI where
  recover {r k o f A ε I b c j u} lat tint recIn sealed hv hb hu hr := by
    have p : Perturb r A ε I := ⟨recIn, sealed.mono fun h => h.toCapSolution⟩
    let C : Hy Collar := Seal.collar r k A I
    have h : Room r C f :=
      ⟨p.toGood, sealed.mono fun h => h.cap, p.wall_pos,
        fun hd hx hy => PipeAPI.uniform p hd.pos hd.tiny hx hy⟩
    have hg : Ev (Gauged (raw r C) b) := by
      have hn := add_tiny (.const 1) hb
      filter_upwards [hn.tendsto.eventually (PipeAPI.rough lat), near_det hn,
        sealed, tint, hv] with i he hd hs ht hv
      obtain ⟨W, ha⟩ := GaugeAPI.adjust hv.rest (he rfl ht hs hv)
      exact after_adjust ha hv.lorentz hd
    obtain ⟨α, T, ht, hm⟩ := from_gauge ⟨p.pos, p.tiny⟩ hg hb
    have stitched := Reads.stitched (reads h ht) hm (hv.mono fun v => v.rest)
    have shift := wide_change h ht (hv.mono fun v => v.lorentz) j
    have vp := previous_vac h
    have he := nudge hu hr vp (marked_vac h ht)
      (p.wide vp (hu.wide _ hr).toSmoothVac j) shift
    filter_upwards [he, stitched, mark_cap h ht] with i he hs hc
    exact ⟨_, he, hs, fun _ _ _ _ => hc.retarded⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Mark.markingAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark
