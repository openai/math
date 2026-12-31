module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarFrameAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Tab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A completion patch for gluing

The far patch with closed core, extended metric through null infinity, and
conformal factor that interpolates to the trivial one on the entry overlap.
`c` is a constant choice of length unit. Given estimates with margins, we get
the glue-ready properties (`WorldReady.margin`); and the completed sky in
a larger ambient tab containing this patch (`WorldReady.sky_ok`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cone.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Set Topology Glue
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

/-- The closed core of the far patch. -/
def core (G T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Icc 0 G ∧ t x ≤ T}

structure WorldReady (k : ℕ∞ω) (h : V 4 → Mat 4 4) (G T : ℝ) : Prop where
  min : 30 ≤ k
  max : k ≤ ∞
  estimates : ∃ T', T < T' ∧ ∃ C, SkyEst 3 h G T' C
  vacuum : ∀ x ∈ core G T, ∀ᶠ z in 𝓝 x, 0 < z 0 →
    DN (h z) z ∧ ContDiffAt ℝ k (phys h) z ∧ Coord.ricci (phys h) z = 0

def denominator (G c : ℝ) (x : V 4) : ℝ :=
  let r := Real.smoothTransition (3 * x 0 / G - 1)
  (1 - r) * c + r * y x

def tab (h : V 4 → Mat 4 4) (G c : ℝ) : Tab where
  N := flat 4
  h := ⟨fun x => cone ((c / denominator G c x)^2 • hExt h x) x⟩
  Ω x := y x / denominator G c x

variable {h : V 4 → Mat 4 4} {k : ℕ∞ω} {G T c : ℝ} {x : V 4}

lemma WorldReady.G_pos (w : WorldReady k h G T) : 0 < G := by
  obtain ⟨_, _, _, e⟩ := w.estimates
  exact e.G_pos

lemma core_iff : x ∈ core G T ↔
    x 0 ∈ Icc 0 G ∧ Real.exp (-T) ≤ rad (sp x) where
  mp hx := ⟨hx.2.1, (Real.exp_le_exp.mpr (neg_le_neg hx.2.2)).trans_eq (exp_neg_t hx.1)⟩
  mpr hx := by
    have hsp := rad_pos_iff.mp ((Real.exp_pos _).trans_le hx.2)
    exact ⟨hsp, hx.1, neg_le_neg_iff.mp
      (Real.exp_le_exp.mp (hx.2.trans_eq (exp_neg_t hsp).symm))⟩

lemma isClosed_core (G T : ℝ) : IsClosed (core G T) := by
  simp_rw [show core G T = {x : V 4 | x 0 ∈ Icc 0 G} ∩
    {x | Real.exp (-T) ≤ rad (sp x)} from Set.ext fun _ => core_iff]
  exact (isClosed_Icc.preimage (continuous_apply _)).inter
    (isClosed_le continuous_const (continuous_rad.comp continuous_sp))

lemma face_subset_core (hG : 0 < G) : face T ⊆ core G T := fun _ hx =>
  ⟨hx.1, ⟨hx.2.1.ge, hx.2.1.trans_le hG.le⟩, hx.2.2.le⟩

lemma denominator_low (hG : 0 < G) (hx : x 0 ≤ G / 3) : denominator G c x = c := by
  have hh : 3 * x 0 / G - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hG).mpr (by linarith))
  simp [denominator, Real.smoothTransition.zero_of_nonpos hh]

lemma denominator_high (hG : 0 < G) (hx : 2 * G / 3 ≤ x 0) : denominator G c x = y x := by
  have hh : 1 ≤ 3 * x 0 / G - 1 := le_sub_iff_add_le.mpr ((le_div_iff₀ hG).mpr (by linarith))
  simp [denominator, Real.smoothTransition.one_of_one_le hh]

lemma denominator_pos (hG : 0 < G) (hc : 0 < c) (x : V 4) : 0 < denominator G c x := by
  by_cases hx : x 0 ≤ G / 3
  · rwa [denominator_low hG hx]
  have hy : 0 < y x := y_pos.mpr (by linarith)
  have hh : 0 < 3 * x 0 / G - 1 := sub_pos.mpr ((lt_div_iff₀ hG).mpr (by linarith))
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hc.le)
    (mul_pos (Real.smoothTransition.pos_of_pos hh) hy)

lemma cd_denominator (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ (denominator G c) x := by
  have hr : ContDiffAt ℝ ∞ (fun x : V 4 => Real.smoothTransition (3 * x 0 / G - 1)) x :=
    Real.smoothTransition.contDiffAt.comp x
      (((contDiffAt_const.mul (contDiff_apply ..).contDiffAt).div_const _).sub contDiffAt_const)
  exact ((contDiffAt_const.sub hr).mul contDiffAt_const).add (hr.mul (contDiffAt_y hx))

lemma tab_cone (x : V 4) :
    (tab h G c).h.cone x = cone ((tab h G c).h.mat x) x := rfl

lemma tab_cd (hG : 0 < G) (hc : 0 < c) (hx : sp x ≠ 0) :
    CdAt (flat 4) line ∞ (tab h G c).Ω x :=
  (cdAt_iff_contDiffAt (flat 4) line).mpr
    ((contDiffAt_y hx).div (cd_denominator hx) (denominator_pos hG hc _).ne')

lemma tab_Ω_pos (hG : 0 < G) (hc : 0 < c) :
    0 < (tab h G c).Ω x ↔ 0 < x 0 :=
  (div_pos_iff_of_pos_right (denominator_pos hG hc _)).trans y_pos

lemma tab_Ω_nonneg (hG : 0 < G) (hc : 0 < c) :
    0 ≤ (tab h G c).Ω x ↔ 0 ≤ x 0 :=
  (le_div_iff₀ (denominator_pos hG hc _)).trans (by rw [zero_mul]; exact y_nonneg)

lemma tab_Ω_low (hG : 0 < G) (hx : x 0 ≤ G / 3) :
    (tab h G c).Ω x = y x / c :=
  congrArg (y x / ·) (denominator_low hG hx)

lemma tab_Ω_high (hG : 0 < G) (hx : 2 * G / 3 ≤ x 0) :
    (tab h G c).Ω x = 1 := by
  have hy : 0 < y x := y_pos.mpr (by linarith)
  exact (congrArg (y x / ·) (denominator_high hG hx)).trans (div_self hy.ne')

lemma tab_gate (hG : 0 < G) (hx : x 0 = G) :
    ∀ᶠ z in 𝓝 x, (tab h G c).Ω z = 1 := by
  have hh : 2 * G / 3 < x 0 := by linarith
  exact ((continuous_apply _).continuousAt.eventually (le_mem_nhds hh)).mono fun _ =>
    tab_Ω_high hG

lemma tab_h_mat (x : V 4) :
    (tab h G c).h.mat x = (c / denominator G c x)^2 • hExt h x := rfl

lemma tab_face (hG : 0 < G) (hc : 0 < c) (hx : x 0 = 0) :
    ∀ᶠ z in 𝓝 x, (tab h G c).h.cone z = (farLor h).cone z ∧
      (tab h G c).Ω z = y z / c := by
  have hh : x 0 < G / 3 := by linarith
  filter_upwards [(continuous_apply _).continuousAt.eventually (ge_mem_nhds hh)] with z hz
  refine ⟨?_, tab_Ω_low hG hz⟩
  erw [tab_cone, tab_h_mat, denominator_low hG hz, div_self hc.ne', one_pow, one_smul]
  rfl

lemma tab_g_mat (hG : 0 < G) (hc : 0 < c) (hx : 0 < x 0) :
    (tab h G c).g.mat x = c^2 • phys h x := by
  have hp : 0 < (tab h G c).Ω x := (tab_Ω_pos hG hc).mpr hx
  have hy := y_pos.mpr hx
  have hd := denominator_pos hG hc x
  unfold Lor.mat
  erw [Tab.g_cone, ite_eq_left hp, Cone.scale_g]
  change ((y x / denominator G c x)^2)⁻¹ • (tab h G c).h.mat x = _
  rw [tab_h_mat, hExt_pos hx, phys, smul_smul, smul_smul]
  congr 1
  field_simp

lemma cone_smul {m : Mat 4 4} {r : ℝ} (hr : 0 < r) :
    cone (r • m) x = (cone m x).scale r := by
  refine Cone.ext rfl ?_
  funext v
  simp only [Cone.scale, cone, Cone.ofTemporal, smul_bil]
  have hh : r * bil m v v < 0 ↔ bil m v v < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr (b := bil m v v) (c := 0))
  rw [hh]

lemma tab_g_cone (x : V 4) :
    (tab h G c).g.cone x = cone ((tab h G c).g.mat x) x := by
  unfold Lor.mat
  erw [Tab.g_cone, Cone.scale_g, cone_smul]
  · rfl
  split_ifs with hp
  · exact inv_pos.mpr (sq_pos_of_pos hp)
  exact one_pos

lemma tab_same (hG : 0 < G) (hc : 0 < c) : (tab h G c).h.SameCones (farLor h) := by
  have hp (x : V 4) : 0 < (c / denominator G c x)^2 :=
    sq_pos_of_pos (div_pos hc (denominator_pos hG hc x))
  constructor
  · funext x
    unfold Lor.time
    erw [tab_cone, tab_h_mat, cone_smul (hp x)]
    rfl
  · funext x v
    apply propext
    unfold Lor.causal
    erw [tab_cone, tab_h_mat, cone_smul (hp x), Cone.scale_causal _ (hp x)]
    rfl

lemma dn_smul {m : Mat 4 4} {r : ℝ} (hh : DN m x) (hr : 0 < r) :
    DN (r • m) x where
  toLorentz := hh.toLorentz.smul hr
  sp_ne := hh.sp_ne
  null_t := by rw [Coord.inv_smul, smul_bil, hh.null_t, mul_zero]
  null_y := by rw [Coord.inv_smul, smul_bil, hh.null_y, mul_zero]
  pos := by rw [Coord.inv_smul, smul_bil]; exact mul_pos (inv_pos.mpr hr) hh.pos
  null_Y := by rw [Matrix.smul_apply, hh.null_Y, smul_zero]

lemma dn_good {g : Lor (flat 4)} {U : Set (V 4)} (ho : IsOpen U)
    (hc : ∀ x : V 4, g.cone x = cone (g.mat x) x)
    (hd : ∀ x ∈ U, DN (g.mat x) x)
    (ht : ∀ x ∈ U, ContinuousAt (g.mat : V 4 → Mat 4 4) x) :
    g.GoodOn U := by
  refine Lor.goodOn_flat.mpr ⟨fun x hx => ?_, ?_⟩
  · rw [hc]
    exact (hd x hx).good
  · rw [funext hc]
    intro x hx
    have d := hd x hx
    refine ContinuousAt.continuousWithinAt ?_
    exact (ht x hx).tendsto.cone_ofTemporal
      (((contDiffAt_dt (k := 0) d.sp_ne).sub (contDiffAt_dy d.sp_ne)).continuousAt)
      d.toLorentz d.neg
      ((ho.eventually_mem hx).mono fun _ hz => (hd _ hz).isSymm)

namespace WorldReady

variable [FrameAPI]

private lemma open_buffer (w : WorldReady k h G T) :
    ∃ U, IsOpen U ∧ core G T ⊆ U ∧
    (∀ x ∈ U, DN (hExt h x) x) ∧
    (∀ x ∈ U, 0 < x 0 → ContDiffAt ℝ k (phys h) x ∧ Coord.ricci (phys h) x = 0) ∧
    ∃ T' C, SkyEst 3 h G T' C ∧ ∀ x ∈ U, 0 < x 0 ∨ x ∈ through G T' := by
  obtain ⟨T', hT, C, e⟩ := w.estimates
  let V : Set (V 4) := {x | 0 < x 0 →
    DN (h x) x ∧ ContDiffAt ℝ k (phys h) x ∧ Coord.ricci (phys h) x = 0}
  have hU : IsOpen (interior V ∩ ({x | 0 < x 0} ∪ through G T')) :=
    isOpen_interior.inter
      ((isOpen_lt continuous_const (continuous_apply _)).union (isOpen_through ..))
  refine ⟨_, hU, ?_, ?_, fun _ hx hp => (interior_subset hx.1 hp).2,
    T', C, e, fun _ hx => hx.2⟩
  · intro x hx
    refine ⟨mem_interior_iff_mem_nhds.mpr (w.vacuum _ hx), ?_⟩
    rcases hx.2.1.1.lt_or_eq with hp | hp
    · exact Or.inl hp
    exact Or.inr ⟨hx.1, hp.symm.trans_lt e.G_pos, hx.2.2.trans_lt hT⟩
  · intro x hx
    rcases hx.2 with hp | hp
    · rw [hExt_pos hp]
      exact (interior_subset hx.1 hp).1
    exact e.dn_ext x hp

lemma dn (w : WorldReady k h G T) (hc : 0 < c) (x) (hx : x ∈ core G T) :
    ∀ᶠ z in 𝓝 x, DN ((tab h G c).h.mat z) z := by
  obtain ⟨_, ho, hu, hd, -⟩ := w.open_buffer
  exact (ho.eventually_mem (hu hx)).mono fun z hz =>
    dn_smul (hd z hz) (sq_pos_of_pos (div_pos hc (denominator_pos w.G_pos hc z)))

lemma margin [Lor.PushAPI] (w : WorldReady k h G T) (hc : 0 < c) :
    (tab h G c).Margin 0 k (core G T) := by
  obtain ⟨U, ho, hu, hd, hv, T', C, e, hthrough⟩ := w.open_buffer
  have hG := w.G_pos
  let X := tab h G c
  have dnH (x) (hx : x ∈ U) : DN (X.h.mat x) x :=
    dn_smul (hd x hx) (sq_pos_of_pos (div_pos hc (denominator_pos hG hc x)))
  have dnG (x) (hx : x ∈ U) : DN (X.g.mat x) x := by
    refine dn_smul (dnH x hx) ?_
    split_ifs with hp
    · exact inv_pos.mpr (sq_pos_of_pos hp)
    · exact one_pos
  have hΩ (x) (hx : x ∈ U) : CdAt (flat 4) line 2 X.Ω x :=
    (tab_cd hG hc (hd x hx).sp_ne).of_le (by decide)
  let U' : Set (V 4) := X.Region U
  have hoV : IsOpen U' := isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (ho.mem_nhds hx.1)
    ((hΩ x hx.1).continuousAt (lt_mem_nhds hx.2))
  have pos {x} (hx : x ∈ U') : 0 < x 0 := (tab_Ω_pos hG hc).mp hx.2
  have eq (x) (hx : x ∈ U') :
      X.g.mat =ᶠ[𝓝 x] c^2 • phys h :=
    (hoV.eventually_mem hx).mono fun _ hz => tab_g_mat hG hc (pos hz)
  have cdG (x) (hx : x ∈ U') : ContDiffAt ℝ k (fun z : V 4 => X.g.mat z) x :=
    (contDiffAt_const.smul (hv x hx.1 (pos hx)).1).congr_of_eventuallyEq (eq x hx)
  have reg : X.g.Regular k U' :=
    Lor.regular_flat.mpr ⟨dn_good hoV tab_g_cone
      (fun _ hx => dnG _ hx.1) (fun _ hx => (cdG _ hx).continuousAt),
      hoV, fun _ hx => (cdG _ hx).contDiffWithinAt⟩
  have vac : X.g.RicciFlat k U' := by
    refine ⟨reg, fun x hx => ?_⟩
    change (flat 4).ricci _ _ = _
    erw [Mfd.ricci_flat, Coord.ricci_congr (eq x hx), Coord.ricci_smul (sq_pos_of_pos hc).ne']
    exact (hv x hx.1 (pos hx)).2
  have split (x) (hx : x ∈ U) : x ∈ U' ∨ x ∈ through G T' :=
    (hthrough x hx).imp_left fun hp => ⟨hx, (tab_Ω_pos hG hc).mpr hp⟩
  have good : X.h.GoodOn U := by
    refine dn_good ho tab_cone dnH (fun x hx => ?_)
    rcases split x hx with hp | hp
    · refine (((hΩ x hx).continuousAt.pow 2).smul (cdG x hp).continuousAt).congr ?_
      exact (hoV.eventually_mem hp).mono fun _ hz => (X.conformal hz.2).symm
    · have ct : ContinuousAt (hExt h) x := ((Lor.goodOn_flat.mp e.good).2.continuousAt
        ((isOpen_through ..).mem_nhds hp)).cone_g
      exact ((continuousAt_const.div (cd_denominator hp.1).continuousAt
        (denominator_pos hG hc x).ne').pow 2).smul ct
  have push : X.h.PushOn U := by
    refine Lor.PushAPI.of_locally good fun x hx => ?_
    rcases split x hx with hp | hp
    · refine ⟨U', hoV.mem_nhds hp, ?_⟩
      rw [← X.same.pushOn]
      exact (reg.of_le (le_trans (by decide) w.min)).pushOn
    · exact ⟨_, (isOpen_through ..).mem_nhds hp, (tab_same hG hc).pushOn.symm ▸ e.push⟩
  exact Tab.Ok.margin ⟨w.min, w.max, reg_flat, ho, good, push, hΩ, Lor.einstein_zero.mpr vac⟩
    hu (isClosed_core ..)

end WorldReady

variable {Y : Tab}

/-- The far patch is in a larger tab. `P` is open physical region, `D` its
completion (relative to the chosen cutoffs), containing the face `t < T`. -/
structure Completed (k : ℕ∞ω) (h : V 4 → Mat 4 4) (G T c : ℝ) (Y : Tab)
    (j : OpenPartialHomeomorph (V 4) Y.N) (P D : Set Y.N) : Prop where
  c_pos : 0 < c
  ok : Y.Ok 0 k univ
  patch : (tab h G c).Patch Y k (core G T) j
  isOpen : IsOpen P
  nonneg : ∀ x ∈ D, 0 ≤ Y.Ω x
  region : P = Y.Region D
  face : j '' face T = D \ P
  maps : ∀ z ∈ core G T, t z < T → j z ∈ D

variable {j : OpenPartialHomeomorph (V 4) Y.N} {P D : Set Y.N}

lemma Completed.framePatch (q : Completed k h G T c Y j P D) (hG : 0 < G) :
    FramePatch h T c j Y.g Y.h Y.Ω P D := by
  have hk : 3 ≤ k + 1 := le_trans (by decide) (q.ok.min.trans le_self_add)
  have hs := (face_subset_core hG).trans q.patch.source
  refine ⟨q.c_pos, q.ok.reg.of_le hk, q.ok.good, q.region ▸ ?_, ?_,
    fun x _ => q.ok.cd x (mem_univ _), ?_, Y.same, q.face, hs, ?_⟩
  · exact fun _ hx => hx.1
  · intro x hx
    suffices hm : ∀ᶠ z in 𝓝 x, 0 ≤ Y.Ω z → z ∈ D by
      rw [q.region]
      exact hm.mono fun z hz =>
        ⟨⟨q.nonneg z, hz⟩, fun h => h.2, fun hp => ⟨hz hp.le, hp⟩⟩
    by_cases hp : x ∈ P
    · exact (q.isOpen.eventually_mem hp).mono fun _ hz _ => (q.region.subset hz).1
    obtain ⟨z, hz, rfl⟩ := q.face.symm.subset ⟨hx, hp⟩
    have hs' := hs hz
    rw [← j.map_nhds_eq hs', eventually_map]
    filter_upwards [j.open_source.eventually_mem hs',
      (isOpen_through G T).eventually_mem (face_subset_through hG hz)] with w hw hw'
    have hwΩ : Y.Ω (j w) = (tab h G c).Ω w := q.patch.omega w hw
    rw [hwΩ, tab_Ω_nonneg hG q.c_pos]
    exact fun hw0 => q.maps _ ⟨hw'.1, ⟨hw0, hw'.2.1.le⟩, hw'.2.2.le⟩ hw'.2.2
  · rw [q.region]
    exact fun x hx => Y.conformal hx.2
  · intro x hx
    filter_upwards [j.open_source.eventually_mem (hs hx),
      tab_face (h := h) hG q.c_pos hx.2.1] with z hz hm
    exact ⟨(q.patch.iso.cdAt hz).of_le hk, q.patch.iso.det z hz,
      (q.patch.iso.cone z hz).trans hm.1, (q.patch.omega z hz).trans hm.2⟩

lemma WorldReady.skyEst (w : WorldReady k h G T) :
    ∃ C, SkyEst 3 h G T C := by
  obtain ⟨_, ht, _, e⟩ := w.estimates
  exact ⟨_, e.mono le_rfl e.G_pos le_rfl ht.le le_rfl⟩

variable [FrameAPI]

lemma WorldReady.sky_ok (w : WorldReady k h G T) (q : Completed k h G T c Y j P D) :
    (sky h T c Y.Ω j).Ok Y.g Y.h P D := by
  obtain ⟨_, e⟩ := w.skyEst
  exact e.frame (q.framePatch w.G_pos)

lemma WorldReady.strong (w : WorldReady k h G T) (q : Completed k h G T c Y j P D)
    (hs : StrongEst h T) :
    Sky.Strong Y.h P D := by
  obtain ⟨_, e⟩ := w.skyEst
  exact e.strong (q.framePatch w.G_pos) hs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
