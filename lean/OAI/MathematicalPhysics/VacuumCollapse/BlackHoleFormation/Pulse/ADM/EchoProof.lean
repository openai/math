module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffConversion
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalZoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# From connection profile to metric profile

A spin partition avoiding any need for a global section: average the
metric variations from two sections using smooth angular weights. The
physical metric itself (before taking variations) is gauge invariant,
so averaging preserves the estimates.

`EchoAPI` provider.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Pulse.ADM
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr SmoothBranching.Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

open AP AP.KP.Rad
open Spatial.Seam (J Visible)

/-! ### Partition -/

structure Cover where
  a : Bool → V 4 → ℝ
  lift : Bool → V 4 → Pt
  unity {z} : z ∈ patch → a false z + a true z = 1
  section_ok (i) {z} : z ∈ patch → lift i z ∈ center ∧ event (lift i z) = z
  cd_a (i) {z} : z ∈ patch → ContDiffAt ℝ ∞ (a i) z
  cd_lift (i) {z} : z ∈ patch → ContDiffAt ℝ ∞ (lift i) z ∨ a i =ᶠ[𝓝 z] 0

lemma exists_cover : Nonempty Cover := by
  obtain ⟨a, f, h⟩ := exists_spin_partition
  have hne {z} (hz : z ∈ patch) : sp z ≠ 0 := x_lt_iff.mp (lt_two hz)
  refine ⟨fun i z => a i (sp z), fun i z => ((z 0, x z), f i (sp z)),
    fun hz => (h _ (hne hz)).1, ?_, ?_, ?_⟩
  · intro i z hz
    obtain ⟨_, _, hq, hn, _⟩ := (h _ (hne hz)).2 i
    refine ⟨⟨(patch_bounds hz).1, (patch_bounds hz).2, norm_qsq_one hq⟩, ?_⟩
    change polar (z 0) (x z) (n _) = z
    rw [hn]
    exact polar_repr z
  · intro i z hz
    exact ((h _ (hne hz)).2 i).2.1.comp z contDiff_sp.contDiffAt
  · intro i z hz
    have d : ContDiffAt ℝ ∞ sp z := contDiff_sp.contDiffAt
    rcases ((h _ (hne hz)).2 i).2.2.2.2 with hl | hr
    · exact .inl ((((contDiff_apply ℝ ℝ 0).contDiffAt).prodMk
        (contDiffAt_x (lt_two hz))).prodMk (hl.comp z d))
    · exact .inr (d.continuousAt.eventually hr)

/-! ### Local metric variations -/

def M (p : Pt × Conn) : Mat 4 4 :=
  gmat 1 (.ofConn p.2 0) p.1

def localG (E : Echo) (c : Charge) (p : Pt) : Mat 4 4 :=
  fderiv ℝ M (p, mink) (0, E.conn c p)

variable {p : Pt}

variable {E : Echo} {k : ℕ} {c : Charge} {u : Pt → State} {r : Hy ℝ}

def err (E : Echo) (c : Charge) (u : Pt → State) (r : ℝ) (p : Pt) :=
  M (p, ((u (p.zoom r)).zoom r).conn) - M (p, mink) - r⁻¹ • localG E c p

variable [PhysicalAPI]

lemma M_cd (hp : p ∈ center) : ContDiffAt ℝ ∞ M (p, mink) := by
  obtain ⟨hu, hw⟩ := center_ok hp
  have ds := State.ofConnL.contDiff.contDiffAt.comp (n := ∞) (p, mink)
    (contDiffAt_snd.prodMk (contDiffAt_const (c := 0)))
  have h := (cd_gmat 1 _ hu hw).comp (p, mink) (contDiffAt_const.prodMk (ds.prodMk contDiffAt_fst))
  exact h

lemma local_cd (E : Echo) {c : ℝ × ℝ → Charge} {w : ℝ × ℝ} (hp : p ∈ center)
    (hc : ContDiffAt ℝ ∞ (Function.uncurry (E.conn ∘ c)) (w, p)) :
    ContDiffAt ℝ ∞ (Function.uncurry (localG E ∘ c)) (w, p) := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ M) (p, mink) := (M_cd hp).fderiv_right (by simp)
  exact (h.comp (w, p) (contDiffAt_snd.prodMk contDiffAt_const)).clm_apply
    (contDiffAt_const.prodMk hc)

lemma M_eq (hp : p ∈ center) {u : Pt → State} (hu : IsEquiv u) :
    M (p, (u p).conn) = cg 1 u (event p) := by
  obtain ⟨hn, hw⟩ := center_ok hp
  rw [cg_event hn hw (fun _ _ => rfl) (hu p hn)]
  rfl

/-! Taylor: at the trial input f, compare M(f) to its first-order approximation
around the flat input g, with tangent v given by r⁻¹ times the echo. -/

lemma local_estimate (hu : E.Hears k c u) (hc : c.Smooth)
    (hr : Near atTop r) {p₀} (hp₀ : p₀ ∈ center)
    {p : Hy Pt} (hp : Near (𝓝 p₀) p) :
    J k (r ^ (-1.875 : ℝ)) (err E c u r) p := by
  let f : Hy (Pt → Pt × Conn) := fun y => (y, ((u (y.zoom r)).zoom r).conn)
  let g : Pt → Pt × Conn := fun y => (y, mink)
  let v : Hy (Pt → Pt × Conn) := fun y => r⁻¹ • (0, E.conn c y)
  have d : J k (r ^ (-1.875 : ℝ)) (fun y => f y - (g y + v y)) p := by
    simp only [f, g, v, ← sub_sub, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_self]
    exact JetAt.zero.prodMk (hu _ hr _ hp₀ _ hp)
  have jv : J k r⁻¹ v p := by
    have j := Visible.of_near (k := k)
      ((contDiffAt_const (c := (0 : Pt))).prodMk (E.cd hc hp₀)) hp
    simpa only [mul_one] using j.jet.const_smul (.refl (r⁻¹))
  have jg : Visible k g p (p₀, mink) :=
    .of_near (contDiffAt_id.prodMk contDiffAt_const) hp
  have ha := near_zero_iff.mp (hr.map tendsto_inv_atTop_zero)
  have hb := near_zero_iff.mp (hr.map (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1.875)))
  have jgv : Visible k (fun y => g y + v y) p (p₀, mink) := by
    simpa only [add_zero] using jg.add (jv.visible ha)
  have jf : Visible k f p (p₀, mink) := by
    simpa only [zero_add, sub_add_cancel] using (d.visible hb).add jgv
  have hm := M_cd hp₀
  have h₁ := jf.mapSub jgv d M hm
  have h₂ := (jg.taylor jv ha M hm).weaken (inv_mul_inv_bound hr)
  simpa only [← add_sub_assoc, sub_add_cancel, v, map_smul] using! h₁.add h₂

/-! Calibration along Schwarzschild. -/

variable [KP.ModelTheory] [Handoff.Conversion]

lemma M_sch (hp : p ∈ center) (m : ℝ) (u v : V 4) :
    bil (M (p, (KP.model m 0 p).conn)) u v =
      bil (sky (-1) (event p)) u v + 2 * m * x (event p) ^ 3 * u 0 * v 0 := by
  rw [M_eq hp (KP.ModelTheory.equiv m 0), bil_sky]
  have hz : x (event p) < 2 := by
    obtain ⟨hn, hw⟩ := center_ok hp
    rwa [x_event hn hw]
  have h := Handoff.Conversion.bil_model m 0 hz u v
  simp at h
  rw [h]
  ring

lemma M_flat (hp : p ∈ center) : M (p, mink) = sky (-1) (event p) :=
  bil_ext fun u v => by simpa [model_flat] using M_sch hp 0 u v

lemma local_sch (E : Echo) (hp : p ∈ center) {c : Charge} {m : ℝ} (hc : c.Sch m)
    (u v : V 4) :
    bil (localG E c p) u v = 2 * m * x (event p) ^ 3 * u 0 * v 0 := by
  have h := ((M_cd hp).differentiableAt (by decide)).hasFDerivAt.lim_real (0, E.conn c p)
  apply tendsto_nhds_unique_of_eventuallyEq
    (h.bil tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [smul_bil, sub_bil, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    E.sch hc _ hp, model_conn, add_sub_cancel_left, ← mul_smul,
    ← model_conn, M_sch hp, M_flat hp, add_sub_cancel_left]
  rw [mul_left_comm (2 : ℝ) _, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left₀ ht.ne']

/-! ### Descending a profile -/

def combine (D : Cover) (E : Echo) : Expansion where
  g c := patch.indicator (fun z =>
    D.a false z • localG E c (D.lift false z) + D.a true z • localG E c (D.lift true z))
  ext h := by
    apply indicator_congr
    intro z hz
    simp only [localG]
    rw [E.ext h (D.section_ok false hz).1, E.ext h (D.section_ok true hz).1]
  sch hc z hz u v := by
    rw [indicator_of_mem hz, add_bil, smul_bil, smul_bil,
      local_sch E (D.section_ok false hz).1 hc, local_sch E (D.section_ok true hz).1 hc,
      (D.section_ok false hz).2, (D.section_ok true hz).2, ← add_mul, D.unity hz, one_mul]
  smooth {c} hc w z hz := by
    have t (i) : ContDiffAt ℝ ∞ (fun y => D.a i y.2 • localG E (c y.1) (D.lift i y.2)) (w, z) := by
      rcases D.cd_lift i hz with d | d
      · have hp := (D.section_ok i hz).1
        have dl := local_cd E hp (E.smooth hc w _ hp)
        exact ((D.cd_a i hz).comp (w, z) contDiffAt_snd).smul
          (dl.comp (w, z) (contDiffAt_fst.prodMk (d.comp (w, z) contDiffAt_snd)))
      · apply (contDiffAt_const (c := (0 : Mat 4 4))).congr_of_eventuallyEq
        filter_upwards [continuousAt_snd.eventually d] with y hy
        rw [hy, Pi.zero_apply, zero_smul]
    apply ((t false).add (t true)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (isOpen_patch.mem_nhds hz)] with y hy
    simp only [Function.uncurry, Function.comp_apply, indicator_of_mem (show y.2 ∈ patch from hy)]

lemma err_eq (E : Echo) (c : Charge) (D : Cover) (hu : IsEquiv u)
    (r : ℝ) (hr : 1 ≤ r) (z) (hz : z ∈ patch) :
    Coord.pullback (zoom r) (cg 1 u) z - sky (-1) z - r⁻¹ • (combine D E).g c z =
      D.a false z • err E c u r (D.lift false z) +
      D.a true z • err E c u r (D.lift true z) := by
  have hr₀ : 0 < r := one_pos.trans_le hr
  have hx : r⁻¹ * x z < 2 := by
    rw [inv_mul_lt_iff₀ hr₀]
    exact (lt_two hz).trans_le (le_mul_of_one_le_left (by norm_num) hr)
  have h (i) : err E c u r (D.lift i z) =
      Coord.pullback (zoom r) (cg 1 u) z - sky (-1) z - r⁻¹ • localG E c (D.lift i z) := by
    obtain ⟨hp, he⟩ := D.section_ok i hz
    rw [err, M_eq hp (hu.zoom r), M_flat hp, he,
      pullback_cg_zoom hr₀.ne' (lt_two hz) hx]
    rfl
  rw [h, h, smul_sub, smul_sub (D.a true z), sub_add_sub_comm, ← add_smul,
    D.unity hz, one_smul, smul_comm _ r⁻¹, smul_comm (D.a true z) r⁻¹, ← smul_add]
  simp only [combine, indicator_of_mem hz]

public theorem echoAPI : EchoAPI where
  transfer E := by
    obtain ⟨D⟩ := exists_cover
    refine ⟨combine D E, ?_⟩
    intro k c hc u hu hear r hr z₀ hz₀ z hz
    have b (i) : JetAt .base k (r ^ (-1.875 : ℝ))
        (fun y => D.a i y • err E c u r (D.lift i y)) z := by
      rcases D.cd_lift i hz₀ with d | d
      · have j := Visible.of_near (k := k) d hz
        have l := local_estimate hear hc hr (D.section_ok i hz₀).1 j.near
        have a := Visible.of_near (k := k) (D.cd_a i hz₀) hz
        have h := a.jet.smul (l.pre j.center) (.const k)
        simpa only [one_mul] using h
      · apply JetAt.zero.congr
        filter_upwards [hz.ev d.eventuallyEq_nhds] with _ hi
        filter_upwards [hi] with y hy
        rw [hy, Pi.zero_apply, zero_smul]
    apply ((b false).add (b true)).congr
    filter_upwards [hz.mem (isOpen_patch.mem_nhds hz₀), hr.ev (eventually_ge_atTop 1)]
      with _ hp h1
    filter_upwards [isOpen_patch.mem_nhds hp] with y hy
    exact err_eq E c D hu r h1 y hy

end Pulse.ADM
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.ADM.echoAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
