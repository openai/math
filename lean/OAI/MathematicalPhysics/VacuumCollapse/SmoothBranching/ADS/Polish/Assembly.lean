module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.ScopedNS

/-!
# Polishing through the corner

Proof of `Polish.API` (ADl2).

More precisely: the upper-box past sweep property, and stability for
launching H from the new fold and cutting the marked wall, after
stability of wall evolution (`Sweep.Polished`). This part doesn't
treat existence of the guide, approximation or data hypotheses in the
wall stability step, or physically gluing the new box to the core. The
guide is in single-box normal form (`Roof`). We use ultrafilter
perturbations (primed symbols; `Ev` for ultrafilter-large).

Local parameters are bundled (not assembly contracts):
* `Guide` (assumed): roof over a clean core,
* `Light` (constructed): guide optical function,
* `Mist`, `Coat` (assumed): wall and core perturbation,
* `Drift` (constructed): raw perturbed optics,
* `Cap` (constructed): perturbed optics patched to cap the box,
* `Bell` (constructed): new wall deadline.

Outline and choices:

* We derive the optical tube, not requiring one in the input. The
  guide only gives us a compact null lid (graph over a shell), so
  tweak the background metric to keep the graph null in a neighborhood,
  unchanged over the shell (`tweak_eq`). Run the Eikonal API here:
  through each edge the graph is now characteristic; transversality
  keeps backward rays on the lid until the base (`stay`). At the
  inner rim of the shell the graph starts transversely to the base by
  nullness; the fold label (`seed`) can be used as-is to initialize
  optics. At positive-time lid points the resulting optical function
  works for the actual metric relative to the tube: at these points
  we're strictly off the inner rim (`lid_barrier`). This gives the
  guide sweep property (`drained_box`).
* Moreover we lose nothing in stability: convergence centered at the
  lid to the guide metric also holds to the tweaked one, by density
  from the shell interior (`tends_tweak`). Thus Eikonal stability
  directly gives optical functions for the perturbed metrics, with
  convergence centered on the lid and exact fold label near its initial
  rim (`drift`).
* Cap at a positive infinitesimal level. We describe the new boundary
  intrinsically, not insisting on recovering the full graph format
  of `Roof`. To cut out the box, compare signs using monotonicity in
  the vertical direction, which holds with quantitative lower bound
  in small but standard neighborhoods of lid points. Anchor to the
  limit zero on the lid, or just beyond the initial rim to the fold
  label itself (see `separates`). This justifies patching to −1
  away from the lid, retaining the desired signs (`makeCap`). In
  particular while convergence needn't hold on a whole larger tube,
  the new box has standard parts in the old one. Its boundary at the
  cap has actual optical germs; so once again we have a sweep property,
  usable to lift smoothness from the feet in the past of any point
  (`drained'`, `improve`).
* On the wall compare in the vertical direction in the **marking**.
  At marks near the old strip, we have time ≥ zero iff mark ≥
  base; in the nonnegative-time case we have optical label below zero
  iff mark below new deadline, likewise for equality. See `pad_time`,
  `pad_cap`; the deadline itself is solved for by the stable inverse
  theorem (`zero_graph`, `bell`). This covers all box wall points
  and desired marks by taking standard parts; yields the exact strip
  conditions in `Build.IsUpper`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

/-!
# The null hypersurface of an upper guide

We construct an optical function near the top, with prescribed label at
the folded slice. Only jets of the solution at the top will matter under
perturbations. We may thus use for this purpose a metric tweaked to
maintain nullness on some extension of the hypersurface through its
edges. The jets are unchanged by this tweak, even at the wall.
-/

class Guide where
  j : ℕ
  high : 30 ≤ j
  order : ℕ
  high' : j ≤ order
  core : Star.Core
  clean : Star.Clean order core
  shoe : Shoe
  shValid : shoe.Valid
  roof : Roof
  data : Data
  valid : roof.Valid j shoe core.sec data

open Guide
variable [Guide]

abbrev shell := Roof.shell core.sec
abbrev box := roof.K core.sec
abbrev lid := roof.top core.sec
abbrev W := roof.W
abbrev T := roof.T
abbrev g := W.h
abbrev U := roof.U

/-- Initial optical label. -/
def seed (c : Star.Core) (z : V 3) : ℝ := c.sec z - rad z

/-- Negative of the guide label. -/
def offset (z : V 3) : ℝ := rad z - core.sec z

variable {z : V 3} {x : V 4}

/-! ## Geometry of the box -/

lemma one_le_j : (1 : ℕ∞ω) ≤ j := by
  exact_mod_cast (show 1 ≤ j from le_trans (by decide) high)

lemma j_ne : (j : ℕ∞ω) ≠ 0 :=
  (lt_of_lt_of_le (by decide) one_le_j).ne'

lemma cd_sec (h : z ≠ 0) : ContDiffAt ℝ j core.sec z :=
  (clean.sec_cd h).of_le (by exact_mod_cast high'.trans (Nat.le_succ _))

omit [Guide] in
lemma sec_lb {n : ℕ} {c : Star.Core} (hc : Star.Clean n c) (z : V 3) :
    0.08 < c.sec z :=
  (hc.section_lb z).trans (sub_lt_self _ hc.b_pos)

lemma sec_ub (z : V 3) : core.sec z < 1 :=
  (clean.sec_lt_rim z).trans (by norm_num [World.rim])

lemma ne_shell (hz : z ∈ shell) : z ≠ 0 :=
  rad_pos_iff.mp ((clean.sec_pos z).trans_le hz.2)

lemma sphere_shell (θ : sph 2) : θ.1 ∈ shell :=
  ⟨sphere_mem_disk θ, (sec_ub _).le.trans_eq (rad_eq_one.mpr θ.2).symm⟩

lemma edge_interior (he : core.sec z = rad z) : z ∈ interior disk :=
  mem_interior_disk.mpr (he ▸ sec_ub z)

lemma cd_T (hz : z ∈ shell) : ContDiffAt ℝ j T z := valid.cd _ hz

lemma T_pos_iff (hz : z ∈ shell) : 0 < T z ↔ core.sec z < rad z :=
  ⟨fun h => lt_of_le_of_ne hz.2 fun e => h.ne' (valid.edge _ hz.1 e), valid.pos _ hz.1⟩

lemma T_zero_iff (hz : z ∈ shell) : T z = 0 ↔ core.sec z = rad z := by
  rcases hz.2.eq_or_lt with h | h
  · exact iff_of_true (valid.edge _ hz.1 h) h
  · exact iff_of_false ((T_pos_iff hz).mpr h).ne' h.ne

lemma T_nonneg (hz : z ∈ shell) : 0 ≤ T z := by
  rcases hz.2.eq_or_lt with h | h
  · exact ((T_zero_iff hz).mpr h).ge
  · exact ((T_pos_iff hz).mpr h).le

lemma compact_shell : IsCompact shell := by
  refine isCompact_disk.of_isClosed_subset ?_ fun _ hz => hz.1
  let A := disk ∩ {z | 0.08 ≤ rad z}
  have he : shell = {z ∈ A | core.sec z ≤ rad z} :=
    Set.ext fun z => ⟨fun h => ⟨⟨h.1, (sec_lb clean z).le.trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  refine IsClosed.isClosed_le (isCompact_disk.isClosed.inter
    (isClosed_le continuous_const continuous_rad)) ?_ continuous_rad.continuousOn
  intro z hz
  have hn : z ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.2)
  exact (cd_sec hn).continuousAt.continuousWithinAt

lemma tx_box {t : ℝ} : tx t z ∈ box ↔ z ∈ shell ∧ t ∈ Icc 0 (T z) := by
  change (_ ∧ _) ↔ _
  rw [sp_tx, tx_zero]

lemma tx_lid {t : ℝ} : tx t z ∈ lid ↔ z ∈ shell ∧ t = T z := by
  change (_ ∧ _) ↔ _
  rw [sp_tx, tx_zero]

lemma bot_box : tx 0 z ∈ box ↔ z ∈ shell :=
  tx_box.trans ⟨And.left, fun h => ⟨h, le_rfl, T_nonneg h⟩⟩

lemma bot_lid : tx 0 z ∈ lid ↔ core.sec z = rad z := by
  rw [tx_lid]
  refine ⟨fun h => (T_zero_iff h.1).mp h.2.symm, fun h => ?_⟩
  have hd := interior_subset (edge_interior h)
  exact ⟨⟨hd, h.le⟩, (valid.edge _ hd h).symm⟩

lemma lid_box : lid ⊆ box :=
  fun _ h => ⟨h.1, (T_nonneg h.1).trans_eq h.2.symm, h.2.le⟩

lemma box_tube : box ⊆ tube := fun _ h => h.1.1

/-- Parametrization of the top. -/
def cap (z : V 3) := tx (T z) z

lemma cap_lid (hz : z ∈ shell) : cap z ∈ lid := tx_lid.mpr ⟨hz, rfl⟩

lemma cap_sp (hx : x ∈ lid) : cap (sp x) = x := by
  rw [cap, T, ← hx.2, tx_sp]

lemma cd_cap (hz : z ∈ shell) : ContDiffAt ℝ j cap z :=
  (cd_T hz).tx contDiffAt_id

lemma compact_lid : IsCompact lid := by
  have he : lid = cap '' shell := subset_antisymm (fun x h => ⟨_, h.1, cap_sp h⟩)
    (image_subset_iff.mpr fun _ => cap_lid)
  rw [he]
  exact compact_shell.image_of_continuousOn fun _ hz =>
    (cd_cap hz).continuousAt.continuousWithinAt

lemma compact_box : IsCompact box := by
  have hc : ContinuousOn T shell :=
    fun _ hz => (cd_T hz).continuousAt.continuousWithinAt
  obtain ⟨a, ha⟩ := (compact_shell.image_of_continuousOn hc).bddAbove
  let F (p : ℝ × V 3) := tx (min p.1 (T p.2)) p.2
  have he : box = F '' (Icc 0 a ×ˢ shell) := by
    apply subset_antisymm
    · intro x hx
      have hxa : x 0 ≤ a := hx.2.2.trans (ha (mem_image_of_mem _ hx.1))
      refine ⟨(x 0, sp x), ⟨⟨hx.2.1, hxa⟩, hx.1⟩, ?_⟩
      change tx (min _ (roof.T _)) _ = x
      rw [min_eq_left hx.2.2, tx_sp]
    · rintro _ ⟨p, hp, rfl⟩
      exact tx_box.mpr ⟨hp.2, le_min hp.1.1 (T_nonneg hp.2), min_le_right ..⟩
  rw [he]
  exact (isCompact_Icc.prod compact_shell).image_of_continuousOn
    ((continuousOn_fst.inf (hc.comp continuousOn_snd fun _ => And.right)).tx continuousOn_snd)

/-- Near a point of the box strictly off the top, there is no spatial inner edge. -/
lemma below (hx : x ∈ box) (hn : x ∉ lid) : x 0 < T (sp x) :=
  lt_of_le_of_ne hx.2.2 fun e => hn ⟨hx.1, e⟩

lemma below_offset (hx : x ∈ box) (hn : x ∉ lid) : core.sec (sp x) < rad (sp x) :=
  (T_pos_iff hx.1).mp (hx.2.1.trans_lt (below hx hn))

lemma ev_sec (h : core.sec z < rad z) : ∀ᶠ w in 𝓝 z, core.sec w < rad w :=
  (cd_sec (rad_pos_iff.mp ((clean.sec_pos z).trans h))).continuousAt.eventually_lt
    continuous_rad.continuousAt h

lemma ev_shell (h : core.sec (sp x) < rad (sp x)) :
    ∀ᶠ y in 𝓝 x, y ∈ tube → sp y ∈ shell :=
  ((continuous_sp.tendsto x).eventually (ev_sec h)).mono fun _ hs ht => ⟨ht, hs.le⟩

def slab : Set (V 4) := {x ∈ tube | 0 ≤ x 0}

omit [Guide] in
lemma closed_slab : IsClosed slab :=
  isClosed_tube.inter (isClosed_le continuous_const (continuous_apply 0))

lemma box_slab : box ⊆ slab := fun _ hx => ⟨box_tube hx, hx.2.1⟩

lemma ev_box (hx : x ∈ box) (hn : x ∉ lid) :
    ∀ᶠ y in 𝓝 x, y ∈ slab → y ∈ box := by
  have hc : ContinuousAt (fun y => T (sp y)) x :=
    (cd_T hx.1).continuousAt.comp continuous_sp.continuousAt
  filter_upwards [ev_shell (below_offset hx hn),
    (continuous_apply 0).continuousAt.eventually_lt hc (below hx hn)] with y hs ht hy
  exact ⟨hs hy.1, hy.2, ht.le⟩

/-! ## Scalar calculus conventions -/

omit [Guide] in section

variable {n : ℕ} {f : V n → ℝ} {p : V n}

lemma scalar_cd {k : ℕ∞ω} :
    CdAt (flat n) line k f p ↔ ContDiffAt ℝ k f p :=
  cdAt_iff_contDiffAt (flat n) line

lemma scalar_jac (v : V n) :
    (jac (flat n) line f p *ᵥ v) 0 = fderiv ℝ f p v := by
  rw [jac_mulVec, linChart_line, linChart_symm_flat]

lemma scalar_grad : jac (flat n) line f p 0 = grad f p := by
  funext i
  change _ = fderiv ℝ f p (Pi.single i 1)
  rw [← scalar_jac, Matrix.mulVec_single_one]
  rfl

lemma scalar_jac_ne (h : grad f p ≠ 0) :
    jac (flat n) line f p ≠ 0 := by
  intro e
  apply h
  rw [← scalar_grad, e]
  rfl

end

/-! ## Seed and density to the edges -/

lemma seed_eq : seed core = -offset :=
  funext fun _ => (neg_sub ..).symm

lemma cd_offset (hn : z ≠ 0) : ContDiffAt ℝ j offset z :=
  (contDiffAt_rad hn).sub (cd_sec hn)

lemma radial_offset (hn : z ≠ 0) : fderiv ℝ offset z z = rad z := by
  have hc : HasDerivAt (fun r : ℝ => r • z) z 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const z
  have hd := ((cd_offset hn).differentiableAt j_ne).hasFDerivAt.comp_hasDerivAt_of_eq _
    hc (one_smul ℝ z).symm
  apply hd.unique
  have hd' := ((hasDerivAt_id' (1:ℝ)).mul_const (rad z)).sub_const (core.sec z)
  rw [one_mul] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0:ℝ) < 1 from zero_lt_one)] with r hr
  rw [Function.comp_apply, offset, rad_smul, core.sec_smul hr, abs_of_pos hr]

lemma grad_offset (hn : z ≠ 0) : grad offset z ≠ 0 := by
  intro e
  have h := radial_offset hn
  rw [← grad_dot, e, zero_dotProduct] at h
  exact (rad_pos_iff.mpr hn).ne h

lemma grad_seed (hn : z ≠ 0) : grad (seed core) z ≠ 0 := by
  rw [seed_eq, show grad (-offset) z = -grad offset z from funext fun _ => pd_neg]
  exact neg_ne_zero.mpr (grad_offset hn)

lemma freq_strict (hz : z ∈ shell) :
    ∃ᶠ w in 𝓝 z, w ∈ interior disk ∧ core.sec w < rad w := by
  rcases hz.2.lt_or_eq with hs | he
  · have hd : z ∈ closure (interior disk) := closure_interior_disk.symm ▸ hz.1
    exact (mem_closure_iff_frequently.mp hd).and_eventually (ev_sec hs)
  · have hn := ne_shell hz
    have hm : map offset (𝓝 z) = 𝓝 (offset z) :=
      map_nhds_of_jac_ne_zero (scalar_cd.mpr ((cd_offset hn).of_le one_le_j))
        (scalar_jac_ne (grad_offset hn))
    rw [show offset z = 0 from sub_eq_zero.mpr he.symm] at hm
    have hf : ∃ᶠ t in map offset (𝓝 z), 0 < t := hm.symm ▸ frequently_gt_nhds 0
    have hd : ∀ᶠ w in 𝓝 z, w ∈ interior disk := isOpen_interior.mem_nhds (edge_interior he)
    exact ((frequently_map.mp hf).and_eventually hd).mono fun _ h => ⟨h.2, sub_pos.mp h.1⟩

/-- Density up to both edges (for preserving jets). -/
lemma freq_interior (hz : z ∈ shell) : ∃ᶠ w in 𝓝 z, shell ∈ 𝓝 w :=
  (freq_strict hz).mono fun _ h =>
    inter_mem (mem_interior_iff_mem_nhds.mp h.1) ((ev_sec h.2).mono fun _ => le_of_lt)

/-! ## Adapted coordinates and opticality -/

omit [Guide] in section
open Cone.Extensions

/-- Slicing, threading, orientation. -/
structure Frame (h : Lor (flat 4)) (x : V 4) : Prop where
  good : (h.cone x).Good
  temporal : h.TemporalAt (fun y : V 4 => y 0) x
  time : h.time x (tx 1 0)

variable {h : Lor (flat 4)}

lemma cd_time {k : ℕ∞ω} : ContDiff ℝ k (fun y : V 4 => y 0) :=
  contDiff_apply ℝ ℝ _

lemma fd_time (x v : V 4) : fderiv ℝ (fun y : V 4 => y 0) x v = v 0 := by
  rw [(hasFDerivAt_apply ..).fderiv]
  rfl

lemma temporal_iff : h.TemporalAt (fun y : V 4 => y 0) x ↔
    (h.cone x).temporal (Pi.single 0 1) := by
  constructor
  · intro ht v hv hv0
    have hp := ht.pos v hv hv0
    rw [scalar_jac, fd_time] at hp
    rw [single_dotProduct, one_mul]
    exact hp
  · refine fun ht => ⟨scalar_cd.mpr cd_time.contDiffAt, ?_⟩
    intro v hv hv0
    have hp := ht v hv hv0
    rw [single_dotProduct, one_mul] at hp
    rw [scalar_jac, fd_time]
    exact hp

lemma Frame.sliced (hf : Frame h x) : Sliced (h.mat x) :=
  hf.good.sliced (temporal_iff.mp hf.temporal)

lemma Frame.cone_eq (hf : Frame h x) : h.cone x = Cone.ofSlice (h.mat x) :=
  (hf.good.slice_eq (temporal_iff.mp hf.temporal)).symm

lemma Frame.eventually (hf : Frame h x) (hc : ContinuousAt h.cone x) :
    ∀ᶠ y in 𝓝 x, Frame h y := by
  filter_upwards [hc.tendsto.eventually_good hf.good, hc.tendsto.eventually_time_const hf.time,
    hc.tendsto.eventually_temporal tendsto_const_nhds (temporal_iff.mp hf.temporal)]
    with y hg ht hp
  exact ⟨hg, temporal_iff.mpr hp, ht⟩

lemma cont_cone {k : ℕ∞ω} {V : Set (SmoothBranching.V 4)} (hreg : h.Regular k V) (hx : x ∈ V) :
    ContinuousAt h.cone x :=
  (Lor.goodOn_flat.mp hreg.toGoodOn).2.continuousAt (hreg.isOpen.mem_nhds hx)

/-- Optical vector. -/
def ray (m : V 4 → Mat 4 4) (u : V 4 → ℝ) (x : V 4) : V 4 :=
  -((m x)⁻¹ *ᵥ grad u x)

variable {m : V 4 → Mat 4 4} {u : V 4 → ℝ}

lemma bil_ray (hl : Lorentz (m x)) :
    bil (m x) (ray m u x) (ray m u x) = bil (m x)⁻¹ (grad u x) (grad u x) := by
  rw [ray, bil_neg_left, bil_neg_right, neg_neg, hl.bil_raise]

lemma ray_pos (ho : Bichar.Optical m u x) : 0 < ray m u x 0 := neg_pos.mpr ho.2

lemma ray_ne (ho : Bichar.Optical m u x) : ray m u x ≠ 0 :=
  fun h => (ray_pos ho).ne' (congrFun h 0)

namespace Frame

lemma ray_null (hf : Frame h x) (ho : Bichar.Optical h.mat u x) :
    bil (h.mat x) (ray h.mat u x) (ray h.mat u x) = 0 :=
  (bil_ray hf.good.toLorentz).trans ho.1

lemma ray_causal (hf : Frame h x) (ho : Bichar.Optical h.mat u x) :
    h.causal x (ray h.mat u x) := by
  rw [Lor.causal, hf.cone_eq, hf.sliced.causal_iff]
  exact ⟨(hf.ray_null ho).le, (ray_pos ho).le⟩

lemma mono (hf : Frame h x) (ho : Bichar.Optical h.mat u x) :
    (h.cone x).mono (grad u x) :=
  hf.good.mono_iff.mpr (hf.ray_causal ho)

lemma wTime (hf : Frame h x) (ho : Bichar.Optical h.mat u x)
    (hc : ContDiffAt ℝ 1 u x) : h.WTimeAt u x := by
  refine ⟨scalar_cd.mpr hc, fun v hv => ?_⟩
  rw [scalar_jac, ← grad_dot]
  exact hf.mono ho _ hv

lemma pos (hf : Frame h x) (ho : Bichar.Optical h.mat u x)
    {v : V 4} (hv : h.time x v) : 0 < fderiv ℝ u x v := by
  have hb := hf.good.bil_time_causal hv (hf.ray_causal ho) (ray_ne ho)
  change bil (h.mat x) _ _ < _ at hb
  rw [ray, bil_neg_right, hf.sliced.bil_raise_right, grad_dot] at hb
  exact neg_neg_iff_pos.mp hb
end Frame

lemma Frame.optical (hf : Frame h x)
    (hn : bil (h.mat x) (ray h.mat u x) (ray h.mat u x) = 0)
    (hp : 0 < fderiv ℝ u x (tx 1 0)) : Bichar.Optical h.mat u x := by
  have hb : bil (h.mat x) (tx 1 0) (ray h.mat u x) < 0 := by
    rw [ray, bil_neg_right, hf.sliced.bil_raise_right, grad_dot]
    exact neg_neg_of_pos hp
  have hc := (hf.good.causal_iff hf.time).mpr ⟨hn.le, hb.le⟩
  have he : ray h.mat u x ≠ 0 := by
    intro e
    rw [e, bil_zero_right] at hb
    exact lt_irrefl _ hb
  have ht := hf.temporal.pos _ hc he
  rw [scalar_jac, fd_time] at ht
  rw [bil_ray hf.sliced.toLorentz] at hn
  exact ⟨hn, neg_pos.mp ht⟩

lemma optical_congr {m' : V 4 → Mat 4 4} (he : m x = m' x) :
    Bichar.Optical m u x ↔ Bichar.Optical m' u x := by
  rw [Bichar.Optical, he]; rfl

end

lemma frame_box (hx : x ∈ box) : Frame g x :=
  ⟨valid.good.good (valid.sub hx), valid.temporal _ hx, valid.time _ hx⟩

lemma ev_frame (hx : x ∈ box) : ∀ᶠ y in 𝓝 x, Frame g y := by
  obtain ⟨_, hs, hr⟩ := valid.good.regularNear
  exact (frame_box hx).eventually (cont_cone hr (hs (valid.sub hx)))

lemma cd_g (hx : x ∈ box) : ContDiffAt ℝ j g.mat x := by
  obtain ⟨_, hs, hr⟩ := valid.good.regularNear
  exact hr.contDiffAt (hs (valid.sub hx))

/-! ## The null graph -/

/-- Defining function for the hypersurface. -/
def F (x : V 4) := x 0 - T (sp x)

lemma F_zero (hx : x ∈ lid) : F x = 0 := sub_eq_zero.mpr hx.2

lemma cd_F (hx : x ∈ lid) : ContDiffAt ℝ j F x :=
  cd_time.contDiffAt.sub ((cd_T hx.1).comp x contDiff_sp.contDiffAt)

lemma diff_T (hz : z ∈ shell) : DifferentiableAt ℝ T z :=
  (cd_T hz).differentiableAt j_ne

lemma fd_F (hd : DifferentiableAt ℝ T (sp x)) (v : V 4) :
    fderiv ℝ F x v = v 0 - fderiv ℝ T (sp x) (sp v) := by
  have hsp : HasFDerivAt sp (spCLM 3) x := (spCLM 3).hasFDerivAt
  have he := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).sub (hd.hasFDerivAt.comp x hsp)
  exact congrArg (fun L : V 4 →L[ℝ] ℝ => L v) he.fderiv

lemma vert_F (hd : DifferentiableAt ℝ T (sp x)) : fderiv ℝ F x (tx 1 0) = 1 := by
  rw [fd_F hd, tx_zero, sp_tx, map_zero, sub_zero]

lemma roof_ray (x : V 4) : roof.ray x = ray g.mat F x := by
  rw [Roof.ray, scalar_grad]
  rfl

lemma optical_F (hx : x ∈ lid) : Bichar.Optical g.mat F x := by
  apply (frame_box (lid_box hx)).optical
  · rw [← roof_ray]
    exact valid.null _ hx
  · rw [vert_F (diff_T hx.1)]
    exact zero_lt_one

lemma grad_T_ne (hx : x ∈ lid) : grad T (sp x) ≠ 0 := by
  intro h
  have e : grad F x = Pi.single 0 1 := by
    suffices ∀ v, grad F x ⬝ᵥ v = (Pi.single 0 1 : V 4) ⬝ᵥ v by
      funext i
      simpa only [dotProduct_single, mul_one] using this (Pi.single i 1)
    intro v
    rw [single_dotProduct, one_mul, grad_dot, fd_F (diff_T hx.1), ← grad_dot, h,
      zero_dotProduct, sub_zero]
  have hn := (optical_F hx).1
  rw [e] at hn
  exact (frame_box (lid_box hx)).sliced.bil_neg_single.ne hn

lemma two_le_j : (1 : ℕ∞ω) + 1 ≤ j := by
  exact_mod_cast (show 1 + 1 ≤ j from le_trans (by decide) high)

/-- At the edge, `offset` and `T` are defining functions of the same
hypersurface, positive on its outer side. Thus the required seed has the
correct sign even through the edge. -/
lemma seed_sign (hz : tx 0 z ∈ lid) :
    ∀ᶠ w in 𝓝 z, ∃ a : ℝ, 0 < a ∧ seed core w = a * F (tx 0 w) := by
  have hs := (tx_lid.mp hz).1
  have hn := ne_shell hs
  have ht := grad_T_ne hz
  rw [sp_tx] at ht
  have hc {f : V 3 → ℝ} (h : ContDiffAt ℝ j f z) :
      ∀ᶠ w in 𝓝 z, CdAt (flat 3) line (1+1) f w :=
    ((h.of_le two_le_j).eventually (by decide)).mono fun _ => scalar_cd.mpr
  have h0 (w) (hw : offset w = 0) : T w = 0 :=
    ((tx_lid.mp (bot_lid.mpr (sub_eq_zero.mp hw).symm)).2).symm
  have hp : ∃ᶠ w in 𝓝 z, 0 < offset w ∧ 0 ≤ T w :=
    (freq_strict hs).mono fun _ h => ⟨sub_pos.mpr h.2, T_nonneg ⟨interior_subset h.1, h.2.le⟩⟩
  obtain ⟨q, -, hq⟩ := exists_pos_div le_rfl (by decide) (Eventually.of_forall reg_flat)
    (hc (cd_offset hn)) (hc (cd_T hs))
    (scalar_jac_ne (grad_offset hn)) (scalar_jac_ne ht)
    (sub_eq_zero.mpr (bot_lid.mp hz).symm) (Eventually.of_forall h0) hp
  exact hq.mono fun w h => ⟨_, inv_pos.mpr h.1, by
    rw [F, tx_zero, sp_tx, h.2, zero_sub, mul_neg, inv_mul_cancel_left₀ h.1.ne', seed_eq]
    rfl⟩

/-! ## Tweaking the metric -/

def residual (x : V 4) : ℝ :=
  bil (g.mat x)⁻¹ (grad F x) (grad F x)

def vertSq : Mat 4 4 :=
  Matrix.vecMulVec (tx 1 0) (tx 1 0)

/-- Cancel the null residual on the graph by changing just the
vertical-vertical component of the inverse metric. -/
def inverse (x : V 4) : Mat 4 4 :=
  (g.mat x)⁻¹ - residual (cap (sp x)) • vertSq

def tweak (x : V 4) : Mat 4 4 := (inverse x)⁻¹

lemma inverse_eq (hz : sp x ∈ shell) : inverse x = (g.mat x)⁻¹ := by
  have h : residual (cap (sp x)) = 0 := (optical_F (cap_lid hz)).1
  rw [inverse, h, zero_smul, sub_zero]

lemma det_g (hx : x ∈ lid) : (g.mat x).det ≠ 0 :=
  (frame_box (lid_box hx)).good.det_ne

lemma det_inverse (hx : x ∈ lid) : (inverse x).det ≠ 0 := by
  rw [inverse_eq hx.1]
  exact mat_inv_det_ne (det_g hx)

lemma tweak_eq (hf : Frame g x) (hz : sp x ∈ shell) : tweak x = g.mat x := by
  rw [tweak, inverse_eq hz]
  exact mat_inv_inv hf.good.det_ne

lemma tweak_lid (hx : x ∈ lid) : tweak x = g.mat x :=
  tweak_eq (frame_box (lid_box hx)) hx.1

variable {k : ℕ∞ω}

lemma cd_residual (hx : x ∈ lid) (hk : k + 1 ≤ j) : ContDiffAt ℝ k residual x := by
  have hk' : k ≤ j := le_trans le_self_add hk
  have hg := (cd_g (lid_box hx)).matrix_inv (det_g hx)
  have hF := (cd_F hx).grad hk
  exact (hg.of_le hk').bil hF hF

lemma cd_inverse (hx : x ∈ lid) (hk : k + 1 ≤ j) : ContDiffAt ℝ k inverse x := by
  have hk' : k ≤ j := le_trans le_self_add hk
  have hg := (cd_g (lid_box hx)).matrix_inv (det_g hx)
  have hcap := ((cd_cap hx.1).of_le hk').comp x contDiff_sp.contDiffAt
  have hr := (cd_residual (cap_lid hx.1) hk).comp x hcap
  exact (hg.of_le hk').sub (hr.smul contDiffAt_const)

lemma cd_tweak (hx : x ∈ lid) (hk : k + 1 ≤ j) : ContDiffAt ℝ k tweak x :=
  (cd_inverse hx hk).matrix_inv (det_inverse hx)

lemma symm_tweak (hf : Frame g x) : (tweak x).IsSymm := by
  have hv : vertSq.IsSymm := Matrix.transpose_vecMulVec _ _
  exact (hf.good.isSymm.inv.sub (hv.smul _)).inv

lemma ev_sliced (hx : x ∈ lid) : ∀ᶠ y in 𝓝 x, Sliced (tweak y) := by
  apply (cd_tweak hx two_le_j).continuousAt.tendsto.eventually_sliced
  · rw [tweak_lid hx]
    exact (frame_box (lid_box hx)).sliced
  · exact (ev_frame (lid_box hx)).mono fun _ => symm_tweak

lemma null_inverse (hd : DifferentiableAt ℝ T (sp x)) (hx : F x = 0) :
    bil (inverse x) (grad F x) (grad F x) = 0 := by
  have he : cap (sp x) = x := by rw [cap, ← sub_eq_zero.mp hx, tx_sp]
  rw [inverse, sub_bil, smul_bil, vertSq, bil_vecMulVec, dotProduct_comm, grad_dot,
    vert_F hd, mul_one, mul_one, he, residual, sub_self]

/-- Null equation across both edges, for the tweaked metric. -/
lemma ev_optical (hx : x ∈ lid) :
    ∀ᶠ y in 𝓝 x, F y = 0 → Bichar.Optical tweak F y := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T (sp y) :=
    (continuous_sp.tendsto x).eventually
      ((((cd_T hx.1).of_le one_le_j).eventually (by decide)).mono
        fun _ h => h.differentiableAt (by decide))
  have hc := (cd_inverse hx two_le_j).continuousAt
  have ho : ∀ᶠ y in 𝓝 x, (inverse y *ᵥ grad F y) 0 < 0 := by
    have hv := hc.matrix_mulVec ((cd_F hx).grad two_le_j).continuousAt
    have hc' : ContinuousAt (fun y => (inverse y *ᵥ grad F y) 0) x :=
      (continuous_apply 0).continuousAt.comp hv
    exact hc'.eventually (gt_mem_nhds (by
      beta_reduce
      rw [inverse_eq hx.1]
      exact (optical_F hx).2))
  filter_upwards [hc.matrix_det.eventually_ne (det_inverse hx), hd, ho] with y hn ht hor he
  rw [Bichar.Optical, tweak, mat_inv_inv hn]
  exact ⟨null_inverse ht he, hor⟩

lemma freq_tweak (hx : x ∈ lid) : ∃ᶠ y in 𝓝 x, tweak =ᶠ[𝓝 y] g.mat := by
  have hc := (cd_cap hx.1).continuousAt.tendsto
  rw [cap_sp hx] at hc
  apply hc.frequently
  refine (freq_interior hx.1).mono fun z hz => ?_
  have hs := continuous_sp.tendsto (cap z)
  rw [cap, sp_tx] at hs
  exact ((ev_frame (lid_box (cap_lid (mem_of_mem_nhds hz)))).and (hs.eventually hz)).mono
    fun _ h => tweak_eq h.1 h.2

lemma tends_tweak {ι : Type} {l : Filter ι} {m : ι → V 4 → Mat 4 4}
    (hx : x ∈ lid) (hk : k + 1 ≤ j) (h : TendsCAt k l m g.mat x) :
    TendsCAt k l m tweak x := by
  refine ⟨cd_tweak hx hk, h.eventually_contDiffAt, fun n hn => ?_⟩
  have he := tendsto_nhds_unique_of_frequently_eq
    ((cd_tweak hx hk).continuousAt_iteratedFDeriv hn)
    (h.contDiffAt.continuousAt_iteratedFDeriv hn)
    ((freq_tweak hx).mono fun _ hy => (hy.iteratedFDeriv ℝ n).eq_of_nhds)
  rw [he]
  exact h.tendsto_jet _ hn

/-! ## Transversality and the backward stay condition -/

omit [Guide] in
lemma left_of_neg {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hn : d < 0) :
    ∀ᶠ y in 𝓝 x, y ≤ x → f x ≤ f y := by
  have he : ∀ᶠ y in 𝓝[≠] x, slope f x y < 0 := h.tendsto_slope.eventually (gt_mem_nhds hn)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with y hy hyx
  rcases hyx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs := hy hlt.ne
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hlt), zero_mul] at hs
    exact (sub_pos.mp hs).le

lemma transverse_F {x : V 4} (hx : x ∈ W.face lid) :
    fderiv ℝ W.Ω x (ray g.mat F x) < 0 := by
  rw [← scalar_jac, ← roof_ray]
  exact valid.transverse x hx

lemma stay (hx : x ∈ lid) (hn : x 0 ≠ 0) {v : V 4} {c : ℝ → V 4}
    (he : c (x 0) = x) (hd : HasDerivAt c v (x 0))
    (ht : x ∈ W.face lid → fderiv ℝ W.Ω x v < 0) :
    ∀ᶠ t in 𝓝 (x 0), t ∈ uIcc 0 (x 0) → F (c t) = 0 → c t ∈ lid := by
  have hu := valid.sub (lid_box hx)
  have hp : 0 < x 0 := lt_of_le_of_ne (lid_box hx).2.1 (Ne.symm hn)
  have hc := hd.continuousAt.tendsto
  rw [he] at hc
  have hstay : ∀ᶠ t in 𝓝 (x 0), t ≤ x 0 → c t ∈ U := by
    rcases valid.good.dichotomy hu with hi | hf
    · exact (hc.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ h _ => h
    have hΩ : DifferentiableAt ℝ W.Ω x :=
      (scalar_cd.mp (valid.good.cdNear.cdAt hu)).differentiableAt j_ne
    have hdΩ := hΩ.hasFDerivAt.comp_hasDerivAt_of_eq _ hd he.symm
    have he0 : (W.Ω ∘ c) (x 0) = 0 := by rw [Function.comp_apply, he]; exact hf.2
    filter_upwards [hc.eventually (valid.good.eventually hu),
      left_of_neg hdΩ (ht ⟨hx, hf.2⟩)] with t hm hl hle
    exact hm.mpr (he0.ge.trans (hl hle))
  have hs := (T_pos_iff hx.1).mp (hp.trans_eq hx.2)
  rw [uIcc_of_le hp.le]
  filter_upwards [hstay, hc.eventually (ev_shell hs)] with t hm hsh ht he
  exact ⟨hsh (valid.relOpen.subset (hm ht.2)), sub_eq_zero.mp he⟩

lemma transverse_direction (hx : x ∈ lid) {u : V 4 → ℝ} (ho : Bichar.Optical g.mat u x)
    (ht : fderiv ℝ W.Ω x (ray g.mat u x) < 0) :
    fderiv ℝ W.Ω x (Eikonal.direction tweak u x) < 0 := by
  have he : Eikonal.direction tweak u x = (ray g.mat u x 0)⁻¹ • ray g.mat u x := by
    rw [ray, Pi.neg_apply, inv_neg, neg_smul, smul_neg, neg_neg,
      Eikonal.direction, tweak_lid hx]
  rw [he, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (ray_pos ho)) ht

/-! ## Continuing to optical levels -/

/-- Guide optical function and positive multiplier near the lid. -/
class Light where
  beam : V 4 → ℝ
  weight : V 4 → ℝ
  solves {x : V 4} : x ∈ lid → Eikonal.Solution tweak beam x
  trace {z : V 3} : tx 0 z ∈ lid → beam ∘ tx 0 =ᶠ[𝓝 z] seed core
  scale {x : V 4} : x ∈ lid → ContDiffAt ℝ 1 weight x ∧ 0 < weight x ∧
    beam =ᶠ[𝓝 x] weight * F

lemma light [Eikonal.API] : Nonempty Light := by
  have h4 : (1 : ℕ∞ω) + 2 + 1 ≤ j := by
    exact_mod_cast (show 1 + 2 + 1 ≤ j from le_trans (by decide) high)
  have h3 := le_trans le_self_add h4
  obtain ⟨u, μ, h, htr⟩ := Eikonal.API.surface le_rfl (by decide)
    (a := 0) (A := seed core) compact_lid (fun _ => F_zero)
    (fun _ hx => cd_tweak hx h4) (fun _ => ev_sliced)
    (fun _ hx => (cd_F hx).of_le h3) (fun _ => ev_optical)
    (fun x hx hn c he hd =>
      (stay hx hn he hd (fun hf =>
        transverse_direction hx (optical_F hx) (transverse_F hf))).mono
          fun _ hm ht _ => hm ht)
    (by
      intro z hz
      have hn := ne_shell (tx_lid.mp hz).1
      refine ⟨?_, grad_seed hn, seed_sign hz⟩
      rw [seed_eq]
      exact ((cd_offset hn).of_le h3).neg)
  exact ⟨u, μ, fun hx => (h _ hx).1, fun hz => htr _ hz, fun hx => (h _ hx).2.2⟩

open Light
variable [Light]

lemma beam_zero (hx : x ∈ lid) : beam x = 0 := by
  rw [(scale hx).2.2.eq_of_nhds, Pi.mul_apply, F_zero hx, mul_zero]

lemma optical_beam (hx : x ∈ lid) : Bichar.Optical g.mat beam x :=
  (optical_congr (tweak_lid hx)).mp (solves hx).optical_near.self_of_nhds

lemma ev_sign (hx : x ∈ lid) : ∀ᶠ y in 𝓝 x,
    (beam y = 0 → F y = 0) ∧ (beam y ≤ 0 → F y ≤ 0) := by
  obtain ⟨hc, hp, he⟩ := scale hx
  filter_upwards [he, hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy hp
  rw [hy, Pi.mul_apply]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hp.ne',
    fun h => le_of_not_gt fun h' => (mul_pos hp h').not_ge h⟩

lemma grad_beam (hx : x ∈ lid) : grad beam x = weight x • grad F x := by
  obtain ⟨hc, _, he⟩ := scale hx
  have hj := jac_of_mul (scalar_cd.mpr ((cd_F hx).of_le one_le_j))
    (scalar_cd.mpr hc) (F_zero hx) he
  rw [← scalar_grad, ← scalar_grad, hj]
  rfl

lemma transverse_beam (hx : x ∈ W.face lid) :
    fderiv ℝ W.Ω x (ray g.mat beam x) < 0 := by
  rw [ray, grad_beam hx.1, Matrix.mulVec_smul, ← smul_neg, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (scale hx.1).2.1 (transverse_F hx)

lemma reach [Eikonal.API] (hx : x ∈ lid) :
    ∃ γ, Eikonal.Reach tweak beam 0 x γ ∧ ∀ t ∈ uIcc 0 (x 0), γ t ∈ lid := by
  refine Exists.imp ?_ (Eikonal.API.reach (a := 0) compact_lid hx (fun _ => solves) ?_)
  · exact fun _ h => ⟨h.1, fun _ ht => (h.2 _ ht).1⟩
  · intro y hy _ hn _ c he hd
    have hs := stay hy hn he hd
      (fun hf => transverse_direction hy (optical_beam hy) (transverse_beam hf))
    have hc := hd.continuousAt.tendsto
    rw [he] at hc
    filter_upwards [hs, hc.eventually (ev_sign hy)] with t hs hz ht _ he
    exact hs ht (hz.1 (he.trans (beam_zero hy)))

/-- Positive-time lid has optical germ (through the wall, tested relative
to the tube) for the actual guide. In particular useful before obtaining
the perturbed metrics: `beam` is a local past barrier. -/
lemma lid_barrier (hx : x ∈ lid) (hp : 0 < x 0) :
    ∀ᶠ y in 𝓝 x, y ∈ tube →
      g.WTimeAt beam y ∧ (beam y ≤ 0 → y ∈ box) := by
  have hs := (T_pos_iff hx.1).mp (hp.trans_eq hx.2)
  have hc := ((solves hx).cd.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).eventually (by decide)
  have ht : ∀ᶠ y in 𝓝 x, 0 < y 0 := ((continuous_apply 0).tendsto x) (lt_mem_nhds hp)
  filter_upwards [ev_frame (lid_box hx), ev_shell hs, hc, ht,
    (solves hx).optical_near, ev_sign hx] with y hf hs hc ht ho hz hy
  exact ⟨hf.wTime ((optical_congr (tweak_eq hf (hs hy))).mp ho) hc,
    fun h => ⟨hs hy, ht.le, sub_nonpos.mp (hz.2 h)⟩⟩

end

section

/-!
# Optical cap for the perturbed box

Working with families in a nonprincipal ultrafilter, we perturb the
optical function through the lid, then cap the perturbed box at a
small positive optical level. We set this up to work without assuming
convergence through any fixed larger box. Only convergence tests
centered on the lid are needed.
-/

open Ultra Guide

/-- Pointwise evaluation, with the index explicit. -/
abbrev vary {α : Sort*} (x : Hy α) : UIdx → α := @x

variable [Guide]

/-- Perturbation of the Core and Wall. Only some of the information
we will have; enough for optical perturbation. -/
class Mist where
  r : ℕ
  high_r : 30 ≤ r
  buffer : r + 5 ≤ j
  core' : Hy Star.Core
  clean' : Ev (Star.Clean order core')
  tends : Star.Core.Tends order uf (vary core') core
  W' : Hy (Wall (flat 4))
  metric {x : V 4} : x ∈ lid →
    TendsCAt (r + 1) uf (vary W'.h.mat) g.mat x
  omega {x : V 4} : x ∈ lid →
    TendsCAt (r + 1) uf (vary W'.Ω) W.Ω x
  symm {x : V 4} : x ∈ lid →
    ∀ᶠ p in uf ×ˢ 𝓝 x, (vary W'.h.mat p.1 p.2).IsSymm

open Mist
variable [Mist]

abbrev g' : Hy (Lor (flat 4)) := W'.h

lemma two_le_r : (2 : ℕ∞ω) ≤ r := by
  exact_mod_cast (show 2 ≤ r from le_trans (by decide) high_r)

lemma one_le_r : (1 : ℕ∞ω) ≤ r := le_trans (by decide) two_le_r

lemma r_inf : (r : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)

lemma r_j : (r : ℕ∞ω) + 1 + 1 ≤ j := by
  exact_mod_cast (show r + 1 + 1 ≤ j from le_trans (by omega) buffer)

variable {x : V 4} {z : V 3}

lemma tends_seed (hn : z ≠ 0) :
    TendsCAt (r + 1) uf (vary (seed core')) (seed core) z := by
  have hr : (r : ℕ∞ω) + 1 ≤ order :=
    le_trans le_self_add (r_j.trans (by exact_mod_cast high'))
  exact ((tends.sec hn).of_le hr).sub (contDiffAt_rad hn).tendsCAt

lemma tends_tweak' (hx : x ∈ lid) :
    TendsCAt (r + 1) uf (vary g'.mat) tweak x :=
  tends_tweak hx r_j (metric hx)

lemma sliced' (hx : x ∈ lid) :
    ∀ᶠ p in uf ×ˢ 𝓝 x, Sliced (vary g'.mat p.1 p.2) :=
  (metric hx).tendsto.eventually_sliced (frame_box (lid_box hx)).sliced (Mist.symm hx)

open Light
variable [Light]

/-- Properties required of a perturbed optical function near a point of the lid. -/
structure RayAt (u : Hy (V 4 → ℝ)) (x : V 4) : Prop where
  tends : TendsCAt r uf (vary u) beam x
  germ : ∀ᶠ p in uf ×ˢ 𝓝 x,
    Bichar.Optical (vary g'.mat p.1) (vary u p.1) p.2 ∧
    (p.2 0 = 0 → vary u p.1 p.2 = vary (seed core') p.1 (sp p.2))

class Drift where
  beam' : Hy (V 4 → ℝ)
  track {x : V 4} : x ∈ lid → RayAt beam' x

lemma drift [Eikonal.API] : Nonempty Drift := by
  let foot : Hy (V 4 → V 3) :=
    Eikonal.foot g'.mat 0 (seed core') (Eikonal.back tweak beam 0)
  refine ⟨seed core' ∘ foot, ?_⟩
  intro x hx
  obtain ⟨γ, hr, hγ⟩ := reach hx
  have hz := hγ _ left_mem_uIcc
  have he : tx 0 (sp (γ 0)) ∈ lid := by
    have he : tx 0 (sp (γ 0)) = γ 0 :=
      (congrArg (fun t => tx t (sp (γ 0))) (hr.time 0 left_mem_uIcc).symm).trans (tx_sp _)
    exact he.symm ▸ hz
  have p := Eikonal.API.perturb one_le_r r_inf.le hr (trace he)
    (tends_seed (ne_shell hz.1))
    (fun _ ht => tends_tweak' (hγ _ ht)) (fun _ ht => sliced' (hγ _ ht))
  refine ⟨p.tends_u, p.eventually_foot.mono fun q h => ⟨h.optical, fun ht => ?_⟩⟩
  exact congrArg (vary (seed core') q.1) (h.trace ht)

omit [Guide] [Light] [Mist] in
lemma eval_fd {ι : Type} {l : Filter ι}
    {f : ι → V 4 →L[ℝ] ℝ} {f₀ : V 4 →L[ℝ] ℝ} (hf : Tendsto f l (𝓝 f₀))
    {v : ι → V 4} {v₀ : V 4} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => f i (v i)) l (𝓝 (f₀ v₀)) :=
  (continuousAt_fst.clm_apply continuousAt_snd).tendsto.comp (hf.prodMk_nhds hv)

namespace RayAt
variable {u : Hy (V 4 → ℝ)}

lemma congr (h : RayAt u x) {v : Hy (V 4 → ℝ)}
    (he : ∀ᶠ p in uf ×ˢ 𝓝 x, vary u p.1 p.2 = vary v p.1 p.2) :
    RayAt v x := by
  refine ⟨h.tends.congr he (EventuallyEq.refl ..), ?_⟩
  filter_upwards [he.eventually_snd, h.germ] with p e hp
  change vary u p.1 =ᶠ[𝓝 p.2] vary v p.1 at e
  refine ⟨?_, fun h => e.eq_of_nhds.symm.trans (hp.2 h)⟩
  rw [Bichar.Optical, ← grad_congr e]
  exact hp.1

lemma grad_tendsto (h : RayAt u x) :
    Tendsto (fun p => grad (vary u p.1) p.2) (uf ×ˢ 𝓝 x) (𝓝 (grad beam x)) := by
  have hd := (h.tends.fderiv_right (by simpa only [zero_add] using one_le_r :
    0 + 1 ≤ (r : ℕ∞ω))).tendsto
  exact tendsto_pi_nhds.mpr fun i => eval_fd hd (tendsto_const_nhds (x := Pi.single i 1))

lemma transverse (h : RayAt u x) (hx : x ∈ W.face lid) :
    ∀ᶠ p in uf ×ˢ 𝓝 x,
      fderiv ℝ (vary W'.Ω p.1) p.2 (ray (vary g'.mat p.1) (vary u p.1) p.2) < 0 := by
  have hi := (metric hx.1).tendsto.matrix_inv (det_g hx.1)
  have hr := (hi.matrix_mulVec h.grad_tendsto).neg
  have hd := ((Mist.omega hx.1).fderiv_right le_rfl).tendsto
  exact (eval_fd hd hr).eventually (gt_mem_nhds (transverse_beam hx))

lemma cd_optical (h : RayAt u x) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Ev (∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u z ∧ Bichar.Optical g'.mat u z) := by
  have hc := h.tends.eventually_contDiffAt two_le_r (by decide)
  exact (tendsto_id.prodMk hy.tendsto).eventually
    ((hc.and (h.germ.mono fun _ => And.left)).eventually_snd)

end RayAt

/-! ## Standard parts -/

omit [Guide] [Mist] [Light] in section

/-- `Part x y` says that the hyperpoint `y` has standard part `x`. -/
def Part {X : Type*} [TopologicalSpace X] (x : X) (y : Hy X) :=
  Tendsto (vary y) uf (𝓝 x)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : X} {a' : Hy X} {s t : ℝ} {s' t' : Hy ℝ}

namespace Part

lemma tendsto (ha : Part a a') : Tendsto (vary a') uf (𝓝 a) := ha

lemma const (a : X) : Part a a := tendsto_const_nhds

lemma mem (ha : Part a a') {S : Set X} (h : S ∈ 𝓝 a) : Ev (a' ∈ S) := ha.tendsto h

lemma closed (ha : Part a a') {S : Set X} (hc : IsClosed S) (h : Ev (a' ∈ S)) : a ∈ S :=
  hc.mem_of_tendsto ha.tendsto h

lemma eq (ha : Part a a') {b : X} (e : a = b) : Part b a' := e ▸ ha

lemma congr (ha : Part a a') {b' : Hy X} (h : Ev (a' = b')) : Part a b' :=
  ha.tendsto.congr' h

lemma map (ha : Part a a') {f : X → Y} (hf : ContinuousAt f a) :
    Part (f a) (f a') :=
  hf.tendsto.comp ha.tendsto

lemma prod (ha : Part a a') {b : Y} {b' : Hy Y} (hb : Part b b') :
    Part (a, b) (a', b') :=
  ha.tendsto.prodMk_nhds hb.tendsto

lemma lt (hs : Part s s') (ht : Part t t') (h : s < t) : Ev (s' < t') :=
  hs.tendsto.eventually_lt ht.tendsto h

lemma le (hs : Part s s') (ht : Part t t') (h : Ev (s' ≤ t')) : s ≤ t :=
  le_of_tendsto_of_tendsto hs.tendsto ht.tendsto h

lemma neg (hs : Part s s') : Part (-s) (-s') := hs.tendsto.neg

lemma sub (hs : Part s s') (ht : Part t t') : Part (s-t) (s'-t') :=
  hs.tendsto.sub ht.tendsto

lemma mul (hs : Part s s') (ht : Part t t') : Part (s*t) (s'*t') :=
  hs.tendsto.mul ht.tendsto

variable {x' : Hy (V 4)}

lemma spPart (h : Part x x') : Part (sp x) (sp x') :=
  h.map continuous_sp.continuousAt

lemma timePart (h : Part x x') : Part (x 0) (x' 0) :=
  h.map (continuous_apply 0).continuousAt

lemma txPart (hs : Part s s') {z' : Hy (V 3)} (hz : Part z z') :
    Part (tx s z) (tx s' z') :=
  (hs.prod hz).map (continuousAt_fst.tx continuousAt_snd)

end Part

lemma part_compact {K : Set X} (hc : IsCompact K) (h : Ev (a' ∈ K)) :
    ∃ x ∈ K, Part x a' :=
  hc.ultrafilter_le_nhds (ultra.map (vary a')) (le_principal_iff.mpr h)

lemma part_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {y : Hy E} {n : ℕ∞ω} {f : E → F} {f' : Hy (E → F)}
    (h : TendsCAt n uf (vary f') f x) (hy : Part x y) :
    Part (f x) (f' y) :=
  h.tendsto_apply hy.tendsto

/-- An arbitrary positive infinitesimal. -/
def δ : Hy ℝ := 1 / (UIdx.index + 1 : ℝ)

lemma part_δ : Part 0 δ :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (near_atTop.mpr ev_index).tendsto

lemma part_neg_δ : Part 0 (-δ) := part_δ.neg.eq (neg_zero)

lemma pos_δ : Ev (0 < δ) :=
  Ev.of_forall (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))

/-- Uniformizing a product eventuality. -/
lemma uniform {P : Hy (X → Prop)} (h : ∀ᶠ p in uf ×ˢ 𝓝 a, vary P p.1 p.2) :
    ∃ S ∈ 𝓝 a, Ev (∀ x ∈ S, P x) := by
  obtain ⟨_, hi, S, hS, hm⟩ := eventually_prod_iff.mp h
  exact ⟨S, hS, hi.mono fun _ hi _ hy => hm hi hy⟩

/-! ## Comparison on vertical lines -/

def Growing (c : ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s ≤ t → c * (t - s) ≤ f t - f s

lemma growing_of_der {c : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h : ∀ t ∈ I, ∃ d, HasDerivAt f d t ∧ c ≤ d) :
    Growing c f I := by
  have hd : DifferentiableOn ℝ f I := by
    intro t ht
    obtain ⟨d, hd, -⟩ := h t ht
    exact hd.differentiableAt.differentiableWithinAt
  apply hI.mul_sub_le_image_sub_of_le_deriv hd.continuousOn (hd.mono interior_subset)
  intro t ht
  obtain ⟨d, hd, hc⟩ := h t (interior_subset ht)
  rw [hd.deriv]
  exact hc

lemma Growing.strict {c : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (h : Growing c f I) (hc : 0 < c) : StrictMonoOn f I :=
  fun s hs t ht hst =>
    sub_pos.mp ((mul_pos hc (sub_pos.mpr hst)).trans_le (h s hs t ht hst.le))

lemma uniform_growing (f : Hy (X → ℝ → ℝ)) {c : ℝ}
    (h : ∀ᶠ p in uf ×ˢ 𝓝 (s, a), ∃ d, HasDerivAt (vary f p.1 p.2.2) d p.2.1 ∧ c ≤ d) :
    ∃ I ∈ 𝓝 s, ∃ S ∈ 𝓝 a, Ev (∀ x ∈ S, Growing c (f x) I) := by
  obtain ⟨O, hO, he⟩ := uniform (a := (s, a))
    (P := fun p => ∃ d, HasDerivAt (f p.2) d p.1 ∧ c ≤ d) h
  obtain ⟨I, hI, S, hS, hs⟩ := mem_nhds_prod_iff.mp hO
  obtain ⟨b, hb, hbI⟩ := Metric.mem_nhds_iff.mp hI
  refine ⟨_, Metric.ball_mem_nhds s hb, S, hS, he.mono ?_⟩
  intro i hi x hx
  exact growing_of_der (convex_ball ..) fun t ht => hi (t, x) (hs ⟨hbI ht, hx⟩)

lemma gap {c : ℝ} (hc : 0 < c) (hs : Part s s') (ht : Part t t') (hst : s < t)
    {u v : Hy ℝ} (h : Ev (c * (t' - s') ≤ v - u)) :
    (Part 0 u → Ev (δ < v)) ∧ (Part 0 v → Ev (u ≤ -δ)) := by
  have hL := (Part.const c).mul (ht.sub hs)
  have hp : 0 - 0 < c * (t - s) := by rw [sub_zero]; exact mul_pos hc (sub_pos.mpr hst)
  constructor
  · intro hu
    filter_upwards [h, (part_δ.sub hu).lt hL hp] with i hi hlt
    exact (sub_lt_sub_iff_right _).mp (hlt.trans_le hi)
  · intro hv
    filter_upwards [h, (hv.sub part_neg_δ).lt hL hp] with i hi hlt
    exact ((sub_lt_sub_iff_left _).mp (hlt.trans_le hi)).le

end

lemma RayAt.growing {u : Hy (V 4 → ℝ)} (h : RayAt u x) (hx : x ∈ lid) :
    ∃ c : ℝ, 0 < c ∧ ∃ I ∈ 𝓝 (x 0), ∃ S ∈ 𝓝 (sp x),
      Ev (∀ w ∈ S, Growing c (fun t => u (tx t w)) I) := by
  have hf := frame_box (lid_box hx)
  have hp := hf.pos (optical_beam hx) hf.time
  rw [tx_single_zero] at hp
  obtain ⟨c, hc, hc'⟩ := exists_between hp
  refine ⟨c, hc, uniform_growing (fun w t => u (tx t w)) ?_⟩
  have hder : ∀ᶠ p in uf ×ˢ 𝓝 x,
      DifferentiableAt ℝ (vary u p.1) p.2 ∧ c < pd 0 (vary u p.1) p.2 :=
    (h.tends.eventually_differentiableAt one_le_r).and
      ((tendsto_pi_nhds.mp h.grad_tendsto 0).eventually (lt_mem_nhds hc'))
  have ht : Tendsto (fun p : ℝ × V 3 => tx p.1 p.2) (𝓝 (x 0, sp x)) (𝓝 x) := by
    have h := (continuous_fst.tx continuous_snd).tendsto (x 0, sp x)
    simpa only [tx_sp] using h
  filter_upwards [(tendsto_id.prodMap ht).eventually hder] with p h
  exact ⟨_, hasDerivAt_tx_left h.1, h.2.le⟩

open Drift
variable [Drift]

lemma ev_anchor (hx : x ∈ lid) {I : Set ℝ} (hI : I ∈ 𝓝 (x 0)) :
    ∀ᶠ z in 𝓝 (sp x), rad z < core.sec z →
      0 ∈ I ∧ ∀ z' : Hy (V 3), Part z z' → Ev (δ < beam' (tx 0 z')) := by
  rcases hx.1.2.lt_or_eq with h | h
  · exact (ev_sec h).mono fun _ hw hu => (hw.asymm hu).elim
  have he : x 0 = 0 := hx.2.trans ((T_zero_iff hx.1).mpr h)
  have ht : Tendsto (tx 0) (𝓝 (sp x)) (𝓝 x) := by
    rw [← he]
    exact (tx_sp x) ▸ (continuous_const.tx continuous_id).tendsto (sp x)
  have hu : ∀ᶠ p in uf ×ˢ 𝓝 (sp x),
      vary beam' p.1 (tx 0 p.2) = vary (seed core') p.1 p.2 := by
    filter_upwards [(tendsto_id.prodMap ht).eventually (track hx).germ] with p hp
    exact (hp.2 (tx_zero 0 p.2)).trans
      (congrArg (vary (seed core') p.1) (sp_tx 0 p.2))
  obtain ⟨B, hB, hb⟩ := uniform
    (P := fun w => beam' (tx 0 w) = seed core' w) hu
  rw [he] at hI
  filter_upwards [eventually_ne_nhds (ne_shell hx.1), eventually_eventually_nhds.mpr hB]
    with z hn hz h
  refine ⟨mem_of_mem_nhds hI, fun z' hp => ?_⟩
  have ha : Part (seed core z) (beam' (tx 0 z')) := by
    refine (part_eval (tends_seed hn) hp).congr ?_
    filter_upwards [hb, hp.mem hz] with i hi hm
    exact (hi _ hm).symm
  exact part_δ.lt ha (sub_pos.mpr h)

/-- At a nearby standard point off the lid we need not have convergence
of `beam'`. But a comparison with the lid (or, below the cut radius, with
the bottom) still gives strict signs on each side. -/
def Separates (y : V 4) : Prop :=
  y ∉ lid → ∀ y' : Hy (V 4), Part y y' → Ev (y' ∈ slab) →
    (y ∈ box ∧ Ev (beam' y' ≤ -δ)) ∨ (y ∉ box ∧ Ev (δ < beam' y'))

lemma separates (hx : x ∈ lid) : ∀ᶠ y in 𝓝 x, Separates y := by
  obtain ⟨c, hc, I, hI, S, hS, hg⟩ := (track hx).growing hx
  have ht : Tendsto (fun y => T (sp y)) (𝓝 x) (𝓝 (x 0)) := by
    rw [hx.2]
    exact (cd_T hx.1).continuousAt.tendsto.comp (continuous_sp.tendsto _)
  filter_upwards [
    (continuous_sp.tendsto x).eventually (eventually_eventually_nhds.mpr hS),
    ((continuous_apply 0).tendsto x).eventually (eventually_eventually_nhds.mpr hI),
    ht.eventually hI,
    (continuous_sp.tendsto x).eventually (ev_anchor hx hI)]
    with y hyS hyI hyT ha
  intro hn y' hp hys
  have hsl := hp.closed closed_slab hys
  have ht := hp.timePart
  have hz := hp.spPart
  have hg' : Ev (Growing c (fun t => beam' (tx t (sp y'))) I) := by
    filter_upwards [hg, hz.mem hyS] with i hi hm
    exact hi _ hm
  rcases lt_or_ge (rad (sp y)) (core.sec (sp y)) with h | h
  · right
    refine ⟨fun e => h.not_ge e.1.2, ?_⟩
    obtain ⟨h0, hδ⟩ := ha h
    filter_upwards [hg', hδ _ hz, ht.mem hyI, hys] with i hi hd hm hs
    have he := (hi.strict hc).monotoneOn h0 hm hs.2
    simpa only [tx_sp] using hd.trans_le he
  · have hs : sp y ∈ shell := ⟨hsl.1, h⟩
    have hT := Part.const (T (sp y))
    have ha : Part 0 (beam' (tx (T (sp y)) (sp y'))) :=
      (part_eval (track (cap_lid hs)).tends (hT.txPart hz)).eq (beam_zero (cap_lid hs))
    rcases lt_or_gt_of_ne (show y 0 ≠ T (sp y) from fun e => hn ⟨hs, e⟩) with h | h
    · left
      refine ⟨⟨hs, hsl.2, h.le⟩, (gap hc ht hT h ?_).2 ha⟩
      filter_upwards [hg', ht.mem hyI, ht.lt hT h] with i hi hm hlt
      simpa only [tx_sp] using hi _ hm _ hyT hlt.le
    · right
      refine ⟨fun e => h.not_ge e.2.2, (gap hc hT ht h ?_).1 ha⟩
      filter_upwards [hg', ht.mem hyI, hT.lt ht h] with i hi hm hlt
      simpa only [tx_sp] using hi _ hyT _ hm hlt.le

/-! ## Patching and capping -/

omit [Guide] [Light] [Mist] [Drift] in
lemma buffer_compact {K : Set (V 4)} (hc : IsCompact K) {P : V 4 → Prop}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ N : Set (V 4), IsCompact N ∧ K ⊆ interior N ∧ ∀ x ∈ N, P x := by
  have hs : K ⊆ interior {x | P x} :=
    fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨N, hc, hs, hn⟩ := exists_compact_between hc isOpen_interior hs
  exact ⟨N, hc, hs, fun _ h => interior_subset (hn h)⟩

lemma band : ∃ K : Set (V 4), IsCompact K ∧ lid ⊆ interior K ∧
    (∀ x ∈ K, Separates x) ∧ Ev (∀ x ∈ K, ContinuousAt beam' x) := by
  let P (y : V 4) :=
    Separates y ∧ ∀ y' : Hy (V 4), Part y y' → Ev (ContinuousAt beam' y')
  have hp (x) (hx : x ∈ lid) : ∀ᶠ y in 𝓝 x, P y := by
    obtain ⟨B, hB, h⟩ := uniform (P := fun y => ContinuousAt beam' y)
      (track hx).tends.eventually_continuousAt
    filter_upwards [separates hx, eventually_eventually_nhds.mpr hB] with y hs hy
    refine ⟨hs, fun y' hp => ?_⟩
    filter_upwards [h, hp.mem hy] with i hi hm using hi _ hm
  obtain ⟨K, hc, hs, h⟩ := buffer_compact compact_lid hp
  refine ⟨K, hc, hs, fun x hx => (h x hx).1, ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_⟩
  obtain ⟨x, hx, hp⟩ := part_compact hc hy
  exact (h x hx).2 _ hp

/-- A standard point at which capping at label `δ` will not acquire
spurious standard parts. -/
def Guard (u : Hy (V 4 → ℝ)) (x : V 4) : Prop :=
  ∀ y : Hy (V 4), Part x y → Ev (y ∈ slab) → Ev (u y ≤ δ) → x ∈ box

class Cap where
  u : Hy (V 4 → ℝ)
  optics {x : V 4} : x ∈ lid → RayAt u x
  cont : Ev (Continuous u)
  dimmed {x : V 4} : x ∈ box → x ∉ lid →
    ∀ y : Hy (V 4), Part x y → Ev (y ∈ slab) → Ev (u y ≤ -δ)
  region : Set (V 4)
  compact : IsCompact region
  inner : box ⊆ interior region
  guard : ∀ x ∈ region, Guard u x

lemma makeCap : Nonempty Cap := by
  obtain ⟨K, hc, hs, hsep, hcont⟩ := band
  obtain ⟨L, hL, hL₀, hLK⟩ := exists_compact_between compact_lid isOpen_interior hs
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_continuous_zero_one_of_isCompact'
    hL isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hLK)
  let u : Hy (V 4 → ℝ) := fun x => χ x * (beam' x - -δ) + -δ
  have he₀ [UIdx] {y : V 4} (hy : y ∉ K) : u y = -δ := by
    have h : χ y = 0 := hχ₀ fun e => hy (interior_subset e)
    rw [show u y = _ * _ + _ from rfl, h, zero_mul, zero_add]
  have he₁ [UIdx] {y : V 4} (hy : y ∈ L) : u y = beam' y := by
    have h : χ y = 1 := hχ₁ hy
    rw [show u y = _ * _ + _ from rfl, h, one_mul, sub_add_cancel]
  have hg (x) (hx : x ∈ box) : ∀ᶠ z in 𝓝 x, Guard u z := by
    by_cases hn : x ∈ lid
    · filter_upwards [separates hn,
        isOpen_interior.mem_nhds (hL₀ hn)] with z hs hz
      intro y hp hy hu
      by_contra h
      have hn : z ∉ lid := fun e => h (lid_box e)
      have hd := ((hs hn y hp hy).resolve_left (fun e => h e.1)).2
      apply ev_not.mp _ hu
      filter_upwards [hd, hp.mem (mem_interior_iff_mem_nhds.mp hz)] with i hi hm
      rw [he₁ hm]
      exact hi.not_ge
    · exact (ev_box hx hn).mono fun _ hz _ hp hy _ => hz (hp.closed closed_slab hy)
  obtain ⟨N, hN, hN₀, hg⟩ := buffer_compact compact_box hg
  refine ⟨u, ?_, ?_, ?_, N, hN, hN₀, hg⟩
  · intro x hx
    refine (track hx).congr ?_
    have he : ∀ᶠ p in uf ×ˢ 𝓝 x, p.2 ∈ L :=
      tendsto_snd (mem_interior_iff_mem_nhds.mp (hL₀ hx))
    filter_upwards [he] with p hp using (@he₁ p.1 _ hp).symm
  · refine hcont.mono ?_
    intro i hi
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ K
    · exact (χ.continuous.continuousAt.mul
        ((hi _ hx).sub continuousAt_const)).add continuousAt_const
    · have he : u =ᶠ[𝓝 x] (fun _ => -δ) := by
        filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with _ hy using he₀ hy
      exact continuousAt_const.congr he.symm
  · intro x hx hn y hp hy
    by_cases hk : x ∈ K
    · have hd := ((hsep x hk hn y hp hy).resolve_right (fun e => e.1 hx)).2
      exact hd.mono fun hi => add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (hχ _).1 (sub_nonpos.mpr hi))
    · exact (hp.mem (hc.isClosed.isOpen_compl.mem_nhds hk)).mono fun hi => (he₀ hi).le

omit [Drift]

lemma cap_exists [Eikonal.API] : Nonempty Cap := by
  obtain ⟨_⟩ := drift
  exact makeCap

open Cap
variable [Cap]

/-- The perturbed box. -/
def box' : Hy (Set (V 4)) := region ∩ slab ∩ {x | u x ≤ δ}

lemma compact_box' : Ev (IsCompact box') :=
  Cap.cont.mono fun h => (Cap.compact.inter_right closed_slab).inter_right
    (isClosed_le h continuous_const)

variable {y : Hy (V 4)}

lemma part_box' (hy : Ev (y ∈ box')) : ∃ x ∈ box, Part x y := by
  obtain ⟨x, hx, hp⟩ := part_compact Cap.compact hy.left.left
  exact ⟨x, Cap.guard x hx y hp hy.left.right hy.right, hp⟩

lemma part_cap (hy : Ev (y ∈ box')) (hu : Ev (-δ < u y)) :
    ∃ x ∈ lid, Part x y := by
  obtain ⟨x, hx, hp⟩ := part_box' hy
  refine ⟨x, ?_, hp⟩
  by_contra hn
  exact ev_not.mp (hu.mono fun h => h.not_ge) (dimmed hx hn y hp hy.left.right)

lemma in_box' (hx : x ∈ box) (hp : Part x y)
    (hy : Ev (y ∈ slab)) (hu : Ev (u y ≤ δ)) : Ev (y ∈ box') :=
  ((hp.mem (mem_interior_iff_mem_nhds.mp (Cap.inner hx))).and hy).and hu

lemma local_mem :
    Ev (∀ y ∈ box', ∀ᶠ p in 𝓝 y, p ∈ box' ↔ p ∈ tube ∧ 0 ≤ p 0 ∧ u p ≤ δ) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨_, hx, hp⟩ := part_box' hy
  refine (hp.mem (isOpen_interior.mem_nhds (Cap.inner hx))).mono ?_
  intro i hi
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with p h
  exact ⟨fun e => ⟨e.1.2.1, e.1.2.2, e.2⟩, fun e => ⟨⟨h, e.1, e.2.1⟩, e.2.2⟩⟩

lemma box'_sub {D : Set (V 4)} (hs : box ⊆ D) (ho : RelOpen D tube) :
    Ev (box' ⊆ D) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨_, hx, hp⟩ := part_box' hy
  exact ev_imp.mp (hp.tendsto.eventually
    (eventually_nhdsWithin_iff.mp (ho.mem _ (hs hx)))) hy.left.right.left

/-! ## Identification at the bottom -/

variable {z' : Hy (V 3)}

omit [Cap] [Light] in
lemma part_seed (hp : Part z z') (hn : z ≠ 0) :
    Part (seed core z) (seed core' z') :=
  part_eval (tends_seed hn) hp

omit [Guide] [Mist] [Light] [Cap] in
lemma bot_slab (hd : Ev (z' ∈ disk)) : Ev (tx 0 z' ∈ slab) :=
  hd.mono fun h => ⟨tx_mem_tube.mpr h, (tx_zero ..).ge⟩

lemma label_eq (hz : z ∈ shell) (hp : Part z z') (hd : Ev (z' ∈ disk)) :
    Ev (max (-δ) (u (tx 0 z')) = max (-δ) (seed core' z')) := by
  have ht := (Part.const 0).txPart hp
  rcases hz.2.eq_or_lt with he | h
  · filter_upwards [(tendsto_id.prodMk ht.tendsto).eventually
      (optics (bot_lid.mpr he)).germ] with i hi
    have e : u (tx 0 z') = seed core' (sp (tx 0 z')) := hi.2 (tx_zero _ z')
    rw [e, sp_tx]
  · have hu := dimmed (bot_box.mpr hz) (mt bot_lid.mp h.ne) _ ht (bot_slab hd)
    have hs := (part_seed hp (ne_shell hz)).lt part_neg_δ (sub_neg.mpr h)
    filter_upwards [hu, hs] with i hu hs
    rw [max_eq_left hu, max_eq_left hs.le]

lemma part_bot (h : Ev (tx 0 z' ∈ box')) :
    Ev (z' ∈ disk) ∧ ∃ z ∈ shell, Part z z' := by
  obtain ⟨x, hx, hp⟩ := part_box' h
  exact ⟨h.mono (fun h => tx_mem_tube.mp h.1.2.1),
    sp x, hx.1, hp.spPart.congr (Ev.of_forall (sp_tx ..))⟩

lemma label :
    Ev (∀ z, tx 0 z ∈ box' → max (-δ) (u (tx 0 z)) = max (-δ) (seed core' z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun h => ?_
  obtain ⟨hd, _, hz, hp⟩ := part_bot h
  exact label_eq hz hp hd

omit [Cap] [Light] in
lemma part_shell (hd : Ev (z' ∈ disk)) (hs : Ev (seed core' z' ≤ δ)) :
    ∃ z ∈ shell, Part z z' := by
  obtain ⟨z, hz, hp⟩ := part_compact isCompact_disk hd
  have hn : 0.08 - rad z ≤ 0 := by
    refine ((Part.const _).sub (hp.map continuous_rad.continuousAt)).le part_δ ?_
    filter_upwards [hs, clean'] with i h hc
    exact (tsub_le_tsub_right (sec_lb hc _).le _).trans h
  have hn' : z ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) (sub_nonpos.mp hn))
  exact ⟨z, ⟨hz, sub_nonpos.mp ((part_seed hp hn').le part_δ hs)⟩, hp⟩

lemma bottom : Ev (∀ z, tx 0 z ∈ box' ↔ z ∈ disk ∧ seed core' z ≤ δ) := by
  refine ev_forall.mpr fun z => ev_iff.mpr ⟨?_, ?_⟩
  · intro h
    filter_upwards [label, h, pos_δ] with i hl h hd
    refine ⟨tx_mem_tube.mp h.1.2.1, le_trans (le_max_right (-δ) _) ?_⟩
    rw [← hl _ h]
    exact max_le ((neg_neg_of_pos hd).trans hd).le h.2
  · intro h
    obtain ⟨_, hz, hp⟩ := part_shell h.left h.right
    refine in_box' (bot_box.mpr hz) ((Part.const 0).txPart hp) (bot_slab h.left) ?_
    filter_upwards [label_eq hz hp h.left, h, pos_δ] with i he h hd
    refine le_trans (le_max_right (-δ) _) ?_
    rw [he]
    exact max_le ((neg_neg_of_pos hd).trans hd).le h.2

end

section

/-!
# The wall strip and conclusion of the polishing step

We compute the new deadline by inversion in marked coordinates near
the old deadline. We finish the upper box construction, including
propagation of smoothness from the fold up to the wall (using drainage
of past sets in the box).
-/

open Ultra Guide

open Sweep

/-! ## The wall strip of the guide -/

lemma rim_face {w : Wall (flat 4)} {D : Set (V 4)} {k : ℕ∞ω}
    (h : w.Basic k D) (ho : RelOpen D tube) (θ : sph 2) (hx : tx 0 θ.val ∈ D) :
    tx 0 θ.val ∈ w.face D := by
  rw [h.face_eq]
  refine ⟨hx, fun hi => ?_⟩
  have ht := interior_mono ho.subset hi
  rw [mem_interior_tube, sp_tx, mem_interior_disk] at ht
  exact ht.ne (rad_eq_one.mpr θ.2)

variable [Guide] {q : cyl} {x : V 4}

lemma rim_box (θ : sph 2) : tx 0 θ.val ∈ W.face box := by
  have hx := bot_box.mpr (sphere_shell θ)
  exact ⟨hx, (rim_face valid.good.toBasic valid.relOpen θ (valid.sub hx)).2⟩

lemma mark_strip : q ∈ W.dom box ↔ q.1 ∈ Icc (shoe.base q.2) (roof.deadline q.2) :=
  Set.ext_iff.mp valid.dom _

lemma mark_end : q ∈ W.dom lid ↔ q.1 = roof.deadline q.2 :=
  Set.ext_iff.mp valid.dom_top _

lemma mark_base : q ∈ range shoe.ring ↔ q.1 = shoe.base q.2 :=
  Set.ext_iff.mp shValid.ring_eq _

lemma mark_inj : InjOn W.mark (W.face box) :=
  valid.good.injOn.mono (Wall.face_mono valid.sub)

lemma end_iff (hx : x ∈ W.face box) (he : W.mark x = q) :
    q.1 = roof.deadline q.2 ↔ x ∈ lid := by
  refine mark_end.symm.trans ⟨?_, fun h => ⟨x, ⟨h, hx.2⟩, he⟩⟩
  rintro ⟨y, hy, e⟩
  rw [mark_inj hx ⟨lid_box hy.1, hy.2⟩ (he.trans e.symm)]
  exact hy.1

lemma base_iff (hx : x ∈ W.face box) (he : W.mark x = q) :
    q.1 = shoe.base q.2 ↔ x 0 = 0 := by
  rw [← mark_base]
  constructor
  · rintro ⟨θ, rfl⟩
    rw [mark_inj hx (rim_box θ) (he.trans (valid.mark θ).symm), tx_zero]
  intro ht
  rcases disk_cases (box_tube hx.1) with hi | ⟨θ, hθ⟩
  · have hu : x ∈ interior roof.U :=
      valid.relOpen.interior_eq.symm ▸ (show x ∈ roof.U ∩ interior tube from
        ⟨valid.sub hx.1, mem_interior_tube.mpr hi⟩)
    exact ((valid.good.pos hu).ne' hx.2).elim
  · refine ⟨θ, (valid.mark θ).symm.trans ?_⟩
    rw [hθ, ← ht, tx_sp]
    exact he

lemma cap_gap (θ : sph 2) : shoe.base θ < roof.deadline θ := by
  let q : cyl := (shoe.base θ, θ)
  obtain ⟨φ, hφ⟩ := (mark_base (q := q)).mpr rfl
  have he := (valid.mark φ).trans hφ
  refine lt_of_le_of_ne (mark_strip.mp ⟨_, rim_box φ, he⟩).2 ?_
  intro h
  have hs := bot_lid.mp ((end_iff (rim_box φ) he).mp h)
  exact (sec_ub _).ne (hs.trans (rad_eq_one.mpr φ.2))

lemma continuous_base : Continuous shoe.base := by
  have hc : Continuous shoe.ring := by
    have hf : Continuous (fun θ : sph 2 => tx 0 θ.val) :=
      continuous_const.tx continuous_subtype_val
    exact (valid.good.cd_mark.continuousOn.comp_continuous hf
      (fun θ => Wall.face_mono valid.sub (rim_box θ))).congr valid.mark
  have hs : Function.Surjective (fun θ => (shoe.ring θ).2) := by
    intro θ
    obtain ⟨φ, hφ⟩ := (mark_base (q := (shoe.base θ, θ))).mpr rfl
    exact ⟨φ, congrArg Prod.snd hφ⟩
  rw [(hc.snd.isClosedMap.isQuotientMap hc.snd hs).continuous_iff]
  exact hc.fst.congr fun θ => mark_base.mp (mem_range_self θ)

omit [Guide] in
lemma unit_tube : Drum.unit.tube = tube := Set.ext fun _ => mem_disk.symm

/-! ## Drainage and preparation -/

omit [Guide] in
lemma drained {h : Lor (flat 4)} {K : Set (V 4)} (hc : IsCompact K)
    (hs : K ⊆ slab) (hp : ∀ x ∈ K, 0 < x 0 → Down .unit h K x) :
    Drained .unit h K :=
  ⟨hc, unit_tube.symm ▸ (show K ⊆ tube from fun _ hx => (hs hx).1), hp,
    fun _ hx hn => (hn.not_ge (hs hx).2).elim⟩

omit [Guide] in
lemma down_interior {h : Lor (flat 4)} {K : Set (V 4)} (hp : 0 < x 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ slab → y ∈ K) : Down .unit h K x := by
  apply Down.of_mem
  rw [unit_tube]
  exact eventually_nhdsWithin_iff.mpr
    ((((continuous_apply 0).tendsto x).eventually (lt_mem_nhds hp)).and he |>.mono
      fun _ h ht => h.2 ⟨ht, h.1.le⟩)

lemma drained_box [Light] : Drained .unit g box := by
  refine drained compact_box box_slab fun x hx hp => ?_
  by_cases hl : x ∈ lid
  · have h := eventually_nhdsWithin_iff.mpr (lid_barrier hl hp)
    apply down_barrier (f := Light.beam)
    · rw [unit_tube]
      exact h.mono fun _ => And.left
    · rw [unit_tube, beam_zero hl]
      exact h.mono fun _ => And.right
  · exact down_interior hp (ev_box hx hl)

lemma ready [PaneAPI] [Eikonal.API] : Ready j shoe core roof := by
  obtain ⟨_⟩ := light
  exact ⟨drained_box, valid.good.pane_near valid.sub valid.relOpen valid.temporal valid.time,
    fun _ => bot_box, fun θ => (rim_box θ).1, continuous_base, cap_gap⟩

omit [Guide] in section

lemma drained_past [Lor.LimitAPI] {h : Lor (flat 4)} {K : Set (V 4)}
    (hg : h.GoodOn K) (ht : h.TemporalOn (fun p : V 4 => p 0) K)
    (hs : K ⊆ slab) (hd : Drained .unit h K) (x : V 4) :
    Drained .unit h {z | h.Causal K z x} := by
  have hc := (ht.stronglyCausal hg).isClosed_causal hg hd.compact
  have hsub : {z | h.Causal K z x} ⊆ K := fun _ hz => hz.left_mem
  refine drained (hd.compact.of_isClosed_subset (hc.preimage
    (continuous_id.prodMk continuous_const)) hsub) (hsub.trans hs) ?_
  intro z hz ht
  obtain ⟨U, hu, h⟩ := hd.pos z (hsub hz) ht
  refine ⟨U, hu, fun y hy => Lor.Causal.trans ?_ hz⟩
  obtain ⟨p, hp, hm, rfl, rfl⟩ := hy
  refine ⟨p, hp, fun t ht => h _ ?_, rfl, rfl⟩
  have hs := Icc_subset_Icc_left (b := (1:ℝ)) ht.1
  exact (hp.mono hs).causal ht.2 (fun _ h => hm (hs h))

lemma improve [PaneAPI] [Lor.LimitAPI] {K D : Set (V 4)}
    {w : Wall (flat 4)} {n : ℕ} {c : Star.Core} {a : ℝ}
    (hp : Sweep.Polish n (c.fold.scale a) w D)
    (hK : K ⊆ D) (hs : K ⊆ slab) (hd : Drained .unit w.h K)
    {y : V 4} (hy : y ∈ K)
    (hreg : ∀ z ∈ interior disk, w.h.Causal K (tx 0 z) y → SmoothNear c.fold z) :
    ∃ U, U ⊆ D ∧ w.Good ∞ U ∧ y ∈ U := by
  have hdr := drained_past (hp.pane.goodOn.mono hK) (hp.pane.temporal.mono hK) hs hd y
  have hi := hp.improves (drained := hdr)
  obtain ⟨U, hU, hUD, hu⟩ := hi (fun _ hz => hK hz.left_mem) (fun z hz hy =>
    (hreg z hz hy).mono fun _ h => Data.contDiffAt_scale h a)
  exact ⟨U, hUD, hu.toGood, hU (Lor.Causal.refl hy)⟩

lemma frame_pane [PaneAPI] {w : Wall (flat 4)} {D : Set (V 4)} {k : ℕ∞ω}
    (hp : w.Pane k D) (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, Frame w.h y := by
  obtain ⟨_, hs, hr⟩ := hp.regularNear
  exact Frame.eventually ⟨hp.good hx, hp.temporal _ hx, hp.time _ hx⟩
    (cont_cone hr (hs hx))

/-- Through the cap, we can drain at a boundary point by opticality. -/
lemma down_cap {h : Lor (flat 4)} {K : Set (V 4)} {f : V 4 → ℝ} {c : ℝ}
    (hp : 0 < x 0) (hfx : f x ≤ c)
    (hK : ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ tube ∧ 0 ≤ y 0 ∧ f y ≤ c)
    (hc : Continuous f)
    (hw : f x = c → ∀ᶠ y in 𝓝 x, h.WTimeAt f y) :
    Down .unit h K x := by
  rcases hfx.lt_or_eq with hl | he
  · refine down_interior hp ?_
    filter_upwards [hK, (hc.tendsto x).eventually (gt_mem_nhds hl)] with y hk hf hy
    exact hk.mpr ⟨hy.1, hy.2, hf.le⟩
  apply down_barrier ((hw he).filter_mono nhdsWithin_le_nhds)
  rw [unit_tube, eventually_nhdsWithin_iff]
  filter_upwards [hK, ((continuous_apply 0).tendsto x).eventually (lt_mem_nhds hp)]
    with y hk hp hy hfy
  exact hk.mpr ⟨hy, hp.le, hfy.trans hfx⟩

end

open Mist
variable [Mist]

/-- Remaining information supplied by Gloss. -/
class Coat where
  k : ℕ
  hk : r + 3 ≤ k
  D : Set (V 4)
  length : ℝ
  polished : Polished k W box (core'.fold.scale length) W' D

open Coat
variable [Coat]

lemma rk : (r : ℕ∞ω) + 1 ≤ k := by
  exact_mod_cast (show r + 1 ≤ k from le_trans (by omega) Coat.hk)

lemma pane' : Ev (W'.Pane k D) := polished.polish.mono fun h => h.pane

lemma closed_face {y : Hy (V 4)} (hx : x ∈ box) (hp : Part x y) (hy : Ev (W'.Ω y = 0)) :
    W.Ω x = 0 :=
  tendsto_nhds_unique ((polished.omega _ hx).tendsto_apply hp.tendsto)
    (tendsto_const_nhds.congr' (show (fun _ => (0:ℝ)) =ᶠ[uf] _ from
      hy.mono fun h => h.symm))

variable [Light] [Cap]
open Cap

lemma sub' : Ev (box' ⊆ D) := box'_sub polished.sub polished.base.tube

/-- Needed optical germs through the cap. -/
lemma optical' [PaneAPI] :
    Ev (∀ y ∈ box', -δ < u y →
      ∀ᶠ z in 𝓝 y, Frame g' z ∧ ContDiffAt ℝ 2 u z ∧ Bichar.Optical g'.mat u z) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hu => ?_
  obtain ⟨x, hx, hp⟩ := part_cap hy hu
  filter_upwards [pane', sub', hy, (optics hx).cd_optical hp] with i hw hs hy ho
  exact (frame_pane hw (hs hy)).and ho

lemma drained' [PaneAPI] : Ev (Drained .unit g' box') := by
  filter_upwards [compact_box', Cap.cont, local_mem, optical', pos_δ] with i hc hf hm ho hd
  refine drained hc (fun _ hx => hx.1.2) (fun x hx hp =>
    down_cap hp hx.2 (hm x hx) hf (fun he => ?_))
  have hudy := ((neg_neg_of_pos hd).trans hd).trans_eq he.symm
  exact (ho x hx hudy).mono fun _ h =>
    h.1.wTime h.2.2 (h.2.1.of_le (by decide))

lemma transverse' :
    Ev (∀ y ∈ W'.face box', -δ < u y →
      fderiv ℝ W'.Ω y (ray g'.mat u y) < 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hu => ?_
  obtain ⟨x, hx, hp⟩ := part_cap hy.left hu
  have hxΩ := closed_face (lid_box hx) hp hy.right
  exact (tendsto_id.prodMk hp.tendsto).eventually ((optics hx).transverse ⟨hx, hxΩ⟩)

/-- It remains to read out the deadline and prove the strip properties. -/
def Strip (e : Hy (sph 2 → ℝ)) : Prop :=
  Ev ((W'.dom box' ⊆ {q | shoe.base q.2 ≤ q.1}) ∧
    W'.dom {x ∈ box' | u x < 0} = {q | q.1 ∈ Ico (shoe.base q.2) (e q.2)} ∧
    W'.dom {x ∈ box' | u x = 0} = {q | q.1 = e q.2})

def capBox : Hy Build.Upper := ⟨W', D, box', u, δ⟩

lemma cap_ray [UIdx] (x : V 4) : capBox.ray x = ray g'.mat u x := by
  rw [Build.Upper.ray, scalar_grad]
  rfl

lemma upper_of_strip [PaneAPI] [Lor.LimitAPI] {e : Hy (sph 2 → ℝ)} (he : Strip e) :
    Ev (Build.IsUpper r core' Coat.length shoe.base capBox e) := by
  filter_upwards [pos_δ, polished.polish, compact_box', sub', local_mem, Cap.cont,
    optical', transverse', bottom, label, drained', he]
    with i hd hp hc hs hm hf ho ht hb hl hdr he
  have hw := hp.pane
  refine ⟨hd, hw.toGood.of_le (two_le_r.trans le_self_add) rk, hw.tube, hc, hs,
    hw.temporal.mono hs, fun x hx => hw.time _ (hs hx), hm, fun _ _ => hf.continuousAt,
    ?_, ?_, hb, hl, ?_, ?_, he.1, he.2.1, he.2.2⟩
  · intro x hx h
    have ho := ho x hx h
    refine ⟨scalar_cd.mpr ho.self_of_nhds.2.1, ?_⟩
    filter_upwards [ho] with z hz
    rw [cap_ray]
    exact ⟨hz.1.ray_causal hz.2.2, ray_ne hz.2.2, hz.1.ray_null hz.2.2⟩
  · intro x hx h
    rw [cap_ray, scalar_jac]
    exact ht x hx h
  · intro z hz h
    exact hp.data z hz (hs ((hb z).mpr ⟨interior_subset hz, h.le⟩))
  · intro x hx _ h
    exact improve hp hs (fun _ hx => hx.1.2) hdr hx h

/-! ## Comparing to graphs on the marked cylinder -/

omit [Guide] [Mist] [Coat] [Light] [Cap] in section

/-- Vertical derivative positive. -/
structure Rising (f : cyl → ℝ) (q : cyl) : Prop where
  cd : CdAt cyl line 1 f q
  pos : 0 < (jac cyl line f q *ᵥ Pi.single 0 1) 0

lemma rising {w : Wall (flat 4)} {S : Set (V 4)} {n : ℕ∞ω} (hw : w.Good n S)
    (hq : q ∈ w.dom S) {v : V 4 → ℝ} (hc : CdAt (flat 4) line 1 v (w.param S q))
    (hp : ∀ z, w.h.time (w.param S q) z → 0 < (jac (flat 4) line v (w.param S q) *ᵥ z) 0) :
    Rising (v ∘ w.param S) q := by
  have hs := hw.isParam
  have hd := (hs.cd.cdAt (hs.isOpen.mem_nhds hq)).of_le (one_le_two.trans hw.low)
  refine ⟨hc.comp _ hd, ?_⟩
  rw [jac_comp _ hc hd, ← Matrix.mulVec_mulVec]
  exact hp _ (hs.time q hq)

lemma vert_vec : (Pi.single 0 1 : V 3) = vprod 1 2 (1, 0) := by
  rw [vprod_eq_append]
  funext i
  fin_cases i <;> rfl

variable {f : cyl → ℝ}

lemma Rising.deriv (h : Rising f q) : 0 < deriv (fun s => f (s, q.2)) q.1 := by
  have hp := h.pos
  rw [vert_vec, ← jac_partial_left h.cd, jac_mulVec, linChart_line, linChart_symm_line] at hp
  exact hp

lemma Rising.det (h : Rising f q) : (jac cyl cyl (fun q => (f q, q.2)) q).det ≠ 0 := by
  rw [jac_prodMk h.cd (cd_snd (sph.reg 2 1)).cdAt, jac_snd]
  intro hd
  obtain ⟨v, hn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨⟨a, b⟩, rfl⟩ := (vprod 1 2).surjective v
  rw [vstack_mulVec, ← map_zero (vprod 1 2), (vprod 1 2).injective.eq_iff,
    Prod.mk_eq_zero, sndMat_mulVec_vprod] at hv
  obtain ⟨he, rfl⟩ := hv
  have ha : vprod 1 2 (a, 0) = a 0 • (Pi.single 0 1 : V 3) := by
    rw [vert_vec, ← map_smul]
    congr 1
    refine Prod.ext ?_ (smul_zero _).symm
    funext i
    rw [Subsingleton.elim i 0]
    exact (mul_one _).symm
  rw [ha, Matrix.mulVec_smul] at he
  have hz := (mul_eq_zero.mp (congrFun he 0)).resolve_right h.pos.ne'
  exact hn (by rw [ha, hz, zero_smul])

variable {q' : Hy cyl}

lemma Part.fst (h : Part q q') : Part q.1 q'.1 := h.map continuousAt_fst
lemma Part.snd (h : Part q q') : Part q.2 q'.2 := h.map continuousAt_snd

lemma sign_rising (hq : Part q q') {t : Hy ℝ} (ht : Part q.1 t)
    {F : Hy (cyl → ℝ)} (hz : Ev (F (t, q'.2) = 0))
    (h : ∀ p : Hy cyl, Part q p → Ev (Rising F p)) :
    Ev ((F q' < 0 ↔ q'.1 < t) ∧ (F q' = 0 ↔ q'.1 = t)) := by
  have hr : Ev (∀ s ∈ uIcc q'.1 t, Rising F (s, q'.2)) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have hlo := hq.fst.tendsto.min ht.tendsto
    have hhi := hq.fst.tendsto.max ht.tendsto
    rw [min_self] at hlo
    rw [max_self] at hhi
    have hp : Part q.1 s :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hs.left hs.right
    exact h _ (hp.prod hq.snd)
  filter_upwards [hr, hz] with i hr hz
  have hmono : StrictMonoOn (fun s => F (s, q'.2)) (uIcc q'.1 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun _ hs => ((hr _ hs).cd.continuousAt.comp (f := fun s => (s, q'.2))
        (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt)
      (fun _ hs => (hr _ (interior_subset hs)).deriv)
  rw [← hz]
  exact ⟨hmono.lt_iff_lt left_mem_uIcc right_mem_uIcc, hmono.eq_iff_eq left_mem_uIcc right_mem_uIcc⟩

lemma part_sphere (a : Hy (sph 2)) : ∃ θ, Part θ a := by
  obtain ⟨θ, -, h⟩ := part_compact (a' := a) isCompact_univ
    (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨θ, h⟩

/-- Stability of a zero graph by the inverse theorem. -/
lemma zero_graph {d : sph 2 → ℝ} (hc : Continuous d)
    (hz : ∀ θ, f (d θ, θ) = 0) (hr : ∀ θ, Rising f (d θ, θ))
    {f' : Hy (cyl → ℝ)} {n : ℕ∞ω} (hn : 1 ≤ n)
    (ht : ∀ θ, TendsMCAt cyl line n uf (@f') f (d θ, θ)) :
    ∃ d' : Hy (sph 2 → ℝ), Ev (∀ θ, f' (d' θ, θ) = 0) ∧
      ∀ θ, TendsMCAt (sph 2) line n uf @d' d θ := by
  let K : Set cyl := range (fun θ => (d θ, θ))
  have hK : IsCompact K := isCompact_range (hc.prodMk continuous_id)
  let F : cyl → cyl := fun q => (f q, q.2)
  let F' : Hy (cyl → cyl) := fun q => (f' q, q.2)
  have hi : InjOn F K := by
    rintro _ ⟨θ, rfl⟩ _ ⟨φ, rfl⟩ he
    obtain rfl : θ = φ := congrArg Prod.snd he
    rfl
  have hF : TendsMCOn cyl cyl n uf @F' F K := by
    rintro _ ⟨θ, rfl⟩
    exact (ht θ).prodMk (cd_snd (sph.reg 2 n)).cdAt.tendsMCAt
  obtain ⟨g', g₀, hg, -, hl, hr', -⟩ :=
    hF.exists_inverse hn hK hi (by rintro _ ⟨θ, rfl⟩; exact (hr θ).det)
  let s : sph 2 → cyl := fun θ => (0, θ)
  have hs : Cd (sph 2) cyl n s := cd_const.prodMk (sph.reg 2 n)
  have hFs (θ) : F (d θ, θ) = s θ := Prod.ext (hz θ) rfl
  have hsK (θ) : s θ ∈ F '' K := ⟨_, mem_range_self θ, hFs θ⟩
  refine ⟨fun θ => (g' inferInstance (s θ)).1, ev_forall.mpr fun a => ?_, fun θ => ?_⟩
  · obtain ⟨θ, hp⟩ := part_sphere a
    have hp' := (hp.map hs.cdAt.continuousAt).tendsto.mono_right (nhds_le_nhdsSet (hsK θ))
    filter_upwards [(tendsto_id.prodMk hp').eventually hr'] with i hi
    have he : ((g' i (s a)).1, a) = g' i (s a) :=
      Prod.ext rfl (congrArg Prod.snd hi).symm
    rw [he]
    exact congrArg Prod.fst hi
  · have hd : (fun θ => (g₀ (s θ)).1) = d := by
      funext φ
      rw [← hFs]
      have h := (hl.filter_mono (nhds_le_nhdsSet (mem_range_self φ))).self_of_nhds
      exact congrArg Prod.fst h
    rw [← hd]
    exact (hs.cdAt.tendsMCAt.andThen (hg _ (hsK θ))).fst

end

/-! ## Working on the strip and its halo -/

variable {q' : Hy cyl}

abbrev pad : cyl → V 4 := W.param D
abbrev pad' : Hy (cyl → V 4) := W'.param D

omit [Light] [Cap] in section

lemma intoD (hq : q ∈ W.dom box) : q ∈ W.dom D := Wall.dom_mono polished.sub hq

lemma mark_pad (hq : q ∈ W.dom box) : W.mark (pad q) = q :=
  polished.base.isParam.mark q (intoD hq)

lemma pad_box (hq : q ∈ W.dom box) : pad q ∈ W.face box := by
  obtain ⟨z, hz, rfl⟩ := hq
  rw [pad, polished.base.param_mark (Wall.face_mono polished.sub hz)]
  exact hz

lemma part_pad (hq : q ∈ W.dom box) (hp : Part q q') : Part (pad q) (pad' q') :=
  (polished.param q hq).tendsto_apply hp.tendsto

lemma domain' (hq : q ∈ W.dom box) (hp : Part q q') : Ev (q' ∈ W'.dom D) := by
  obtain ⟨O, ho, hs, he⟩ := polished.domain
  filter_upwards [hp.mem (ho.mem_nhds (hs hq)), he] with i h he using he h

lemma pad_base : Ev (∀ θ, pad' (shoe.base θ, θ) 0 = 0) := by
  filter_upwards [pane', polished.edge] with i hw he θ
  obtain ⟨φ, hφ⟩ := (mark_base (q := (shoe.base θ, θ))).mpr rfl
  have hf := rim_face hw.toBasic hw.tube φ (polished.sub (rim_box φ).1)
  have hm := (congrFun he φ).trans (valid.mark φ)
  rw [← hφ, ← hm]
  exact congrFun (hw.param_mark hf) 0 |>.trans (tx_zero ..)

lemma rising_time [PaneAPI] (hq : q ∈ W.dom box) (hp : Part q q') :
    Ev (Rising (fun p => pad' p 0) q') := by
  filter_upwards [domain' hq hp, pane'] with i hq hw
  have hx := (hw.isParam.maps hq).1
  have ht := hw.temporal _ hx
  have hg := hw.good hx
  exact rising hw.toGood hq ht.cdAt fun z hz => ht.pos z (hg.causal_of_time hz) (hg.ne_zero hz)

lemma pad_time [PaneAPI] (hq : q ∈ W.dom box) (hp : Part q q') :
    Ev (0 ≤ pad' q' 0 ↔ shoe.base q'.2 ≤ q'.1) := by
  have ha := hp.snd.map continuous_base.continuousAt
  rcases (mark_strip.mp hq).1.lt_or_eq with hs | he
  · have ht : 0 < pad q 0 := lt_of_le_of_ne' (box_slab (pad_box hq).1).2
      (mt (base_iff (pad_box hq) (mark_pad hq)).mpr hs.ne')
    filter_upwards [(Part.const _).lt (part_pad hq hp).timePart ht, ha.lt hp.fst hs]
      with i ht ha using iff_of_true ht.le ha.le
  · have h := sign_rising hp (ha.eq he) (F := fun p => pad' p 0)
      (pad_base.mono fun h => h _) (fun _ => rising_time hq)
    exact h.mono fun h => not_lt.symm.trans (h.1.not.trans not_lt)

end

open Light

omit [Light] [Cap] in
lemma pad_lid (hq : q ∈ W.dom box) : q.1 = roof.deadline q.2 ↔ pad q ∈ lid :=
  end_iff (pad_box hq) (mark_pad hq)

lemma rising_cap [PaneAPI] (hq : q ∈ W.dom box) (hf : pad q ∈ lid) (hp : Part q q') :
    Ev (Rising (u ∘ pad') q') := by
  filter_upwards [domain' hq hp, pane', (optics hf).cd_optical (part_pad hq hp)]
    with i hq hw ho
  obtain ⟨hc, ho⟩ := ho.self_of_nhds
  have hx := (hw.isParam.maps hq).1
  have hf := (frame_pane hw hx).self_of_nhds
  refine rising hw.toGood hq (scalar_cd.mpr (hc.of_le one_le_two)) fun z hz => ?_
  rw [scalar_jac]
  exact hf.pos ho hz

/-- The new deadline, read as a graph. -/
class Bell where
  due : Hy (sph 2 → ℝ)
  zero : Ev (∀ θ, u (pad' (due θ, θ)) = 0)
  near (θ) : TendsMCAt (sph 2) line r uf (vary due) roof.deadline θ

lemma bell : Nonempty Bell := by
  have hq (θ) : (roof.deadline θ, θ) ∈ W.dom box :=
    mark_strip.mpr ⟨(cap_gap θ).le, le_rfl⟩
  have hx (θ) : pad (roof.deadline θ, θ) ∈ lid := (pad_lid (hq θ)).mp rfl
  have hz (θ) : (beam ∘ pad) (roof.deadline θ, θ) = 0 := beam_zero (hx θ)
  have ht (θ) : TendsMCAt (flat 4) line r uf (vary u) beam (pad (roof.deadline θ, θ)) :=
    (tendsMCAt_iff_tendsCAt (flat 4) line).mpr (optics (hx θ)).tends
  have hr (θ) : Rising (beam ∘ pad) (roof.deadline θ, θ) := by
    refine rising polished.base.toGood (intoD (hq θ)) ((ht θ).cdAt.of_le one_le_r)
      fun z hz => ?_
    rw [scalar_jac]
    exact (frame_box (lid_box (hx θ))).pos (optical_beam (hx θ)) hz
  obtain ⟨e, he, he'⟩ := zero_graph valid.deadline_cd.continuous hz hr
    (f' := u ∘ pad') one_le_r (fun θ =>
      ((polished.param _ (hq θ)).of_le (le_trans le_self_add rk)).andThen (ht θ))
  exact ⟨⟨e, he, he'⟩⟩

open Bell
variable [Bell]

lemma part_due {θ : sph 2} {a : Hy (sph 2)} (hp : Part θ a) :
    Part (roof.deadline θ) (due a) := (Bell.near θ).tendsto_apply hp.tendsto

lemma gap_due : Ev (∀ θ, shoe.base θ < due θ) := by
  refine ev_forall.mpr fun a => ?_
  obtain ⟨θ, hp⟩ := part_sphere a
  exact (hp.map continuous_base.continuousAt).lt (part_due hp) (cap_gap θ)

lemma cd_due : Ev (Cd (sph 2) line r due) := by
  refine ev_forall.mpr fun a => ?_
  obtain ⟨θ, hp⟩ := part_sphere a
  exact (tendsto_id.prodMk hp.tendsto).eventually
    ((Bell.near θ).eventually_cdAt (sph.reg 2 r) reg_line r_inf.ne)

lemma pad_cap [PaneAPI] (hq : q ∈ W.dom box) (hp : Part q q')
    (hs : Ev (pad' q' ∈ slab)) :
    Ev ((u (pad' q') < 0 ↔ q'.1 < due q'.2) ∧ (u (pad' q') = 0 ↔ q'.1 = due q'.2)) := by
  have ht := part_due hp.snd
  rcases (mark_strip.mp hq).2.lt_or_eq with h | h
  · have hu := dimmed (pad_box hq).1 (mt (pad_lid hq).mpr h.ne) _ (part_pad hq hp) hs
    filter_upwards [hp.fst.lt ht h, hu, pos_δ] with i h hu hd
    have hu := hu.trans_lt (neg_neg_of_pos hd)
    exact ⟨iff_of_true hu h, iff_of_false hu.ne h.ne⟩
  · exact sign_rising hp (ht.eq h.symm) (F := u ∘ pad') (Bell.zero.mono fun hz => hz _)
      (fun _ => rising_cap hq ((pad_lid hq).mp h))

variable [PaneAPI]

lemma forward : Ev (∀ y ∈ W'.face box',
    let q := W'.mark y
    shoe.base q.2 ≤ q.1 ∧ (u y < 0 ↔ q.1 < due q.2) ∧ (u y = 0 ↔ q.1 = due q.2)) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, hxy⟩ := part_box' hy.left
  have hx' : x ∈ W.face box := ⟨hx, closed_face hx hxy hy.right⟩
  have hq : W.mark x ∈ W.dom box := ⟨_, hx', rfl⟩
  have hf : Ev (y ∈ W'.face D) := by
    filter_upwards [sub', hy] with i hs hy using Wall.face_mono hs hy
  have hp : Part (W.mark x) (W'.mark y) := polished.mark hx' hxy hf
  have he : Ev (pad' (W'.mark y) = y) := by
    filter_upwards [pane', hf] with i hw hf using hw.param_mark hf
  have hs : Ev (pad' (W'.mark y) ∈ slab) := by
    filter_upwards [he, hy] with i he hy
    rw [he]
    exact hy.1.1.2
  filter_upwards [pad_time hq hp, pad_cap hq hp hs, hs, he] with i ht hcap hs he
  rw [he] at hcap
  exact ⟨ht.mp hs.2, hcap⟩

omit [PaneAPI] in
lemma part_strip (h : Ev (q'.1 ∈ Icc (shoe.base q'.2) (due q'.2))) :
    ∃ q ∈ W.dom box, Part q q' := by
  obtain ⟨θ, hp⟩ := part_sphere q'.2
  have ha := hp.map continuous_base.continuousAt
  have hb := part_due hp
  obtain ⟨a, h₁⟩ := exists_lt (shoe.base θ)
  obtain ⟨b, h₂⟩ := exists_gt (roof.deadline θ)
  have hi : Ev (q'.1 ∈ Icc a b) := by
    filter_upwards [(Part.const _).lt ha h₁, h, hb.lt (Part.const _) h₂] with i h₁ h h₂
    exact ⟨h₁.le.trans h.1, h.2.trans h₂.le⟩
  obtain ⟨s, -, hs⟩ := part_compact isCompact_Icc hi
  exact ⟨(s, θ), mark_strip.mpr ⟨ha.le hs h.left, hs.le hb h.right⟩, hs.prod hp⟩

lemma backward : Ev (∀ q : cyl, q.1 ∈ Icc (shoe.base q.2) (due q.2) → q ∈ W'.dom box') := by
  refine ev_forall.mpr fun q' => ev_imp.mpr fun h => ?_
  obtain ⟨q, hq, hp⟩ := part_strip h
  have hd := domain' hq hp
  have hs : Ev (pad' q' ∈ slab) := by
    filter_upwards [pad_time hq hp, pane', hd, h] with i ht hw hd h
    exact ⟨hw.tube.subset (hw.isParam.maps hd).1, ht.mpr h.1⟩
  have hu : Ev (u (pad' q') ≤ δ) := by
    filter_upwards [pad_cap hq hp hs, h, pos_δ] with i hc h hδ
    refine le_trans ?_ hδ.le
    rcases h.2.lt_or_eq with h | h
    · exact (hc.1.mpr h).le
    · exact (hc.2.mpr h).le
  have hy := in_box' (pad_box hq).1 (part_pad hq hp) hs hu
  filter_upwards [pane', hd, hy] with i hw hd hy
  exact ⟨_, ⟨hy, (hw.isParam.maps hd).2⟩, hw.isParam.mark _ hd⟩

lemma strip : Strip due := by
  filter_upwards [gap_due, forward, backward] with i hg hf hb
  refine ⟨?_, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hf y hy).1
  · rintro _ ⟨y, ⟨⟨hy, hu⟩, hΩ⟩, rfl⟩
    obtain ⟨ha, he, -⟩ := hf y ⟨hy, hΩ⟩
    exact ⟨ha, he.mp hu⟩
  · intro q h
    obtain ⟨y, hy, rfl⟩ := hb q ⟨h.1, h.2.le⟩
    exact ⟨y, ⟨⟨hy.1, (hf y hy).2.1.mpr h.2⟩, hy.2⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨hy, hu⟩, hΩ⟩, rfl⟩
    exact (hf y ⟨hy, hΩ⟩).2.2.mp hu
  · intro q h
    change q.1 = due q.2 at h
    obtain ⟨y, hy, rfl⟩ := hb q ⟨(hg _).le.trans h.ge, h.le⟩
    exact ⟨y, ⟨⟨hy.1, (hf y hy).2.2.mpr h⟩, hy.2⟩, rfl⟩

end

open Sweep Bell Ultra

/-! ## Conclusion -/

public theorem polishAPI [PaneAPI] [Eikonal.API] [Lor.LimitAPI] : API where
  prep := by
    intro j q hj hq f hf c hc R d hR
    let _ : Guide := ⟨j, hj, q, hq, c, hc, f, hf, R, d, hR⟩
    exact ready
  upper := by
    intro r k j q hr hk hj hq f hf c hc R d hR c' hc' ht ℓ W' D hp
    let _ : Guide := ⟨j, by omega, q, hq, c, hc, f, hf, R, d, hR⟩
    have hrk : (r : ℕ∞ω) + 1 ≤ k := by exact_mod_cast (show r + 1 ≤ k by omega)
    let _ : Mist := ⟨r, hr, hj, c', hc', ht, W',
      fun hx => (hp.metric _ (lid_box hx)).of_le hrk,
      fun hx => (hp.omega _ (lid_box hx)).of_le hrk, fun hx => by
        obtain ⟨_, hs, hw, hw'⟩ := hp.regular
        filter_upwards [tendsto_fst.eventually hw',
          tendsto_snd.eventually (hw.isOpen.mem_nhds (hs (lid_box hx)))] with p hw' hp
        exact (hw'.good _ hp).isSymm⟩
    let _ : Coat := ⟨k, hk, D, ℓ, hp⟩
    obtain ⟨_⟩ := light
    obtain ⟨_⟩ := cap_exists
    obtain ⟨_⟩ := bell
    refine ⟨capBox, due, ?_, Bell.near⟩
    filter_upwards [upper_of_strip strip, cd_due, gap_due] with i hu hc hg
      using ⟨hu, rfl, rfl, hc, hg⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Polish.polishAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Polish
