module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# The bare setup (Ha2–3)

Preparation of the gauge targets and damping coefficients for a periodic
reference field, before adding sensor channels. This file supplies `BareAPI`.

* `Calibration`: choose a settings recipe indexed by amplification r,
  on one chamber. Timelike damping field before amplification: here
  simply use a multiple of the slice normal. Set the target so C = 0.
  Extend the field of settings off the chamber as a time-periodic field;
  one can do this by cutoff in the *inputs* (first jet) because of
  compactness (`Loop.extend`).
* `Transport`, `Glue` (for a pair): pulling back settings preserves
  calibration and future, even at the closed rim. Use here the chart
  matching of physical metric jets (to first order), with outflow to
  align future by the common radial covector. Blend the west settings
  and the transported east settings, then on a collar use their
  transport in the east chart, switching back to the east settings
  further in (they already agree there on the collar, since that was
  the transport used in the first blend with weight one). Use cutoff
  support in the belt for both transports since determinant loss
  elsewhere would endanger smoothness. This guarantees compatibility
  even a little beyond the overlap needed for calibration.
* `Damping`: for all sufficiently large amplification, simultaneously
  in the two charts, use `eventually_damped` to secure the damping
  certificate.
* Finish by spatial periodization and translation to scenes.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Branching.EAlg SmoothBranching.EAlg EAlg.Reduced Set SmoothBranching.World SmoothBranching.Cyl
open SmoothBranching.PDE.Ein (Settings gaugeBase)
open Matrix Branching.WJ SmoothBranching.WJ Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Z" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "Y" => V 3
local notation "Recipe" => (ℝ → Z → Settings)

namespace Bare
open SmoothBranching.Extensions

variable {k : ℕ} {P r : ℝ} {K : Set Y} {z : Z}

section Period

theorem tx_period (t P : ℝ) (x : Y) :
    tx (t + P) x = tx t x + tx P 0 := by rw [← tx_add, add_zero]

theorem image_compact {E : Type*} [TopologicalSpace E] {f : Z → E}
    (hp : 0 < P) (hK : IsCompact K) (hf : ContinuousOn f (sp ⁻¹' K))
    (hf' : Function.Periodic f (tx P 0)) :
    IsCompact (f '' (sp ⁻¹' K)) := by
  let T := txCLE 3 '' (Icc 0 (0 + P) ×ˢ K)
  have hs : T ⊆ sp ⁻¹' K := by
    rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    change sp (tx t x) ∈ K
    rw [sp_tx]; exact hx.2
  have he : f '' (sp ⁻¹' K) = f '' T := by
    refine Subset.antisymm ?_ (image_mono hs)
    rintro _ ⟨z, hz, rfl⟩
    have h : Function.Periodic (fun t => f (tx t (sp z))) P :=
      fun t => by dsimp only; rw [tx_period, hf']
    obtain ⟨t, ht, e⟩ := (h.image_Icc hp 0).ge
      (show f z ∈ range (fun t => f (tx t (sp z))) from ⟨z 0, congrArg f (tx_sp _)⟩)
    exact ⟨tx t (sp z), ⟨(t, sp z), ⟨ht, hz⟩, rfl⟩, e⟩
  rw [he]
  exact ((isCompact_Icc.prod hK).image (txCLE 3).continuous).image_of_continuousOn (hf.mono hs)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Loop (k : ℕ) (P : ℝ) (f : Z → E) : Prop where
  cd : ContDiff ℝ k f
  per : Function.Periodic f (tx P 0)

variable {f : Z → E}

theorem Loop.lower (hf : Loop k P f) {l : ℕ} (h : l ≤ k) : Loop l P f :=
  ⟨hf.cd.of_le (by exact_mod_cast h), hf.per⟩

theorem Loop.prodMk (hf : Loop k P f) {g : Z → F} (hg : Loop k P g) :
    Loop k P (fun z => (f z, g z)) :=
  ⟨hf.cd.prodMk hg.cd, fun z => Prod.ext (hf.per z) (hg.per z)⟩

theorem pd_per (hf : Function.Periodic f (tx P 0)) (i) :
    Function.Periodic (pd i f) (tx P 0) := by
  intro z
  rw [pd, ← fderiv_comp_add_right, funext hf]
  rfl

theorem Loop.jet (hf : Loop (k+1) P f) : Loop k P (j1 f) :=
  ⟨contDiff_iff_contDiffAt.mpr fun _ => j1_cd hf.cd.contDiffAt (by simp),
    fun z => Prod.ext (hf.per z) (funext fun i => pd_per hf.per i z)⟩

theorem nat_lt (k : ℕ) : (k : ℕ∞ω) < ∞ := by exact_mod_cast ENat.natCast_lt_top k

theorem Loop.extend [FiniteDimensional ℝ E] (hf : Loop k P f) (hp : 0 < P) (hK : IsCompact K)
    (g : E → F) (hg : ∀ z, sp z ∈ K → ContDiffAt ℝ k g (f z)) :
    ∃ h, Loop k P h ∧ ∀ z, sp z ∈ K → h z = g (f z) := by
  have hc := image_compact hp hK hf.cd.continuous.continuousOn hf.per
  let s := {x | ContDiffAt ℝ k g x}
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ (hx : ContDiffAt ℝ k g _) =>
    hx.eventually (nat_lt k).ne
  have hs : f '' (sp ⁻¹' K) ⊆ s := image_subset_iff.mpr fun z hz => hg z hz
  obtain ⟨χ, hχ, _, h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed hc.isClosed ho.isClosed_compl
    (disjoint_compl_right.mono_left hs)
  have hm : ContDiff ℝ k (fun x => χ x • g x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ s
    · exact ((hχ.of_le (nat_lt k).le).contDiffAt).smul hx
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul]
  refine ⟨_, ⟨hm.comp hf.cd, hf.per.comp _⟩, fun z hz => ?_⟩
  have he := (h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem f hz))).self_of_nhds
  rw [Function.comp_apply, he, one_smul]

end Period

structure Block (k : ℕ) (P : ℝ) (u : Ground G) (K : Set Y) : Prop where
  pos : 0 < P
  compact : IsCompact K
  radius : ∀ x ∈ K, rad x ≤ 1/4
  loop : Loop (k+2) P u.uncurry
  good : ∀ z, sp z ∈ K → Reduced.Good (u.uncurry z)

variable {u v : Ground G} {c c' : Ch}

theorem to_block (hp : 0 < P) (hc : IsCompact K) (hr : ∀ x ∈ K, rad x ≤ 1/4)
    (hu : Profile (k+2) u) (pu : Function.Periodic u P)
    (gu : ∀ t x, x ∈ K → Reduced.Good (u t x)) : Block k P u K := by
  refine ⟨hp, hc, hr, ⟨?_, Mantle.uncurry_shift pu⟩, fun _ hz => gu _ _ hz⟩
  simpa using hu.cd

theorem Block.cd (hu : Block k P u K) : ContDiffAt ℝ 1 u.uncurry z := by
  simpa using (hu.loop.lower (l := 1) (by omega)).cd.contDiffAt (x := z)

section Calibration

def stub (c : Ch) (s : Settings) : Param :=
  ((s, 0), (Pi.single 0 (2 * c.sgn), 0), 0)

def principal (c : Ch) (j : Jet1 G) : Z := H (stub c 0, j)

def charge (c : Ch) (j : Jet1 G) (s : Settings) : Z := C (stub c s, j)

theorem charge_eq (c : Ch) (j : Jet1 G) (s : Settings) :
    charge c j s = principal c j + gaugeBase s (mat (body j.1)) := rfl

structure Ready (c : Ch) (j : Jet1 G) (s : ℝ → Settings) : Prop where
  zero : ∀ r, charge c j (s r) = 0
  scales : ∀ r : ℝ, (s r).2 = (r • (s 1).2.1, (s 1).2.2)
  time : (Cone.ofSlice (mat (body j.1))).time (s 1).2.1

structure Prepared (k : ℕ) (P : ℝ) (u : Ground G) (K : Set Y) (c : Ch)
    (s : Recipe) : Prop where
  loop : ∀ r, Loop (k+1) P (s r)
  ready : ∀ z, sp z ∈ K → Ready c (j1 u.uncurry z) (fun r => s r z)

def normal (j : Jet1 G) (r : ℝ) : Z :=
  r • (-(invG j.1 *ᵥ Pi.single 0 1))

def seed (c : Ch) (j : Jet1 G) (r : ℝ) : Settings :=
  (-charge c j (0, normal j r, 0), normal j r, 0)

theorem seed_ready (c : Ch) {j : Jet1 G} (h : Reduced.Good j.1) :
    Ready c j (seed c j) := by
  refine ⟨fun r => ?_, fun r => ?_, ?_⟩
  · let s : Settings := (0, normal j r, 0)
    have : seed c j r = s + PDE.Ein.target (-charge c j s) :=
      Prod.ext (zero_add _).symm (add_zero _).symm
    rw [this, charge_eq, gaugeBase_add_target, ← add_assoc, ← charge_eq, add_neg_cancel]
  · refine Prod.ext ?_ rfl
    change normal j r = r • normal j 1
    rw [normal, normal, one_smul]
  · change (Cone.ofSlice _).time (normal j 1)
    rw [normal, one_smul, mulVec_single_one]
    exact h.sliced.inv_col_time

theorem seed_cd (c : Ch) {j : Jet1 G} (h : Reduced.Good j.1) (r : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun i => seed c i r) j := by
  have hv : ContDiffAt ℝ n (fun i => normal i r) j :=
    (contDiffAt_const (c := r)).smul
      ((invG_cd contDiffAt_fst h).matrix_mulVec contDiffAt_const).neg
  have hp : ContDiffAt ℝ n (fun i => stub c (0, normal i r, 0)) j :=
    ((contDiffAt_const.prodMk (hv.prodMk contDiffAt_const)).prodMk contDiffAt_const).prodMk
      contDiffAt_const
  exact (C_cd (hp.prodMk contDiffAt_id) h).neg.prodMk (hv.prodMk contDiffAt_const)

theorem Block.exists_prepared (hu : Block k P u K) (c : Ch) :
    ∃ s, Prepared k P u K c s := by
  choose s hl he using fun r =>
    hu.loop.jet.extend hu.pos hu.compact (fun j => seed c j r)
      (fun z hz => seed_cd c (hu.good z hz) r)
  refine ⟨s, hl, fun z hz => ?_⟩
  rw [show (fun r => s r z) = seed c (j1 u.uncurry z) from funext fun r => he r z hz]
  exact seed_ready c (hu.good z hz)

theorem Ready.convex {j : Jet1 G} {s t : ℝ → Settings}
    (hs : Ready c j s) (ht : Ready c j t) (h : Reduced.Good j.1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Ready c j (fun r => a • s r + b • t r) := by
  refine ⟨fun r => ?_, fun r => ?_, h.sliced.good.convex_time hs.time ht.time ha hb hab⟩
  · rw [charge_eq, gaugeBase_add, gaugeBase_coeff, gaugeBase_coeff, ← one_smul ℝ (principal c j),
      ← hab, add_smul, add_add_add_comm, ← smul_add, ← smul_add, ← charge_eq, ← charge_eq,
      hs.zero, ht.zero, smul_zero, smul_zero, add_zero]
  · change a • (s r).2 + b • (t r).2 = _
    rw [hs.scales, ht.scales]
    refine Prod.ext ?_ rfl
    change a • (r • (s 1).2.1) + b • (r • (t 1).2.1) =
      r • (a • (s 1).2.1 + b • (t 1).2.1)
    rw [smul_add, smul_comm r a, smul_comm r b]

end Calibration

section Switch

theorem sw_cd : ContDiffAt ℝ 2 switchF z :=
  contDiff_switchF.contDiffAt.of_le (by decide)

theorem sw_det (hz : z ∈ overlap) : (jacmat switchF z).det ≠ 0 :=
  (over_eiP (belt_overlap hz)).det

theorem pull_return [ReducedAPI] (hz : OnBelt (radF (sp z))) (s) :
    pullSettings switchF (pullSettings switchI s) z = s z := by
  have e : switchI ∘ switchF =ᶠ[𝓝 z] id :=
    (eventually_beltF hz).mono fun _ => switchI_switchF
  have h : hess (switchI ∘ switchF) z = 0 :=
    funext fun _ => funext fun i => (e.pd i).pd_eq.trans
      (show pd _ (pd i id) z = 0 by rw [funext (fun x => pd_id (i := i) (x := x)), pd_const])
  rw [pullSettings_comp sw_cd (contDiff_switchI.contDiffAt.of_le (by decide))
    (over_eiP hz).det (over_ieP (by rwa [rad_switchF hz])).det,
    pullSettings, e.jacmat_eq, jacmat_id, h, e.self_of_nhds, id, pullS_one]

end Switch

section Transport

def riseI (z : Z) : ℝ := rad (sp z)
def riseF (z : Z) : ℝ := radF (sp z)

theorem height_dot (height : Z → ℝ) (z w) : grad height z ⬝ᵥ w = fderiv ℝ height z w := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

theorem height_pull (hz : z ∈ overlap) (w) :
    grad riseF z ⬝ᵥ w = grad riseI (switchF z) ⬝ᵥ (jacmat switchF z *ᵥ w) := by
  have hn : sp (switchF z) ≠ 0 := by
    intro h
    have h0 := (switchF_overlap hz).1
    rw [h, rad_zero] at h0
    norm_num at h0
  have hd : ContDiffAt ℝ 1 riseI (switchF z) :=
    (contDiffAt_rad hn).comp _ contDiff_sp.contDiffAt
  have he : riseI ∘ switchF =ᶠ[𝓝 z] riseF :=
    (eventually_beltF (belt_overlap hz)).mono fun _ => rad_switchF
  rw [height_dot, height_dot, jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp z (hd.differentiableAt one_ne_zero) (sw_cd.differentiableAt (by decide)),
    he.fderiv_eq]

def metric (c : Ch) (u : Ground G) (z : Z) : M := mat (gland c u z)

structure Gate (u : Ground G) (D : Set Z) (height : Z → ℝ) : Prop where
  cd : ∀ z, ContDiffAt ℝ 1 u.uncurry z
  good : ∀ z ∈ D, Reduced.Good (u.uncurry z)
  outflow : ∀ z ∈ D, (Cone.ofSlice (met u z)).temporal (grad height z)

variable {D : Set Z} {height : Z → ℝ}

theorem Gate.metricAt (hu : Gate u D height) (hz : z ∈ D) :
    Coord.IsMetricAt 1 (metric c u) z :=
  mat_isMetricAt (gland_cd _ (hu.cd z)) (gland_det _ (hu.good z hz))

theorem Gate.sliced (hu : Gate u D height) (hz : z ∈ D) : Sliced (metric c u z) :=
  (gland_sliced _).mpr (hu.good z hz)

theorem Gate.time_iff (hu : Gate u D height) (c : Ch) (hz : z ∈ D) (w) :
    (Cone.ofSlice (mat (body (u.uncurry z)))).time w ↔
      bil (metric c u z) w w < 0 ∧ 0 < grad height z ⬝ᵥ w := by
  have ht : (Cone.ofSlice (metric c u z)).temporal (grad height z) := by
    rw [metric, mat_gland, Cone.ofSlice_smul (Real.exp_pos _),
      Cone.scale_temporal _ (Real.exp_pos _)]
    exact hu.outflow z hz
  refine Iff.trans ?_ ((hu.sliced hz).good.time_iff_temporal ht)
  rw [metric, mat_gland, Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_time, decode,
    Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_time]

theorem Gate.charge [ReducedAPI] (hu : Gate u D height) (c : Ch) (hz : z ∈ D) (s : Z → Settings) :
    charge c (j1 u.uncurry z) (s z) = PDE.Ein.C s (metric c u) z :=
  C_phys (σ := seam c) rfl (grad_seam ..).symm
    ((seam_cd (n := 1) _).differentiableAt one_ne_zero)
    ((hu.cd z).differentiableAt one_ne_zero) (hu.good z hz)

structure Link (c : Ch) (u : Ground G) (c' : Ch) (v : Ground G) : Prop where
  src : Gate u westOverlap riseI
  dst : Gate v overlap riseF
  eq : EqOn (metric c' v) (Coord.pullback switchF (metric c u)) overlap

theorem C_jet {f g : Z → M} (s) (he : j1 f z = j1 g z) :
    PDE.Ein.C s f z = PDE.Ein.C s g z := by
  have e : f z = g z := congrArg Prod.fst he
  have d : grad f z = grad g z := congrArg Prod.snd he
  unfold PDE.Ein.C
  rw [e, d]

theorem Link.charge_pull [ReducedAPI] (h : Link c u c' v) (hz : z ∈ overlap) (s : Z → Settings) :
    charge c' (j1 v.uncurry z) (pullSettings switchF s z) =
      (jacmat switchF z)ᵀ *ᵥ charge c (j1 u.uncurry (switchF z)) (s (switchF z)) := by
  have hs := switchF_overlap hz
  have hm := h.src.metricAt (c := c) hs
  have hj : ContDiffAt ℝ 1 (jacmat switchF) z := sw_cd.jacmat (by decide)
  have hc : ContDiffAt ℝ 1 (Coord.pullback switchF (metric c u)) z :=
    (hj.matrix_transpose.matrix_mul (hm.contDiffAt.comp z (sw_cd.of_le (by decide)))).matrix_mul hj
  exact (h.dst.charge c' hz (pullSettings switchF s)).trans <|
    (C_jet (pullSettings switchF s)
      (j1_closure (h.dst.metricAt hz).contDiffAt hc (closure_overlap hz) h.eq)).trans <|
      (C_pull sw_cd (sw_det hz) hm s).trans <| congrArg _ (h.src.charge c hs s).symm

theorem Link.time_pull (h : Link c u c' v) (hz : z ∈ overlap) (w) :
    (Cone.ofSlice (mat (body (v.uncurry z)))).time
      (√|(jacmat switchF z).det| • ((jacmat switchF z)⁻¹ *ᵥ w)) ↔
    (Cone.ofSlice (mat (body (u.uncurry (switchF z))))).time w := by
  rw [(h.dst.good z hz).sliced.good.time_smul_iff
      (Real.sqrt_pos.mpr (abs_pos.mpr (sw_det hz))),
    h.dst.time_iff c' hz, height_pull hz, h.eq hz, Coord.pullback, bil_pull,
    mv_inv (sw_det hz), h.src.time_iff c (switchF_overlap hz)]

theorem Link.transfer [ReducedAPI] (h : Link c u c' v) (hz : z ∈ overlap) {s : Recipe}
    (hs : Ready c (j1 u.uncurry (switchF z)) (fun r => s r (switchF z))) :
    Ready c' (j1 v.uncurry z) (fun r => pullSettings switchF (s r) z) := by
  refine ⟨fun r => ?_, fun r => ?_, (h.time_pull hz _).mpr hs.time⟩
  · rw [h.charge_pull hz, hs.zero, mulVec_zero]
  · dsimp only [pullSettings, pullS]
    rw [hs.scales, Prod.fst, Prod.snd, mulVec_smul, smul_comm _ r]

theorem Link.transfer_back [ReducedAPI] (h : Link c u c' v) (hz : z ∈ westOverlap)
    {s : Recipe} (hs : Ready c' (j1 v.uncurry (switchI z)) (fun r => s r (switchI z))) :
    Ready c (j1 u.uncurry z) (fun r => pullSettings switchI (s r) z) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ overlap, z = switchF x :=
    ⟨_, switchI_overlap hz, (switchF_switchI (belt_westOverlap hz)).symm⟩
  have hs' := hs
  rw [switchI_switchF (belt_overlap hx)] at hs'
  refine ⟨fun r => ?_, fun r => ?_, (h.time_pull hx _).mp ?_⟩
  · have he := h.charge_pull hx (pullSettings switchI (s r))
    rw [pull_return (belt_overlap hx), hs'.zero] at he
    have hd : (jacmat switchF x)ᵀ.det ≠ 0 := by rw [det_transpose]; exact sw_det hx
    refine (inv_mv hd _).symm.trans ?_
    rw [← he, mulVec_zero]
  · dsimp only [pullSettings, pullS]
    rw [hs.scales, Prod.fst, Prod.snd, mulVec_smul, smul_comm _ r]
  · change (Cone.ofSlice _).time (pullSettings switchF (pullSettings switchI (s 1)) x).2.1
    rw [pull_return (belt_overlap hx)]
    exact hs'.time

end Transport

section Glue

def blend (w : Y → ℝ) (f : Z → Z) (s t : Recipe) : Recipe := fun r z =>
  (1 - w (sp z)) • s r z + w (sp z) • pullSettings f (t r) z

variable {w : Y → ℝ} {f : Z → Z} {s t : Recipe}

theorem blend_left (hw : w (sp z) = 0) : blend w f s t r z = s r z := by
  rw [blend, hw, sub_zero, one_smul, zero_smul, add_zero]

theorem blend_right (hw : w (sp z) = 1) :
    blend w f s t r z = pullSettings f (t r) z := by
  rw [blend, hw, sub_self, zero_smul, zero_add, one_smul]

structure Weight (w : Y → ℝ) (a b : Set Y) : Prop where
  cd : ContDiff ℝ ∞ w
  bounds : ∀ x, w x ∈ Icc 0 1
  one : ∀ {x}, x ∈ a → w x = 1
  off : ∀ {x}, x ∉ b → ∀ᶠ y in 𝓝 x, w y = 0

variable {a b : Set Y}

theorem exists_weight (ha : IsClosed a) (hb : IsOpen b) (hab : a ⊆ b) :
    ∃ w, Weight w a b := by
  obtain ⟨w, hc, hb', h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed ha hb.isClosed_compl
    (disjoint_compl_right.mono_left hab)
  exact ⟨w, hc, hb', fun hx =>
    (h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds,
    fun hx => h0.filter_mono (nhds_le_nhdsSet hx)⟩

theorem Weight.blend_loop (hw : Weight w a b)
    (cf : ContDiff ℝ ∞ f) (sf : ∀ z, f (z + tx P 0) = f z - tx P 0)
    (df : ∀ z, sp z ∈ b → (jacmat f z).det ≠ 0)
    (hs : Loop k P (s r)) (ht : Loop k P (t r)) : Loop k P (blend w f s t r) where
  cd := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : sp z ∈ b
    · have cw : ContDiffAt ℝ k (fun z => w (sp z)) z :=
        (hw.cd.comp contDiff_sp).contDiffAt.of_le (nat_lt k).le
      exact ((contDiffAt_const.sub cw).smul hs.cd.contDiffAt).add (cw.smul (pullS_cd
        ((cf.contDiffAt.jacmat (by decide : ∞ + 1 ≤ ∞)).of_le (nat_lt k).le)
        ((hess_cd cf.contDiffAt (by decide : ∞ + 2 ≤ ∞)).of_le (nat_lt k).le)
        (ht.cd.contDiffAt.comp z (cf.contDiffAt.of_le (nat_lt k).le)) (df z hz)))
    · apply hs.cd.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_sp.continuousAt.eventually (hw.off hz)] with y hy
      exact blend_left hy
  per z := by
    have d i : Function.Periodic (pd i f) (tx P 0) := by
      intro y
      unfold pd
      rw [← fderiv_comp_add_right, funext sf, fderiv_sub_const]
    have e : jacmat f (z + tx P 0) = jacmat f z :=
      Matrix.ext fun _ i => congrFun (d i z) _
    have h : hess f (z + tx P 0) = hess f z :=
      funext fun i => funext fun j => pd_per (d j) i z
    rw [blend, blend, sp_add, sp_tx, add_zero, hs.per,
      pullSettings, pullSettings, e, h, sf, ht.per.sub_eq]

def Paired (s t : Recipe) : Prop :=
  ∀ (r : ℝ) (z : Z), radF (sp z) ∈ Icc 0.122 0.134 → t r z = pullSettings switchF (s r) z

theorem pair_recipe [ReducedAPI] (hu : Block k P u ki) (hv : Block k P v (ke r))
    (hr : 0.133 ≤ r) (h : Link .i u .e v) :
    ∃ s t, Prepared k P u ki .i s ∧ Prepared k P v (ke r) .e t ∧ Paired s t := by
  obtain ⟨s, hs⟩ := hu.exists_prepared .i
  obtain ⟨t, ht⟩ := hv.exists_prepared .e
  obtain ⟨w, hw⟩ : ∃ w, Weight w (rad ⁻¹' Icc 0.133 0.136) (rad ⁻¹' Ioo 0.123 0.141) :=
    exists_weight (isClosed_Icc.preimage continuous_rad) (isOpen_Ioo.preimage continuous_rad)
      (preimage_mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  obtain ⟨q, hq⟩ : ∃ q, Weight q (radF ⁻¹' Icc 0.122 0.134) (radF ⁻¹' Ioo 0.111 0.136) :=
    exists_weight (isClosed_Icc.preimage continuous_radF) (isOpen_Ioo.preimage continuous_radF)
      (preimage_mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  let S := blend w switchI s t
  let T := blend q switchF t S
  have pair : Paired S T := fun _ _ hz => blend_right (hq.one hz)
  have hi : Prepared k P u ki .i S := by
    refine ⟨fun a => hw.blend_loop contDiff_switchI (switchI_add (sp_tx _ _))
      (fun z hz => (over_ieP ⟨lt_trans (by norm_num) hz.1, hz.2⟩).det)
      (hs.loop a) (ht.loop a), fun z hz => ?_⟩
    have hl := hs.ready z hz
    rcases le_total (rad (sp z)) 0.123 with hm | hm
    · have hw0 : w (sp z) = 0 := (hw.off fun hc => hm.not_gt hc.1).self_of_nhds
      rwa [show (fun a => S a z) = fun a => s a z from funext fun _ => blend_left hw0]
    · have ho : z ∈ westOverlap := ⟨hm, hz⟩
      have he := ke_overlap hr (switchI_overlap ho)
      exact hl.convex (h.transfer_back ho (ht.ready _ he)) (hu.good z hz)
        (sub_nonneg.mpr (hw.bounds _).2) (hw.bounds _).1 (sub_add_cancel ..)
  refine ⟨S, T, hi, ⟨fun a => hq.blend_loop contDiff_switchF (switchF_add (sp_tx _ _))
    (fun z hz => (over_eiP ⟨hz.1, lt_trans hz.2 (by norm_num)⟩).det)
    (ht.loop a) (hi.loop a), fun z hz => ?_⟩, pair⟩
  rcases le_total (radF (sp z)) 0.133 with hm | hm
  · have ho : z ∈ overlap := ⟨hz.1, hm⟩
    have hp : radF (sp z) ∈ Icc 0.122 0.134 :=
      Icc_subset_Icc (by norm_num) (by norm_num) ho
    rw [funext (fun a => pair a z hp)]
    exact h.transfer ho (hi.ready _ (switchF_overlap ho).2)
  · suffices (fun a => T a z) = fun a => t a z by rw [this]; exact ht.ready z hz
    funext a
    rcases le_total 0.136 (radF (sp z)) with hm' | hm'
    · exact blend_left (hq.off fun hc => hm'.not_gt hc.2).self_of_nhds
    · have hb : OnBelt (radF (sp z)) :=
        ⟨lt_of_lt_of_le (by norm_num) hm, lt_of_le_of_lt hm' (by norm_num)⟩
      have hw1 : w (sp (switchF z)) = 1 :=
        hw.one (by rw [mem_preimage, rad_switchF hb]; exact ⟨hm, hm'⟩)
      have e : pullSettings switchF (S a) z = t a z := by
        rw [pullSettings, show S a (switchF z) = _ from blend_right hw1]
        exact pull_return hb _
      unfold T
      rw [blend, e, ← add_smul, sub_add_cancel, one_smul]

end Glue

section Damping

variable {s : Recipe} {e : Z → Energies}

def pack (u : Ground G) (c : Ch) (s : Recipe) (e : Z → Energies) (z : Z) :
    Settings × G × Z × (Ix → Energies) :=
  (s 1 z, body (u.uncurry z), principal c (j1 u.uncurry z), (j1 e z).2)

theorem pack_compact (hu : Block k P u K) (hs : Prepared k P u K c s) (he : Loop 1 P e) :
    IsCompact (pack u c s e '' (sp ⁻¹' K)) := by
  refine image_compact hu.pos hu.compact (fun z hz => ?_) (fun z => ?_)
  · exact ((hs.loop 1).cd.continuous.continuousAt.prodMk
      ((body_cd hu.cd).continuousAt.prodMk
       ((H_cd ((contDiffAt_const (c := stub c 0)).prodMk hu.loop.jet.cd.contDiffAt)
         (hu.good z hz)).continuousAt.prodMk
        he.jet.cd.continuous.continuousAt.snd))).continuousWithinAt
  · unfold pack
    rw [(hs.loop 1).per, hu.loop.per, hu.loop.jet.per, he.jet.per]

theorem energy (hu : Block k P u K) (hs : Prepared k P u K c s) :
    ∃ e, Loop 1 P e ∧ ∀ z, sp z ∈ K → e z = flipped (body (u.uncurry z)) (s 1 z).2.1 := by
  have hl := (hu.loop.lower (l := 1) (by omega)).prodMk ((hs.loop 1).lower (by omega))
  exact hl.extend hu.pos hu.compact (fun w => flipped (body w.1) w.2.2.1)
    (fun z hz => flipped_cd (body_cd contDiffAt_fst) contDiffAt_snd.snd.fst
      (hu.good z hz).det_ne (hs.ready z hz).time.1.ne)

theorem Prepared.damp (hs : Prepared k P u K c s) (hu : Block k P u K) :
    ∀ᶠ r in atTop, ∃ e, Loop 1 P e ∧
      ∀ z, sp z ∈ K → Damped (s r z) (body (u.uncurry z)) 0 (j1 e z) := by
  obtain ⟨e, he, hf⟩ := energy hu hs
  have hv := eventually_damped (pack_compact hu hs he) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hu.good z hz, (hs.ready z hz).time⟩)
  filter_upwards [hv] with r hr
  refine ⟨e, he, fun z hz => ?_⟩
  have hh := hs.ready z hz
  have hj : j1 e z = (flipped (body (u.uncurry z)) (s 1 z).2.1, (j1 e z).2) :=
    Prod.ext (hf z hz) rfl
  rw [hj]
  apply hr (mem_image_of_mem (pack u c s e) hz) (hh.scales r)
  rw [← hh.zero r, charge_eq]
  exact add_sub_cancel_right ..

end Damping

section Tile

variable {E : Type*}

def tile (f : Z → E) : Ground E :=
  fun t x => f (tx t (PDE.clipRad (1/4) (1/3) x))

theorem tile_eq (f : Z → E) (hz : rad (sp z) ≤ 1/4) : (tile f).uncurry z = f z := by
  rw [Ground.uncurry_apply, tile, PDE.clipRad_eq (by norm_num) (by norm_num) (by norm_num) hz,
    tx_sp]

theorem tile_periodic {f : Z → E} (hf : Function.Periodic f (tx P 0)) :
    Function.Periodic (tile f) P := by
  intro t
  funext x
  unfold tile
  rw [tx_period, hf]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tile_profile {f : Z → E} (hf : Loop k P f) : Profile k (tile f) where
  cd := by
    have hx : ContDiff ℝ k (PDE.clipRad (1/4) (1/3)) :=
      (PDE.contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)).of_le (nat_lt _).le
    rw [WithTop.coe_natCast]
    exact (hf.cd.comp ((txCLE 3).contDiff.comp
      ((contDiff_apply ℝ ℝ 0).prodMk (hx.comp contDiff_sp))))
  per t x m := congrArg (fun y => f (tx t y)) (PDE.isPeriodic_clipRad _ _ x m)

theorem zero_profile : Profile k (0 : Ground E) := ⟨contDiff_const, fun _ _ _ => rfl⟩

omit [NormedSpace ℝ E] in
theorem zero_footprint : footprint (0 : Ground E) = ∅ := by
  rw [footprint, show (0 : Ground E).uncurry = 0 from rfl, tsupport_zero, empty_inter]

theorem bare_right {s : Z → Settings} (hs : Loop k P s) (hp : 0 < P) :
    (Setup.bare P (tile s)).RightI k P ∧ (Setup.bare P (tile s)).RightE k P := by
  let i := Setup.bare P (tile s)
  have hc : i.Smooth k := by
    constructor
    · exact tile_profile hs
    all_goals exact fun _ => zero_profile
  have he : i.Periodic P := by
    constructor
    · exact hp
    · exact hp
    · change ↑⌊P / P⌋₊ * P = P
      simp [hp.ne']
    · exact tile_periodic hs.per
    all_goals exact fun _ _ => rfl
  have ht : ∃ pad > 0, i.Timed pad := by
    refine ⟨1, one_pos, ?_⟩
    constructor <;> first
      | exact fun _ _ _ h => (h rfl).elim
      | exact fun _ _ => ⟨rfl, rfl⟩
      | exact fun _ _ _ => rfl
  have hl : i.locus = ∅ := by
    simp [i, Setup.locus, Setup.sensors, Setup.senders, Setup.bare, zero_footprint]
  have hm {t} : i.locus ⊆ t := by rw [hl]; exact empty_subset _
  exact ⟨⟨hc, he, ht, rfl, hm⟩, ⟨hc, he, ht, hm⟩⟩

end Tile

section Stage

def run (P : ℝ) (c : Ch) (s : Z → Settings) : Scene :=
  ⟨Setup.bare P (tile s), Paint.basic c.sgn, 0⟩

theorem run_act (P c s m) : (run P c s).act m = 0 := by
  have hw (t x) : (run P c s).scaleWire t x = 0 := by
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (funext fun _ => ?_)) rfl)
    exact pd_const _
  funext t x
  simp only [Scene.act, Pi.add_apply, hw, smul_zero]
  simp [run, Setup.bare, push]

theorem run_env (P c s u) : (run P c s).env u = (run P c s).envBase := by
  rw [Scene.env, Doctrine.env, run_act, add_zero]

theorem run_charge (P c s u) (hz : rad (sp z) ≤ 1/4) :
    ((run P c s).C u).uncurry z = charge c (j1 u.uncurry z) (s z) := by
  change C (((run P c s).env u).uncurry z, u.j1.uncurry z) = _
  rw [run_env, Ground.uncurry_j1]
  exact C_congr (tile_eq s hz) (state_basic rfl rfl)

variable {s : Recipe}

theorem Prepared.zero (hs : Prepared k P u K c s) (hu : Block k P u K) (r : ℝ)
    (hz : sp z ∈ K) :
    ((run P c (s r)).C u).uncurry z = 0 := by
  rw [run_charge _ _ _ _ (hu.radius _ hz)]
  exact (hs.ready z hz).zero r

theorem Prepared.vanish (hs : Prepared k P u K c s) (hu : Block k P u K) (r t : ℝ)
    (x) (hx : x ∈ K) : (run P c (s r)).C u t x = 0 := by
  rw [← Ground.uncurry_tx ((run P c (s r)).C u)]
  exact hs.zero hu r (by rw [sp_tx]; exact hx)

theorem Prepared.guarded (hs : Prepared k P u K c s) (hu : Block k P u K) :
    ∀ᶠ r in atTop, (run P c (s r)).Damped P u K := by
  filter_upwards [hs.damp hu] with r hr
  obtain ⟨e, he, h⟩ := hr
  refine ⟨e, he.per, by simpa using he.cd, fun z hz => ?_⟩
  rw [hs.zero hu r hz, run_env]
  change Damped ((tile (s r)).uncurry z) _ _ _
  rw [tile_eq _ (hu.radius _ hz)]
  exact h z hz

theorem Prepared.lower (hs : Prepared k P u K c s) (r : ℝ) :
    Loop k P (s r) :=
  (hs.loop r).lower (by omega)

theorem compatible {s t : Recipe} (h : Paired s t) (r : ℝ) :
    Compatible (Setup.bare P (tile (s r))) (Setup.bare P (tile (t r))) := by
  refine ⟨0.001, by norm_num, fun z hz => ?_⟩
  have hz' : radF (sp z) ∈ Icc 0.122 0.134 :=
    Icc_subset_Icc (by norm_num) (by norm_num) hz
  have hb : OnBelt (radF (sp z)) := Icc_subset_Ioo (by norm_num) (by norm_num) hz'
  have hi : rad (sp (switchF z)) ≤ 1/4 := by
    rw [rad_switchF hb]
    exact hz'.2.trans (by norm_num)
  have he : rad (sp z) ≤ 1/4 :=
    ((le_radF_iff (by norm_num) (by norm_num)).mp hz'.1).trans (by norm_num [rflip])
  dsimp only [Setup.bare]
  rw [tile_eq _ he, tile_eq _ hi]
  exact h r _ hz'

end Stage

theorem block_i (hp : 0 < P) (hu : Profile (k+2) u) (pu : Function.Periodic u P)
    (gu : ∀ t x, x ∈ ki → Reduced.Good (u t x)) :
    Block k P u ki :=
  to_block hp (isCompact_rad_le _) (fun _ hx =>
    le_trans hx (by norm_num : (0.133 : ℝ) ≤ 1/4)) hu pu gu

end Bare

open Bare

public theorem makeBareAPI [ReducedAPI] : BareAPI where
  reverse k hu pu gu hp := by
    have hi := block_i hp hu pu gu
    obtain ⟨s, hs⟩ := hi.exists_prepared .e
    obtain ⟨r, hd⟩ := (hs.guarded hi).exists
    exact ⟨tile (s r), (bare_right (hs.lower r) hp).1, hd, hs.vanish hi r⟩
  pair {u v P r} k hu hv pu pv gu gv hp hr oi oe h := by
    have hi := block_i hp hu pu gu
    have hc : IsCompact (ke r) := by rw [ke_eq hr.1]; exact isCompact_rad_le _
    have hh : 0.133 ≤ r := le_trans (by norm_num) hr.1
    have he := to_block hp hc (fun _ hx =>
      ((le_radF_iff (by norm_num) (by norm_num)).mp hx.1).trans (by norm_num [rflip])) hv pv gv
    have hl : Link .i u .e v := by
      refine ⟨⟨fun _ => hi.cd, fun z hz => hi.good z hz.2, oi⟩,
        ⟨fun _ => he.cd, fun z hz => he.good z (ke_overlap hh hz), oe⟩, fun z hz => ?_⟩
      simp only [Coord.pullback, Bare.metric, gland, seam, scaleLog, Ch.sgn, one_mul,
        neg_one_mul, h z hz, mat_pullMat]
      rfl
    obtain ⟨s, t, hs, ht, pair⟩ := pair_recipe hi he hh hl
    obtain ⟨a, ds, dt⟩ := ((hs.guarded hi).and (ht.guarded he)).exists
    exact ⟨tile (s a), tile (t a),
      ⟨(bare_right (hs.lower a) hp).1, (bare_right (ht.lower a) hp).2, rfl,
        compatible pair a⟩, ds, dt, hs.vanish hi a, ht.vanish he a⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.makeBareAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
