module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.BareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cuff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Damping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The bare setup (Ha2–3)

Preparation of the gauge targets and damping coefficients for a periodic
reference field, before adding sensor channels. This file supplies `BareAPI`.

* `Calibration`: choose a settings recipe indexed by amplification r,
  on one chamber. Timelike damping field before amplification: here
  simply use a multiple of the unit normal. Set the target so C = 0.
  Extend the field of settings off the chamber as a time-periodic field;
  one can do this by cutoff in the *inputs* (first jet) because of
  compactness (`Loop.extend`).
* `Transport`, `Glue` (for a pair): pulling back settings preserves
  calibration and future, even at the closed rim. Use here the chart
  matching of physical metric jets (to first order), with outflow to
  align future by the common radial covector. Blend the west settings
  and the transported east settings, then use their translate in the
  east chart. This guarantees compatibility even a little beyond the
  overlap needed for calibration.
* `Damping`: for all sufficiently large amplification, simultaneously
  in the two charts, use `eventually_damped` to secure the damping
  certificate.
* Finish by spatial periodization and translation to scenes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg EAlg.Reduced Set World Cyl
open PDE.Ein (Settings gaugeBase)
open Matrix WJ Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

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

theorem sw_cd : ContDiffAt ℝ 2 switch z :=
  contDiff_switch.contDiffAt.of_le (by decide)

theorem sw_d : DifferentiableAt ℝ switch z := sw_cd.differentiableAt (by decide)

theorem sw_invol : switch ∘ switch = id := funext switch_switch

theorem sw_jac (z) : jacmat switch (switch z) * jacmat switch z = 1 := by
  rw [← jacmat_comp sw_d sw_d, sw_invol, jacmat_id]

theorem sw_det (z) : (jacmat switch z).det ≠ 0 := by
  intro h
  have e := congrArg det (sw_jac z)
  rw [det_mul, h, mul_zero, det_one] at e
  exact zero_ne_one e

theorem sp_period (z : Z) (P) : sp (z + tx P 0) = sp z := by
  rw [sp_add, sp_tx, add_zero]

theorem sw_pd (i) : Function.Periodic (pd i switch) (tx P 0) := by
  intro z
  unfold pd
  rw [fderiv_switch_eq (sp_period z P)]

theorem pull_invol [ReducedAPI] (s) :
    pullSettings switch (pullSettings switch s) z = s z := by
  have h : hess id z = 0 :=
    funext fun _ => funext fun i =>
      show pd _ (pd i id) z = 0 by rw [funext (fun x => pd_id (i := i) (x := x)), pd_const]
  rw [pullSettings_comp sw_cd sw_cd (sw_det _) (sw_det _), sw_invol,
    pullSettings, jacmat_id, h, pullS_one, id]

theorem Loop.pulled {s} (hs : Loop k P s) : Loop k P (pullSettings switch s) where
  cd := by
    rw [contDiff_iff_contDiffAt]
    exact fun z => pullS_cd
      ((contDiff_switch.contDiffAt.jacmat (by decide : ∞ + 1 ≤ ∞)).of_le (nat_lt k).le)
      ((hess_cd contDiff_switch.contDiffAt (by decide : ∞ + 2 ≤ ∞)).of_le (nat_lt k).le)
      (hs.cd.contDiffAt.comp z (contDiff_switch.contDiffAt.of_le (nat_lt k).le)) (sw_det z)
  per z := by
    have e : jacmat switch (z + tx P 0) = jacmat switch z :=
      Matrix.ext fun _ i => congrFun (sw_pd i z) _
    have h : hess switch (z + tx P 0) = hess switch z :=
      funext fun i => funext fun j => pd_per (sw_pd j) i z
    rw [pullSettings, pullSettings, e, h, switch_add (sp_tx _ _), hs.per.sub_eq]

end Switch

section Transport

def height (z : Z) : ℝ := rad (sp z)

theorem height_dot (z w) : grad height z ⬝ᵥ w = fderiv ℝ height z w := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

theorem height_pull (hz : z ∈ overlap) (w) :
    grad height z ⬝ᵥ w = grad height (switch z) ⬝ᵥ (jacmat switch z *ᵥ w) := by
  have hn : sp (switch z) ≠ 0 := by
    rw [sp_switch]
    intro h
    have h0 := hz.1
    rw [h, rad_zero] at h0
    norm_num at h0
  have hd : ContDiffAt ℝ 1 height (switch z) :=
    (contDiffAt_rad hn).comp _ contDiff_sp.contDiffAt
  have he : height ∘ switch = height := funext fun y => congrArg rad (sp_switch y)
  rw [height_dot, height_dot, jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp z (hd.differentiableAt one_ne_zero) sw_d, he]

def metric (c : Ch) (u : Ground G) (z : Z) : M := mat (gland c u z)

structure Gate (u : Ground G) : Prop where
  cd : ∀ z, ContDiffAt ℝ 1 u.uncurry z
  good : ∀ z ∈ overlap, Reduced.Good (u.uncurry z)
  outflow : Outflow (met u) (Icc 0.123 0.133)

theorem Gate.metricAt (hu : Gate u) (hz : z ∈ overlap) :
    Coord.IsMetricAt 1 (metric c u) z :=
  mat_isMetricAt (gland_cd _ (hu.cd z)) (gland_det _ (hu.good z hz))

theorem Gate.sliced (hu : Gate u) (hz : z ∈ overlap) : Sliced (metric c u z) :=
  (gland_sliced _).mpr (hu.good z hz)

theorem Gate.time_iff (hu : Gate u) (c : Ch) (hz : z ∈ overlap) (w) :
    (Cone.ofSlice (mat (body (u.uncurry z)))).time w ↔
      bil (metric c u z) w w < 0 ∧ 0 < grad height z ⬝ᵥ w := by
  have ht : (Cone.ofSlice (metric c u z)).temporal (grad height z) := by
    rw [metric, mat_gland, Cone.ofSlice_smul (Real.exp_pos _),
      Cone.scale_temporal _ (Real.exp_pos _)]
    exact hu.outflow z hz
  refine Iff.trans ?_ ((hu.sliced hz).good.time_iff_temporal ht)
  rw [metric, mat_gland, Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_time, decode,
    Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_time]

theorem Gate.charge [ReducedAPI] (hu : Gate u) (c : Ch) (hz : z ∈ overlap) (s : Z → Settings) :
    charge c (j1 u.uncurry z) (s z) = PDE.Ein.C s (metric c u) z :=
  C_phys (σ := seam c) rfl (grad_seam ..).symm
    ((seam_cd (n := 1) _).differentiableAt one_ne_zero)
    ((hu.cd z).differentiableAt one_ne_zero) (hu.good z hz)

structure Link (c : Ch) (u : Ground G) (c' : Ch) (v : Ground G) : Prop where
  src : Gate u
  dst : Gate v
  eq : EqOn (metric c' v) (Coord.pullback switch (metric c u)) overlap

theorem Link.symm (h : Link c u c' v) : Link c' v c u := by
  refine ⟨h.dst, h.src, fun z hz => ?_⟩
  rw [Coord.pullback, h.eq (switch_overlap.mpr hz), Coord.pullback, switch_switch,
    ← pull_mul, sw_jac, pull_one]

theorem C_jet {f g : Z → M} (s) (he : j1 f z = j1 g z) :
    PDE.Ein.C s f z = PDE.Ein.C s g z := by
  have e : f z = g z := congrArg Prod.fst he
  have d : grad f z = grad g z := congrArg Prod.snd he
  unfold PDE.Ein.C
  rw [e, d]

theorem Link.charge_pull [ReducedAPI] (h : Link c u c' v) (hz : z ∈ overlap) (s : Z → Settings) :
    charge c' (j1 v.uncurry z) (pullSettings switch s z) =
      (jacmat switch z)ᵀ *ᵥ charge c (j1 u.uncurry (switch z)) (s (switch z)) := by
  have hs := switch_overlap.mpr hz
  have hm := h.src.metricAt (c := c) hs
  have hj : ContDiffAt ℝ 1 (jacmat switch) z := sw_cd.jacmat (by decide)
  have hc : ContDiffAt ℝ 1 (Coord.pullback switch (metric c u)) z :=
    (hj.matrix_transpose.matrix_mul (hm.contDiffAt.comp z (sw_cd.of_le (by decide)))).matrix_mul hj
  exact (h.dst.charge c' hz (pullSettings switch s)).trans <|
    (C_jet (pullSettings switch s)
      (j1_closure (h.dst.metricAt hz).contDiffAt hc (closure_overlap hz) h.eq)).trans <|
      (C_pull sw_cd (sw_det z) hm s).trans <| congrArg _ (h.src.charge c hs s).symm

theorem Link.time_pull (h : Link c u c' v) (hz : z ∈ overlap)
    {w} (hw : (Cone.ofSlice (mat (body (u.uncurry (switch z))))).time w) :
    (Cone.ofSlice (mat (body (v.uncurry z)))).time
      (√|(jacmat switch z).det| • ((jacmat switch z)⁻¹ *ᵥ w)) := by
  apply (h.dst.good z hz).sliced.good.time_smul (Real.sqrt_pos.mpr (abs_pos.mpr (sw_det z)))
  rw [h.dst.time_iff c' hz, height_pull hz, h.eq hz, Coord.pullback, bil_pull,
    mv_inv (sw_det z)]
  exact (h.src.time_iff c (switch_overlap.mpr hz) w).mp hw

theorem Link.transfer [ReducedAPI] (h : Link c u c' v) (hz : z ∈ overlap) {s : Recipe}
    (hs : Ready c (j1 u.uncurry (switch z)) (fun r => s r (switch z))) :
    Ready c' (j1 v.uncurry z) (fun r => pullSettings switch (s r) z) := by
  refine ⟨fun r => ?_, fun r => ?_, h.time_pull hz hs.time⟩
  · rw [h.charge_pull hz, hs.zero, mulVec_zero]
  · dsimp only [pullSettings, pullS]
    rw [hs.scales, Prod.fst, Prod.snd, mulVec_smul, smul_comm _ r]

end Transport

section Glue

def weight (z : Z) : ℝ := PDE.cutRad 0.123 0.133 (sp z)

def blend (s t : Recipe) : Recipe := fun r z =>
  weight z • s r z + (1 - weight z) • pullSettings switch (t r) z

def carry (s : Recipe) : Recipe := fun r => pullSettings switch (s r)

theorem blend_left (s t : Recipe) (hz : rad (sp z) ≤ 0.123) :
    (fun r => blend s t r z) = (fun r => s r z) := by
  funext r
  rw [blend, weight, PDE.cutRad_one (by norm_num) (by norm_num) hz, one_smul, sub_self,
    zero_smul, add_zero]

theorem blend_right [ReducedAPI] (s t : Recipe) (hz : 0.133 ≤ rad (sp z)) :
    (fun r => carry (blend s t) r z) = (fun r => t r z) := by
  funext r
  rw [carry, pullSettings, blend, weight, sp_switch, PDE.cutRad_zero (by norm_num)
    (by norm_num) hz, zero_smul, sub_zero, one_smul, zero_add]
  exact pull_invol _

theorem pair_recipe [ReducedAPI] (hu : Block k P u ki) (hv : Block k P v (ke r))
    (hr : 0.133 ≤ r) (h : Link .i u .e v) :
    ∃ s, Prepared k P u ki .i s ∧ Prepared k P v (ke r) .e (carry s) := by
  obtain ⟨s, hs⟩ := hu.exists_prepared .i
  obtain ⟨t, ht⟩ := hv.exists_prepared .e
  have hi : Prepared k P u ki .i (blend s t) := by
    refine ⟨fun a => ?_, fun z hz => ?_⟩
    · have hw : ContDiff ℝ (k+1 : ℕ) weight :=
        ((PDE.contDiff_cutRad _ _).of_le (nat_lt _).le).comp contDiff_sp
      refine ⟨(hw.smul (hs.loop a).cd).add
        ((contDiff_const.sub hw).smul (ht.loop a).pulled.cd), fun z => ?_⟩
      unfold blend weight
      rw [sp_period, (hs.loop a).per, (ht.loop a).pulled.per]
    · have hl := hs.ready z hz
      rcases le_total (rad (sp z)) 0.123 with hm | hm
      · rw [blend_left s t hm]; exact hl
      · have ho : z ∈ overlap := ⟨hm, hz⟩
        have he := ke_overlap hr (switch_overlap.mpr ho)
        have hw : weight z ∈ Icc 0 1 := PDE.cutRad_mem ..
        exact hl.convex (h.symm.transfer ho (ht.ready _ he)) (hu.good z hz)
          hw.1 (sub_nonneg.mpr hw.2) (add_sub_cancel ..)
  refine ⟨_, hi, fun a => (hi.loop a).pulled, fun z hz => ?_⟩
  rcases le_total 0.133 (rad (sp z)) with hm | hm
  · rw [blend_right s t hm]; exact ht.ready z hz
  exact h.transfer ⟨hz.1, hm⟩ (hi.ready _ (by rw [sp_switch]; exact hm))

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

theorem compatible (s : Recipe) (r : ℝ) :
    Compatible (Setup.bare P (tile (s r))) (Setup.bare P (tile (carry s r))) := by
  refine ⟨0.01, by norm_num, fun z hz => ?_⟩
  have h := hz.2.trans (by norm_num : (0.133 : ℝ) + 0.01 ≤ 1/4)
  dsimp only [Setup.bare]
  rw [tile_eq _ h, tile_eq _ (by rw [sp_switch]; exact h)]
  rfl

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
    have hc : IsCompact (ke r) :=
      (isCompact_rad_le r).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ hx =>
        hx.2
    have he := to_block hp hc (fun _ hx => hx.2.trans (hr.2.trans (by norm_num))) hv pv gv
    have hl : Link .i u .e v := by
      refine ⟨⟨fun _ => hi.cd, fun z hz => hi.good z hz.2, oi⟩,
        ⟨fun _ => he.cd, fun z hz => he.good z (ke_overlap hr.1 hz), oe⟩, fun z hz => ?_⟩
      simp only [Coord.pullback, Bare.metric, gland, seam, scaleLog, Ch.sgn, one_mul,
        neg_one_mul, h z hz, mat_pullMat]
      rfl
    obtain ⟨s, hs, ht⟩ := pair_recipe hi he hr.1 hl
    obtain ⟨a, ds, dt⟩ := ((hs.guarded hi).and (ht.guarded he)).exists
    exact ⟨tile (s a), tile (carry s a),
      ⟨(bare_right (hs.lower a) hp).1, (bare_right (ht.lower a) hp).2, rfl,
        compatible s a⟩, ds, dt, hs.vanish hi a, ht.vanish he a⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.makeBareAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
