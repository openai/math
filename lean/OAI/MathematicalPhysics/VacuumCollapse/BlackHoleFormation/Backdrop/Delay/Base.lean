module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Red-shift estimates: setup and compactness
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Delay: standing assumptions and elementary facts
-/

section

structure Setup (d : Backdrop) (C : ℝ) : Prop extends d.Valid 40 (1/1000) where
  Cpos : 0 < C
  tiny : C * d.ε ≤ 1/100
  horizon : d.h.Good d.g d.m C
  stage : d.cyl.Good 6 100

/-- Instantaneous surface gravity. -/
abbrev κ (d : Backdrop) (t : ℝ) := Model.kappa (d.m.path t)

/-- Domain of the stage cylinder. -/
def screen : Set (V 4) := {z | 0 ≤ z 0 ∧ x z ∈ Icc 0 wallX}

/-- Unit-time future causal tangent. -/
structure Step (d : Backdrop) (z v : V 4) : Prop where
  mem : z ∈ screen
  causal : d.cyl.lor.causal z v
  unit : v 0 = 1

variable {d : Backdrop} {C s t : ℝ} {z : V 4} {n : V 3}

lemma xlt (hz : z ∈ screen) : x z < 2 := hz.2.2.trans_lt wallX_lt_two

lemma band (hz : z ∈ screen) : x z ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) hz.2.1, hz.2.2.trans_lt (by norm_num [wallX])⟩

lemma early (ht : 0 ≤ t) : -0.01 < t := lt_of_lt_of_le (by norm_num) ht

lemma rad_le_twice (v : V 3) : rad v ≤ 2 * ‖v‖ := by
  refine (rad_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.sqrt_le_iff]
  norm_num

lemma decay_nonneg (t : ℝ) : 0 ≤ decay t :=
  Real.rpow_nonneg (by positivity) _

lemma decay_one (t : ℝ) : decay t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg t)) (by norm_num)

lemma decay_anti (hs : 0 ≤ s) (hst : s ≤ t) : decay t ≤ decay s := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  rwa [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst), add_le_add_iff_left]

namespace Setup

variable (hd : Setup d C)
include hd

lemma eps_one : d.ε ≤ 1 := by rarith [hd.le]

lemma env0 (t : ℝ) : 0 ≤ d.m.env t := hd.settles.env_nonneg t

lemma env (t : ℝ) : d.m.env t ≤ d.ε :=
  (hd.settles.env_le t).trans (mul_le_of_le_one_right hd.pos.le (decay_one t))

lemma Cenv (t : ℝ) : C * d.m.env t ≤ 1/100 :=
  (mul_le_mul_of_nonneg_left (hd.env t) hd.Cpos.le).trans hd.tiny

lemma near {p'} (h : ‖p' - d.p‖ ≤ d.ε) : ‖p'‖ ≤ 2/1000 := by
  rarith [norm_sub_norm_le p' d.p, h, hd.small, hd.le]

lemma path (t : ℝ) : ‖d.m.path t‖ < 1/100 := (hd.near (hd.settles.near t)).trans_lt (by rarith)

lemma κ_bounds (t : ℝ) : 1/5 ≤ κ d t ∧ κ d t ≤ 3/10 :=
  (Model.kappa_bounds (hd.path t)).imp le_of_lt le_of_lt

lemma sliced (hz : z ∈ screen) : Sliced (d.cyl.g z) :=
  (hd.stage.sliced_near z hz).self_of_nhds

lemma nice : d.cyl.Nice := ⟨_, _, hd.stage⟩

lemma cd (hz : z ∈ screen) : ContDiffAt ℝ 1 d.cyl.g z := (hd.stage.smooth _ hz).1

lemma h_cd (ht : 0 ≤ t) (n : V 3) : ContDiffAt ℝ 1 d.h (t, n) :=
  (hd.horizon.cd (early ht)).of_le (by decide)

lemma gap_cd (hz : z ∈ screen) : ContDiffAt ℝ 1 d.h.gap z :=
  Height.gap_cd (xlt hz) (hd.h_cd hz.1 _)

lemma h_range (ht : 0 ≤ t) (n : V 3) :
    4999999/10000000 < d.h (t, n) ∧ d.h (t, n) < wallX := by
  obtain ⟨l, r⟩ := hd.horizon.range (u := (t, n)) (early ht)
  exact ⟨lt_of_le_of_lt (by norm_num) l, r.trans (by norm_num [wallX])⟩

lemma h_lt (ht : 0 ≤ t) (n : V 3) : d.h (t, n) < 2 :=
  (hd.h_range ht n).2.trans wallX_lt_two

lemma gap_one (hz : z ∈ screen) : d.h.gap z ≤ 1 :=
  (sub_le_self _ hz.2.1).trans
    ((hd.h_range hz.1 _).2.le.trans (by norm_num [wallX]))

lemma tube (hz : z ∈ screen) (hg : d.h.gap z ≤ 1/10000000) :
    z ∈ Height.tube := by
  refine ⟨early hz.1, ?_, hz.2.2.trans (by norm_num [wallX])⟩
  apply le_trans (show (0.499999 : ℝ) ≤ 499999/1000000 by norm_num)
  rw [Height.gap] at hg
  rarith [hg, (hd.h_range hz.1 (ang z)).1]

lemma xpt (ht : 0 ≤ t) (hn : rad n = 1) : x (d.h.pt t n) = d.h (t, n) :=
  Height.x_pt (hd.h_lt ht _) hn

lemma angpt (ht : 0 ≤ t) (hn : rad n = 1) : ang (d.h.pt t n) = n :=
  Height.ang_pt (hd.h_lt ht _) hn

lemma gappt (ht : 0 ≤ t) (hn : rad n = 1) : d.h.gap (d.h.pt t n) = 0 :=
  Height.gap_pt (hd.h_lt ht _) hn

lemma pt (ht : 0 ≤ t) (hn : rad n = 1) : d.h.pt t n ∈ screen := by
  refine ⟨ht, ?_⟩
  rw [hd.xpt ht hn]
  exact ⟨le_trans (by rarith) (hd.h_range ht _).1.le, (hd.h_range ht _).2.le⟩

lemma tubept (ht : 0 ≤ t) (hn : rad n = 1) : d.h.pt t n ∈ Height.tube :=
  hd.tube (hd.pt ht hn) ((hd.gappt ht hn).trans_le (by rarith))

end Setup

lemma tube_pos (hz : z ∈ Height.tube) : 0 < x z := lt_of_lt_of_le (by norm_num) hz.2.1

end

/-!
## Unpointed Schwarzschild limits

Only space (not time) needs to converge. The arguments in derivative
and shell estimates are by ultrafilters, allowing any rates of escape
to late times and approach to the horizon or infinity.
-/

section
open SmoothBranching.Extensions

/-- Uniform preparation; metric tends to Schwarzschild uniformly. -/
structure Ready (C : ℝ) : Prop where
  Cpos : 0 < C
  setup : ∀ᶠ d in general, Setup d C
  near {η : ℝ} : 0 < η → ∀ᶠ d in general, ∀ z ∈ screen, ‖d.cyl.g z - Model.g 0 z‖ ≤ η

variable {ι : Type}

/-- Family of stage points with spatial limit. -/
structure Spot (u : Ultrafilter ι) (C : ℝ) (d : ι → Backdrop) (z : ι → V 4) (Z : V 4) : Prop where
  ready : Ready C
  tends : Tendsto d u general
  dom : ∀ᶠ i in u, z i ∈ screen
  mem : Z ∈ screen
  sp_lim : Tendsto (fun i => sp (z i)) u (𝓝 (sp Z))

variable {u : Ultrafilter ι} {C : ℝ} {d : ι → Backdrop} {z : ι → V 4} {Z : V 4}

lemma compact_slab (T : ℝ) : IsCompact (screen ∩ {z | z 0 ≤ T}) := by
  have cl : IsClosed screen :=
    (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_Icc.preimage continuous_x)
  refine (isCompact_closedBall 0 (max T 2)).of_isClosed_subset
    (cl.inter (isClosed_le (continuous_apply 0) continuous_const)) ?_
  rintro z ⟨hz, ht⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp z, norm_tx, Real.norm_of_nonneg hz.1]
  refine max_le_max ht ?_
  rarith [norm_le_rad (sp z), (show 0 ≤ 2 - rad (sp z) from hz.2.1)]

lemma Ready.spot (r : Ready C) (hd : Tendsto d u general) (hz : ∀ᶠ i in u, z i ∈ screen) :
    ∃ Z, Spot u C d z Z := by
  have h : ∀ᶠ i in u, tx 0 (sp (z i)) ∈ screen ∩ {z | z 0 ≤ 0} := by
    filter_upwards [hz] with i hi
    refine ⟨⟨show (0 : ℝ) ≤ 0 from le_rfl, ?_⟩, show (0 : ℝ) ≤ 0 from le_rfl⟩
    rw [x_tx]
    exact hi.2
  obtain ⟨Z, ⟨hZ, _⟩, t⟩ := compact_lim (compact_slab 0) h
  exact ⟨Z, r, hd, hz, hZ, ((continuous_sp.tendsto _).comp t).congr (fun _ => sp_tx ..)⟩
lemma zero_small : ‖(0 : V 4)‖ < 1/100 := by rw [norm_zero]; rarith

lemma spatial_limit {E : Type} [TopologicalSpace E] {f : V 4 → E}
    (hz : Tendsto (fun i => sp (z i)) u (𝓝 (sp Z)))
    (hf : ContinuousAt f Z) (stat : ∀ {p q}, sp p = sp q → f p = f q) :
    Tendsto (fun i => f (z i)) u (𝓝 (f Z)) := by
  have ct : Continuous (tx (Z 0) : V 3 → _) := continuous_const.tx continuous_id
  have t := (ct.tendsto _).comp hz
  rw [tx_sp] at t
  exact (hf.tendsto.comp t).congr (fun i => stat (sp_tx ..))

lemma clm_lim {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E →L[ℝ] F} {v : ι → E}
    {f₀ : E →L[ℝ] F} {v₀ : E}
    (hf : Tendsto f u (𝓝 f₀)) (hv : Tendsto v u (𝓝 v₀)) :
    Tendsto (fun i => f i (v i)) u (𝓝 (f₀ v₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hf.prodMk_nhds hv)

namespace Spot
variable (s : Spot u C d z Z)
include s

lemma setup : ∀ᶠ i in u, Setup (d i) C := s.tends.eventually s.ready.setup

lemma lt : x Z < 2 := xlt s.mem

lemma x_lim : Tendsto (fun i => x (z i)) u (𝓝 (x Z)) :=
  spatial_limit s.sp_lim continuous_x.continuousAt Model.x_eq

lemma ang_lim : Tendsto (fun i => ang (z i)) u (𝓝 (ang Z)) :=
  spatial_limit s.sp_lim (differentiableAt_ang s.lt).continuousAt Model.ang_eq

lemma dang_lim : Tendsto (fun i => fderiv ℝ ang (z i)) u (𝓝 (fderiv ℝ ang Z)) :=
  spatial_limit s.sp_lim ((contDiffAt_ang s.lt).continuousAt_fderiv one_ne_zero)
    (Model.fderiv_eq_of_sp_eq Model.ang_eq)

lemma dx_lim : Tendsto (fun i => fderiv ℝ x (z i)) u (𝓝 (fderiv ℝ x Z)) :=
  spatial_limit s.sp_lim ((contDiffAt_x s.lt).continuousAt_fderiv one_ne_zero)
    (Model.fderiv_eq_of_sp_eq Model.x_eq)

lemma covX_lim : Tendsto (fun i => covX (z i)) u (𝓝 (covX Z)) :=
  tendsto_pi_nhds.mpr (fun _ => clm_lim s.dx_lim tendsto_const_nhds)

lemma g_lim : Tendsto (fun i => (d i).cyl.g (z i)) u (𝓝 (Model.g 0 Z)) := by
  refine (spatial_limit s.sp_lim (Model.contDiffAt_g zero_small (band s.mem)).continuousAt
    (Model.g_eq_of_sp_eq _)).congr_dist ?_
  refine Metric.tendsto_nhds.mpr fun η hp => ?_
  filter_upwards [s.dom, s.tends.eventually (s.ready.near (half_pos hp))] with i hi h
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact (h _ hi).trans_lt (half_lt_self hp)

lemma path_lim : Tendsto (fun i => (d i).m.path (z i 0)) u (𝓝 0) := by
  refine (tendsto_p.comp s.tends).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_ε.comp s.tends))
  filter_upwards [s.setup] with i hi
  rw [dist_comm, dist_eq_norm]
  exact hi.settles.near _

lemma env_lim : Tendsto (fun i => (d i).m.env (z i 0)) u (𝓝 0) :=
  squeeze_zero' (s.setup.mono fun _ h => h.env0 _) (s.setup.mono fun _ h => h.env _)
    (tendsto_ε.comp s.tends)

lemma envC_lim : Tendsto (fun i => C * (d i).m.env (z i 0)) u (𝓝 0) := by
  simpa only [mul_zero] using s.env_lim.const_mul C

lemma h_lim : Tendsto (fun i => (d i).h (z i 0, ang (z i))) u (𝓝 (1/2)) := by
  rw [← Model.xPlus_zero]
  refine ((Model.contDiffAt_xPlus zero_small).continuousAt.tendsto.comp s.path_lim).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ s.envC_lim)
  filter_upwards [s.setup, s.dom] with i hd hz
  rw [dist_comm, dist_eq_norm]
  have h := hd.horizon.jet (u := (z i 0, ang (z i))) (early hz.1)
  have h' := (norm_le_jnorm ..).trans h
  exact h'

lemma gap_lim : Tendsto (fun i => (d i).h.gap (z i)) u (𝓝 (1/2 - x Z)) :=
  s.h_lim.sub s.x_lim

lemma dh_lim : Tendsto (fun i => fderiv ℝ (d i).h (z i 0, ang (z i))) u (𝓝 0) := by
  refine squeeze_zero_norm' ?_ s.envC_lim
  filter_upwards [s.setup, s.dom] with i hd hz
  have h := hd.horizon.jet (u := (z i 0, ang (z i))) (early hz.1)
  have h' := (fderiv_le_jnorm (by decide : 1 ≤ 30)).trans h
  rwa [fderiv_sub_const] at h'

lemma cov_lim : Tendsto (fun i => (d i).h.cov (z i)) u (𝓝 (covX Z)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  let v : V 4 := Pi.single j 1
  have cv : Tendsto (fun _ : ι => v) u (𝓝 v) := tendsto_const_nhds
  have hd := clm_lim s.dh_lim ((tendsto_const_nhds (x := v 0)).prodMk_nhds (clm_lim s.dang_lim cv))
  rw [zero_apply] at hd
  have lim := (hd.sub (clm_lim s.dx_lim cv)).neg
  rw [zero_sub, neg_neg] at lim
  refine lim.congr' ?_
  filter_upwards [s.setup, s.dom] with i hi hz
  exact congrArg Neg.neg (Height.gap_d (xlt hz)
    ((hi.h_cd hz.1 _).differentiableAt one_ne_zero) v).symm

lemma turns_lim : Tendsto (fun i => (d i).turns (z i 0, ang (z i))) u (𝓝 0) := by
  let f (p : V 4 × V 3) := Model.omega p.1 ⨯₃ p.2
  have cf : ContinuousAt f (0, ang Z) := by
    apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
    refine Model.cd_cross ?_ contDiffAt_snd
    apply ContDiffAt.comp (g := Model.omega) _ _ contDiffAt_fst
    exact Model.contDiffAt_omega zero_small
  have hf := cf.tendsto.comp (s.path_lim.prodMk_nhds s.ang_lim)
  rw [show f (0, ang Z) = 0 by simp [f, Model.omega_zero]] at hf
  refine hf.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ s.envC_lim)
  filter_upwards [s.setup, s.dom] with i hi hz
  rw [dist_comm, dist_eq_norm]
  exact hi.horizon.wobble_le (early hz.1) (rad_ang (xlt hz))

end Spot
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
