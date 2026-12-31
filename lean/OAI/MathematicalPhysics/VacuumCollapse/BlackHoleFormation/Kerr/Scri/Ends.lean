module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Half
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.BackdropLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Application to both ends

Results `late_half` and `early_half` give the ingredients for `StampAPI`.
The early half takes longer due to the zooming argument.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Late half

The integrable error in tangential jet (not the slower-decaying bound
on two full derivatives) gives the necessary small budget.
-/

section

open _root_.Filter MeasureTheory
open scoped Topology

variable {p z : V 4} {n : V 3} {d : Backdrop} {t : ℝ}

private lemma margin (hx : x z = 0) (ht : 0 ≤ z 0) : Margin z :=
  ⟨lt_of_lt_of_le (by norm_num) ht, hx.ge, hx.trans_lt (by norm_num)⟩

private lemma model_cut (p : V 4) (hn : n ≠ 0) (v w : V 3) :
    bil (surface (Model.g p) 0 n) (tangentMap n v) (tangentMap n w) = target n v w := by
  let f (m : V 3) := face (0, m)
  have hd : DifferentiableAt ℝ f n := (face_cd hn 0).differentiableAt one_ne_zero
  have hx : x (f n) = 0 := x_face hn
  have hz := hx.trans_lt zero_lt_two
  have hx' (u : V 3) : fderiv ℝ x (f n) (tangentMap n u) = 0 := by
    have he : x ∘ f =ᶠ[𝓝 n] fun _ => 0 := (eventually_ne_nhds hn).mono fun _ hm => x_face hm
    have := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (differentiableAt_x hz) hd, fderiv_fun_const] at this
    exact DFunLike.congr_fun this u
  have ha (u : V 3) : fderiv ℝ ang (f n) (tangentMap n u) = fderiv ℝ dir n u := by
    have he : ang ∘ f =ᶠ[𝓝 n] dir := (eventually_ne_nhds hn).mono fun _ hm => ang_face hm
    have := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (differentiableAt_ang hz) hd] at this
    exact DFunLike.congr_fun this u
  change bil (Model.g p (f n)) _ _ = _
  simp [Model.bil_g, Model.gForm, Model.P, Model.q, Model.c, Model.δ, target, hx', hx, ha]

private abbrev K := Metric.closedBall (0 : V 4) (1/200)

private lemma inK (hp : ‖p‖ ≤ 1/200) : p ∈ K :=
  Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hp)

private lemma ok (hp : p ∈ K) : ‖p‖ < 1/100 :=
  ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp hp)).trans_lt (by norm_num)

private lemma band0 (hn : n ≠ 0) : x (face (0, n)) ∈ Model.band :=
  (margin (z := face (0, n)) (x_face hn) le_rfl).band

private lemma still : Still K Model.g where
  compact := isCompact_closedBall ..
  smooth {p n} hp hn :=
    ((Model.contDiffAt_g_joint (ok hp) (band0 hn)).comp (p, n)
      (f := fun q => (q.1, face (0, q.2)))
      (contDiffAt_fst.prodMk ((face_cd hn 0).comp (p, n) contDiffAt_snd))).of_le (by decide)
  lor hp hn := (Model.sliced_g (ok hp) (band0 hn)).toLorentz
  vertical hp hn := Model.normal_scri (ok hp) (x_face hn)

namespace Output

variable (h : Output d)
include h

lemma surface_diff (ht : 0 ≤ t) (hn : rad n = 1) :
    JBound 4 (surface d.cyl.g t - surface (Model.g (d.m.path t)) 0) n (d.m.env t) := by
  have hm : Margin (face (t, n)) := margin (x_face (ne_of_unit hn)) ht
  have hp := h.path_small t
  refine surface_estimate_unit hn ?_ (h.co hm) (co_model hp hm.band) ?_
  · exact funext fun m => Model.g_eq_of_sp_eq _ (by rw [face_add t m, sp_add, sp_tx, add_zero])
  filter_upwards [hm.eventually] with w hw he hx
  have hm := hw hx.le
  have hi := hm.interior hx
  refine ⟨((h.smooth_ext hi).of_le (by decide)).sub
    ((Model.contDiffAt_g hp hm.band).of_le (by decide)), ?_⟩
  rw [bnorm_congr ((interior_eq d hx).sub (.refl ..)), ← he]
  exact (bnorm_mono h.valid.order).trans (h.valid.settles.conormal _ hi)

lemma cut_limit : CutLimit d.cyl.g := by
  have he : ∀ᶠ _t in (atTop : Filter ℝ), d.Valid 6 1 := .of_forall fun _ => h.valid
  have hp : Tendsto d.m.path atTop (𝓝 d.m.final) :=
    Backdrop.limit_path (d := fun _ => d) he tendsto_id tendsto_const_nhds
  have hk : d.m.final ∈ K :=
    Metric.isClosed_closedBall.mem_of_tendsto hp (.of_forall fun t => inK (h.path t))
  have hs : Tendsto d.m.env atTop (𝓝 0) := Backdrop.limit_env (d := fun _ => d) he tendsto_id
  intro ι l t a n hn ht ha
  have hd := still.smooth hk hn
  let ref (i : ι) := surface (Model.g (d.m.path (t i))) 0 (a i)
  have hr : Tendsto ref l (𝓝 (surface (Model.g d.m.final) 0 n)) :=
    hd.continuousAt.tendsto.comp (f := fun i => (d.m.path (t i), a i)) ((hp.comp ht).prodMk_nhds ha)
  have hdiff : Tendsto (fun i => surface d.cyl.g (t i) (a i) - ref i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hs.comp ht)
    filter_upwards [ht.eventually (eventually_ge_atTop 0), ha.eventually (eventually_ne_nhds hn)]
      with i ht ha
    have := (h.surface_diff ht (rad_dir ha)).val
    rw [Pi.sub_apply, surface, surface, face_dir, face_dir] at this
    exact this
  have hg := hdiff.add hr
  simp only [sub_add_cancel, zero_add] at hg
  constructor
  · have hx : x (face (0, n)) < 2 := (x_face hn).trans_lt zero_lt_two
    have hd : (surface (Model.g d.m.final) 0 n).det ≠ 0 := (still.lor hk hn).det_ne
    have hz := (face_cd (j := 0) hn 0).continuousAt.tendsto.comp ha
    have H := (contDiffAt_normalMap (j := 0) hx hd).continuousAt.tendsto.comp (hz.prodMk_nhds hg)
    rw [normal_surface_eq hn, still.vertical hk hn] at H
    have H := ((continuous_apply 0).tendsto _).comp H
    refine H.congr' ((ha.eventually (eventually_ne_nhds hn)).mono fun i ha =>
      congrFun (normal_surface_eq ha d.cyl.g (t i)) 0)
  · intro v w v₀ w₀ hv hw
    have ht := (tangent_cont hn).tendsto.comp ha
    have hu {u : ι → V 3} {u₀} (hu : Tendsto u l (𝓝 u₀)) :=
      (((continuous_fst.clm_apply continuous_snd).tendsto (tangentMap n, u₀))).comp
        (ht.prodMk_nhds hu)
    rw [← model_cut d.m.final hn]
    simpa only [cut_eq, Function.comp_apply] using hg.bil (hu hv) (hu hw)

lemma budget (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in uIcc a b, d.m.env t) ≤ d.ε := by
  have s := h.valid.settles
  have hlo := le_min ha hb
  have hle := (min_le_left a b).trans (le_max_left a b)
  rw [uIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact (intervalIntegral.integral_mono_interval hlo hle le_rfl
    (.of_forall s.env_nonneg) (s.env_cont.intervalIntegrable ..)).trans
      (s.env_integral _ (hlo.trans hle))

end Output

lemma late_half : ∀ᶠ d in Backdrop.general, Half d.cyl.g (Ici 0) ∧ CutLimit d.cyl.g := by
  obtain ⟨δ, hδ, C, L, hL, pert⟩ := still.perturb
  have hs := Backdrop.tendsto_ε.const_mul L
  rw [mul_zero] at hs
  filter_upwards [ev_output, Backdrop.tendsto_ε.eventually (ge_mem_nhds hδ),
    hs.eventually (ge_mem_nhds allowance_pos)] with d h he hsmall
  have s := h.valid.settles
  refine ⟨⟨fun hx ht => let hm := margin hx ht; ⟨h.co hm, h.symm hm, h.vacuum hm⟩,
    C, fun t => L * d.m.env t, (continuous_const.mul s.env_cont).continuousOn, ?_, ?_⟩,
    h.cut_limit⟩
  · intro t ht
    refine pert (inK (h.path t)) ((s.env_le t).trans ?_) ?_ (fun _ => h.surface_diff ht)
    · exact (mul_le_of_le_one_right h.valid.pos.le (decay_le_one t)).trans he
    intro n hn
    exact (h.symm (margin (z := face (t, n)) (x_face (ne_of_unit hn)) ht)).self_of_nhds
  · intro a ha b hb
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.budget a b ha hb) hL.le).trans hsmall

end

/-!
## Scaling of generator velocities

In `pullback (zoom c)`, time rescales by `c` while depth rescales by
`c⁻¹`. The zeroth component of the normal is therefore invariant.
Since angles are unchanged, cut tensors too are invariant, while
angular winds scale exactly by `c`.
-/

section

open _root_.Filter SmoothBranching.Coord
open scoped Topology _root_.ContDiff

structure CanZoom (c : ℝ) (z : V 4) : Prop where
  pos : 0 < c
  here : x z < 2
  there : c⁻¹ * x z < 2

variable {c : ℝ} {z : V 4} {g : V 4 → Mat 4 4}

lemma canZoom (hc : 0 < c) (hx : x z = 0) : CanZoom c z :=
  ⟨hc, hx.trans_lt zero_lt_two, by rw [hx, mul_zero]; exact zero_lt_two⟩

namespace CanZoom

variable (h : CanZoom c z)
include h

lemma ev : ∀ᶠ w in 𝓝 z, CanZoom c w :=
  (continuous_x.continuousAt.eventually (gt_mem_nhds h.here)).mp
    (((continuous_x.const_mul c⁻¹).continuousAt.eventually (gt_mem_nhds h.there)).mono
      fun _ hw hx => ⟨h.pos, hx, hw⟩)

lemma depth : x (zoom c z) = c⁻¹ * x z := x_zoom h.here h.there

lemma inverse : zoom c⁻¹ (zoom c z) = z := zoom_inv h.here h.there h.pos.ne'

lemma reverse : CanZoom c⁻¹ (zoom c z) :=
  ⟨inv_pos.mpr h.pos, h.depth.trans_lt h.there,
    by rw [inv_inv, h.depth, mul_inv_cancel_left₀ h.pos.ne']; exact h.here⟩

lemma cd {j : ℕ∞ω} : ContDiffAt ℝ j (zoom c) z := contDiffAt_zoom c h.here

lemma diff : DifferentiableAt ℝ (zoom c) z := h.cd.differentiableAt one_ne_zero

lemma cancel : zoom c⁻¹ ∘ zoom c =ᶠ[𝓝 z] id :=
  h.ev.mono fun _ hw => hw.inverse

lemma pull_cancel (g : V 4 → Mat 4 4) :
    pullback (zoom c) (pullback (zoom c⁻¹) g) z = g z := by
  rw [← pullback_comp h.reverse.diff h.diff,
    (pullback_congr h.cancel g).eq_of_nhds, pullback_id]

lemma jac : (jacmat (zoom c) z).det ≠ 0 := by
  have he := congrArg Matrix.det h.cancel.jacmat_eq
  rw [jacmat_comp h.reverse.diff h.diff, jacmat_id, Matrix.det_mul, Matrix.det_one] at he
  exact right_ne_zero_of_mul (he.symm ▸ one_ne_zero)

lemma lorentz (hl : Lorentz (g (zoom c z))) : Lorentz (pullback (zoom c) g z) :=
  hl.pull h.jac

lemma cov : (jacmat (zoom c) z)ᵀ *ᵥ (c • covX (zoom c z)) = covX z := by
  have he : x ∘ zoom c =ᶠ[𝓝 z] fun w => c⁻¹ * x w := h.ev.mono fun _ hw => hw.depth
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (differentiableAt_x h.reverse.here) h.diff,
    fderiv_const_mul (differentiableAt_x h.here)] at hd
  have ha (v : V 4) : ((jacmat (zoom c) z)ᵀ *ᵥ (c • covX (zoom c z))) ⬝ᵥ v =
      covX z ⬝ᵥ v := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_dotProduct,
      covX_dot, covX_dot, jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
      hd, smul_apply, smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]
  funext i
  simpa only [dotProduct_single_one] using ha (Pi.single i 1)

lemma push (g : V 4 → Mat 4 4) :
    fderiv ℝ (zoom c) z (normal (pullback (zoom c) g) z) =
      c • normal g (zoom c z) := by
  have hr := raise_pull (g (zoom c z)) h.jac (c • covX (zoom c z))
  rw [h.cov, Matrix.mulVec_smul, jacmat_mulVec] at hr
  exact hr

lemma rate (g : V 4 → Mat 4 4) :
    normal (pullback (zoom c) g) z 0 = normal g (zoom c z) 0 := by
  have hr := congrFun (h.push g) 0
  rw [fderiv_zoom h.here h.there, dpolar_time] at hr
  exact mul_left_cancel₀ h.pos.ne' hr

lemma push_gen (g : V 4 → Mat 4 4) :
    fderiv ℝ (zoom c) z (gen (pullback (zoom c) g) z) =
      c • gen g (zoom c z) := by
  rw [gen, gen, map_smul, h.rate, h.push, smul_comm]

lemma angle (g : V 4 → Mat 4 4) :
    fderiv ℝ ang z (gen (pullback (zoom c) g) z) =
      c • fderiv ℝ ang (zoom c z) (gen g (zoom c z)) := by
  have he : ang ∘ zoom c =ᶠ[𝓝 z] ang :=
    h.ev.mono fun _ hw => ang_zoom hw.here hw.there
  rw [← he.fderiv_eq, fderiv_comp _ (differentiableAt_ang h.reverse.here) h.diff,
    ContinuousLinearMap.comp_apply, h.push_gen, map_smul]

end CanZoom

variable {n : V 3} {t C b : ℝ}

lemma zoom_face (hn : n ≠ 0) (c t : ℝ) :
    zoom c (face (t, n)) = face (c*t, n) := by
  rw [zoom, face_zero, x_face hn, mul_zero, ang_face hn]
  rfl

lemma wind_zoom (hc : 0 < c) (hn : n ≠ 0) (t : ℝ) (g : V 4 → Mat 4 4) :
    wind (pullback (zoom c) g) (t, n) = c • wind g (c*t, n) := by
  change rad n • fderiv ℝ ang (face (t, n)) (gen _ (face (t, n))) = _
  rw [(canZoom hc (x_face hn)).angle, zoom_face hn, smul_comm]
  rfl

lemma cut_zoom (hc : 0 < c) (hn : n ≠ 0) (t : ℝ) (g : V 4 → Mat 4 4) (v w : V 3) :
    cut (pullback (zoom c) g) t n v w = cut g (c*t) n v w := by
  have he : zoom c ∘ (fun m => face (t, m)) =ᶠ[𝓝 n] fun m => face (c*t, m) :=
    (eventually_ne_nhds hn).mono fun _ hm => zoom_face hm c t
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hz : CanZoom c (face (t, n)) := canZoom hc (x_face hn)
  rw [fderiv_comp (f := fun m => face (t, m)) n hz.diff ((face_cd hn t).differentiableAt one_ne_zero)] at hd
  rw [cut, cut, induced, induced, bil_pullback, zoom_face hn, jacmat_mulVec, jacmat_mulVec, ← hd]
  rfl

lemma Across.zoom_pull (hc : 0 < c) (h : Across g (c*t) C b) :
    Across (pullback (zoom c) g) t C (c*b) := by
  have hz {m} (hm : m ≠ 0) : CanZoom c (face (t, m)) := canZoom hc (x_face hm)
  exact {
    lor hn := (hz hn).lorentz (by rw [zoom_face hn]; exact h.lor hn)
    rate hn := by rw [(hz hn).rate, zoom_face hn]; exact h.rate hn
    repr hn := by
      obtain ⟨A, ha, he⟩ := h.repr hn
      exact ⟨A, ha, fun v w => (cut_zoom hc hn t g v w).trans (he v w)⟩
    bound n hn := ((h.bound n hn).scale hc.le).congr
      ((eventually_ne_nhds (ne_of_unit hn)).mono fun _ hm => wind_zoom hc hm t g)
  }

/-! ## Pulling back power-coordinate regularity -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Regularity of first jet in parameters. Used to check that even
the tensor pullback of a power-regular metric under zoom retains
power regularity. -/
private structure Through (j : ℕ∞ω) (p : PCoord → E) (a : PCoord) (f : E → F) : Prop where
  diff : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ f (p b)
  val : ContDiffAt ℝ j (f ∘ p) a
  der : ContDiffAt ℝ j (fderiv ℝ f ∘ p) a

variable {j : ℕ∞ω} {p : PCoord → E} {a : PCoord} {f : E → F}

private lemma through (hp : ContDiffAt ℝ j p a) (hf : ContDiffAt ℝ (j+1) f (p a)) :
    Through j p a f :=
  ⟨(hp.continuousAt.eventually ((hf.of_le le_add_self).eventually (by decide))).mono
    (fun _ h => h.differentiableAt one_ne_zero), (hf.of_le le_self_add).comp a hp,
    (hf.fderiv_right le_rfl).comp a hp⟩

private lemma Through.comp {g : F → G} (hg : Through j (f ∘ p) a g) (hf : Through j p a f) :
    Through j p a (g ∘ f) :=
  ⟨(hg.diff.and hf.diff).mono (fun b h => h.1.comp (f := f) (p b) h.2),
    hg.val, (hg.der.clm_comp hf.der).congr_of_eventuallyEq
      ((hg.diff.and hf.diff).mono fun _ h => fderiv_comp (f := f) _ h.1 h.2)⟩

private lemma Through.pair {g : E → G} (hf : Through j p a f) (hg : Through j p a g) :
    Through j p a (fun x => (f x, g x)) :=
  ⟨(hf.diff.and hg.diff).mono (fun _ h => h.1.prodMk h.2),
    hf.val.prodMk hg.val,
    (((ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff.contDiffAt).comp
      a (hf.der.prodMk hg.der)).congr_of_eventuallyEq
      ((hf.diff.and hg.diff).mono fun _ h =>
        (h.1.hasFDerivAt.prodMk h.2.hasFDerivAt).fderiv)⟩

end

variable {k M : ℕ} {a : PCoord}

private lemma through_zoom (hM : 0 < M) (ha : OK M a) (h : CanZoom c (projects M a))
    (hg : Co k M g (zoom c (projects M a))) :
    Through k (zoom c ∘ projects M) a g := by
  let r := c⁻¹ ^ ((M:ℝ)⁻¹)
  let s (b : PCoord) : PCoord := (c * b.1, b.2.1, r * b.2.2)
  have he {b : PCoord} (hb : OK M b) : (s b).2.2 ^ M = c⁻¹ * x (projects M b) := by
    simp only [s, mul_pow, r, Real.rpow_inv_natCast_pow (inv_pos.mpr h.pos).le hM.ne', x_projects hb]
  have hp {b : PCoord} (hb : OK M b) : projects M (s b) = zoom c (projects M b) := by
    rw [zoom, ang_projects hb, projects_zero, projects, he hb]
  have hc := hg.power (s a) ⟨ha.1, (he ha).trans_lt h.there⟩ (hp ha)
  have hs : ContDiffAt ℝ k s a :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk
      (contDiffAt_snd.fst.prodMk (contDiffAt_const.mul contDiffAt_snd.snd))
  have ho : ∀ᶠ b in 𝓝 a, OK M b := (isOpen_OK M).mem_nhds ha
  have hc' : ContDiffAt ℝ k (gw g ∘ (zoom c ∘ projects M)) a :=
    (hc.comp a hs).congr_of_eventuallyEq (ho.mono fun _ hb => congrArg (gw g) (hp hb).symm)
  exact ⟨((h.diff.continuousAt.tendsto.comp ha.tendsto).eventually
    (hg.base.eventually (by decide))).mono (fun _ h => h.differentiableAt one_ne_zero),
    hc'.fst, hc'.snd⟩

lemma Co.zoom_pull (hM : 0 < M) (h : CanZoom c z) (hg : Co k M g (zoom c z)) :
    Co k M (pullback (zoom c) g) z := by
  refine ⟨contDiffAt_pullback hg.base h.cd, ?_⟩
  rintro a ha rfl
  have hp := contDiffAt_projects (j := k) ha
  have hb := ((through_zoom hM ha h hg).comp (through hp h.cd)).pair
    (through hp (h.cd.jacmat le_rfl))
  have hf (q : Mat 4 4 × Mat 4 4) : ContDiffAt ℝ ((k : ℕ∞ω)+1)
      (fun p => pull p.1 p.2) q :=
    (contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd
  have ht : Through k (projects M) a (pullback (zoom c) g) :=
    (through hb.val (hf _)).comp hb
  exact ht.val.prodMk ht.der

private lemma of_extension (hM : 0 < M) (he : Even M) (hx : x z = 0)
    {f : V 4 → Mat 4 4} (hf : Co k M f z)
    (eq : ∀ᶠ w in 𝓝 z, 0 < x w → g w = f w) :
    Co k M (extend g) z ∧ extend g z = f z := by
  have hc := (hf.admits.congr eq).extend_co hx hM he
  have := neBot_inside hx.ge
  exact ⟨hc, tendsto_nhds_unique_of_eventuallyEq
    (hc.base.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {w | 0 < x w})))
    (hf.base.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr (eq.mono fun _ h hx => (extend_pos g hx).trans (h hx)))⟩

def scaled (c : ℝ) (g : V 4 → Mat 4 4) := extend (pullback (zoom c) g)

lemma unscale (hM : 0 < M) (he : Even M) (hx : x z = 0) (hc : 0 < c)
    (hg : Co k M (scaled c g) (zoom c⁻¹ z)) :
    Co k M (extend g) z ∧ extend g z = pullback (zoom c⁻¹) (scaled c g) z := by
  have h := canZoom (inv_pos.mpr hc) hx
  refine of_extension hM he hx (hg.zoom_pull hM h) ?_
  filter_upwards [h.ev] with w hw hx
  have hp := hw.depth.trans_gt (mul_pos (inv_pos.mpr hw.pos) hx)
  rw [pullback, scaled, extend_pos _ hp]
  have := hw.pull_cancel g
  rw [inv_inv] at this
  exact this.symm

end

/-!
## Early half

In zoomed units the perturbation is power-small. Applying our angular
perturbation lemma there and scaling back gains the extra power of time
in the angular velocity, integrable back to spatial infinity.
-/

section

open _root_.Filter MeasureTheory SmoothBranching.Coord
open scoped Topology

namespace Early

def error (c : ℝ) := c ^ (-0.125 : ℝ)

lemma powOK : PowerOK 6 100 0.5 := by
  constructor <;> norm_num
  exact ⟨50, rfl⟩

variable {g : V 4 → Mat 4 4} {D T t c : ℝ} {z : V 4}

structure Window (g : V 4 → Mat 4 4) (t c : ℝ) : Prop where
  pos : 0 < c
  symm {w : V 4} : w 0 = t → x w = 0 → ∀ᶠ y in 𝓝 w, 0 < x y → (g y).IsSymm
  vac {w : V 4} : w 0 = t → x w = 0 → RicciNear g w
  zoomed {w : V 4} : w 0 = c⁻¹ * t → x w = 0 →
    ∀ᶠ y in 𝓝 w, 0 < x y →
      let f := pullback (zoom c) g
      (f y).IsSymm ∧ ContDiffAt ℝ (6+2) f y ∧ bnorm2 6 0.5 (f - sky 1) y ≤ error c

lemma window (h : SkyClose 10 D T g) (ht : t < T) (hc : c = D-t) (hp : 0 < c) :
    Window g t c := by
  have hr : c ∈ Ioo (0.99*c) (1.01*c) :=
    ⟨mul_lt_of_lt_one_left hp (by norm_num), lt_mul_of_one_lt_left hp (by norm_num)⟩
  have ho {w : V 4} (he : w 0 = t) (hx : x w = 0) :
      ∀ᶠ y in 𝓝 w, 0 < x y → y ∈ skyZone D T ∧ D - y 0 ∈ Ioo (0.99*c) (1.01*c) := by
    have h1 : Tendsto (fun y : V 4 => y 0) (𝓝 w) (𝓝 t) :=
      he ▸ (continuous_apply 0).tendsto w
    have h2 := h1.const_sub D
    rw [← hc] at h2
    have h3 := h2.mul (continuous_x.tendsto w)
    rw [hx, mul_zero] at h3
    filter_upwards [h1.eventually (gt_mem_nhds ht), h2.eventually (isOpen_Ioo.mem_nhds hr),
      h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1.2))]
      with y ht hr hm hx using ⟨⟨ht, hx, hm⟩, hr⟩
  refine ⟨hp, fun he hx => (ho he hx).mono fun _ hk hx => h.vacuum.symm _ (hk hx).1,
    fun he hx => (ho he hx).mono fun _ hk hx => h.vacuum.ricci _ (hk hx).1, ?_⟩
  intro w he hx
  have hz := canZoom hp hx
  have he' : zoom c w 0 = t := by rw [zoom_time, he, mul_inv_cancel_left₀ hp.ne']
  have hx' : x (zoom c w) = 0 := by rw [hz.depth, hx, mul_zero]
  filter_upwards [hz.ev, hz.diff.continuousAt.eventually (ho he' hx')] with y hy hk hx
  obtain ⟨hi, hr⟩ := hk (hy.depth.trans_gt (mul_pos (inv_pos.mpr hp) hx))
  have hb := h.estimate _ hi _ hr
  rw [skyErr, hy.inverse] at hb
  exact ⟨(h.vacuum.symm _ hi).pull _, contDiffAt_pullback
    ((h.vacuum.smooth _ hi).of_le (by decide)) hy.cd, (bnorm2_mono (by decide)).trans hb⟩

namespace Window

variable (h : Window g t c)
include h

lemma co (ht : z 0 = c⁻¹ * t) (hx : x z = 0) : Co 6 100 (scaled c g) z :=
  canonical powOK hx ((contDiffAt_sky 1 (hx.trans_lt zero_lt_two)).of_le (by decide))
    ((h.zoomed ht hx).mono fun _ hk hx => (hk hx).2)

lemma back (ht : z 0 = t) (hx : x z = 0) :
    Co 6 100 (extend g) z ∧ extend g z = pullback (zoom c⁻¹) (scaled c g) z :=
  unscale powOK.pos powOK.even hx h.pos (h.co (by rw [zoom_time, ht])
    (by rw [(canZoom (inv_pos.mpr h.pos) hx).depth, hx, mul_zero]))

lemma regular (ht : z 0 = t) (hx : x z = 0) : RegularGerm (extend g) z :=
  let hc := (h.back ht hx).1
  ⟨hc, symmetric_reflection hx hc.base (h.symm ht hx),
    (h.vac ht hx).congr (.of_forall fun _ => extend_pos g)⟩

lemma scaled_symm (ht : z 0 = c⁻¹ * t) (hx : x z = 0) : (scaled c g z).IsSymm :=
  (symmetric_reflection hx (h.co ht hx).base
    ((h.zoomed ht hx).mono fun _ hk hx => (hk hx).1)).self_of_nhds

lemma surface_diff {n : V 3} (hn : rad n = 1) :
    JBound 4 (surface (scaled c g) (c⁻¹ * t) - surface (sky 1) 0) n (error c) := by
  let z := face (c⁻¹ * t, n)
  have hx : x z = 0 := x_face (ne_of_unit hn)
  have hz := hx.trans_lt zero_lt_two
  refine surface_estimate_unit hn ?_ (h.co rfl hx) (Co.of_smooth _
    ((contDiffAt_sky 1 hz).of_le (by decide))) ?_
  · exact funext fun m => sky_sp _ (by rw [face_add (c⁻¹ * t) m, sp_add, sp_tx, add_zero])
  filter_upwards [h.zoomed rfl hx, continuous_x.continuousAt.eventually (gt_mem_nhds hz)]
    with y hk hy _ hx
  have he : scaled c g =ᶠ[𝓝 y] pullback (zoom c) g :=
    (continuous_x.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hx => extend_pos _ hx
  obtain ⟨_, hd, hb⟩ := hk hx
  exact ⟨((hd.of_le (by decide)).congr_of_eventuallyEq he).sub
    ((contDiffAt_sky 1 hy).of_le (by decide)),
    (bnorm_congr (he.sub (.refl ..))).trans_le (bnorm_le_bnorm2.trans hb)⟩

end Window

lemma still : Still {0} (fun _ => sky 1) := by
  have he : (1:ℝ)^2 = 1 := one_pow _
  have hx {n : V 3} (hn : n ≠ 0) : x (face (0, n)) = 0 := x_face hn
  refine ⟨isCompact_singleton, ?_, fun _ hn => lorentz_sky he ((hx hn).trans_lt zero_lt_two), ?_⟩
  · intro p n _ hn
    exact ((contDiffAt_sky 1 ((hx hn).trans_lt zero_lt_two)).comp (p, n)
      (f := fun q : V 4 × V 3 => face (0, q.2)) ((face_cd hn 0).comp (p, n) contDiffAt_snd)).of_le (by decide)
  · intro p n _ hn
    change (sky 1 (face (0, n)))⁻¹ *ᵥ covX (face (0, n)) = _
    rw [sky_raise_dx he ((hx hn).trans_lt zero_lt_two), hx hn]
    simp [dpolar]

lemma across :
    ∃ δ > 0, ∃ C, ∃ L > 0, ∀ {g t c}, Window g t c → error c ≤ δ →
      Across (extend g) t C (c⁻¹ * (L * error c)) := by
  obtain ⟨δ, hδ, C, L, hL, pert⟩ := still.perturb
  refine ⟨δ, hδ, C, L, hL, ?_⟩
  intro g t c h he
  have ha : Across (scaled c g) (c⁻¹*t) C (L * error c) :=
    pert (mem_singleton 0) he (fun _ hn => h.scaled_symm rfl (x_face (ne_of_unit hn)))
      (fun _ hn => h.surface_diff hn)
  exact (ha.zoom_pull (inv_pos.mpr h.pos)).congr fun hn => (h.back rfl (x_face hn)).2

def rate (L D t : ℝ) := (D-t)⁻¹ * (L * error (D-t))

lemma rate_cont (hD : 0 < D) (L : ℝ) : ContinuousOn (rate L D) (Iic 0) := by
  intro t ht
  have hp : 0 < D-t := sub_pos.mpr (lt_of_le_of_lt ht hD)
  have hs : ContinuousAt (fun t => D-t) t := continuousAt_const.sub continuousAt_id
  exact ((hs.inv₀ hp.ne').mul
    (continuousAt_const.mul (hs.rpow_const (.inl hp.ne')))).continuousWithinAt

lemma primitive (hp : 0 < D-t) (L : ℝ) :
    HasDerivAt (fun s => 8*L * error (D-s)) (rate L D t) t := by
  have h := (((hasDerivAt_id' t).const_sub D).rpow_const
    (p := (-0.125:ℝ)) (.inl hp.ne')).const_mul (8*L)
  rw [Real.rpow_sub_one hp.ne'] at h
  unfold rate error
  convert! h using 1
  ring

lemma rate_integral (hD : 0 < D) {L a b : ℝ} (hL : 0 < L) (ha : a ≤ 0) (hb : b ≤ 0) :
    (∫ t in uIcc a b, rate L D t) ≤ 8*L * error (D - max a b) := by
  have hle : min a b ≤ max a b := (min_le_left ..).trans (le_max_left ..)
  have hsub : uIcc (min a b) (max a b) ⊆ Iic (0 : ℝ) := by
    rw [uIcc_of_le hle]
    exact fun _ ht => ht.2.trans (max_le ha hb)
  have hp {t : ℝ} (ht : t ∈ uIcc (min a b) (max a b)) : 0 < D - t :=
    sub_pos.mpr (lt_of_le_of_lt (hsub ht) hD)
  rw [uIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht => primitive (hp ht) L)
        (((rate_cont hD L).mono hsub).intervalIntegrable)]
  exact sub_le_self _ (mul_nonneg (by positivity)
    (Real.rpow_nonneg (hp left_mem_uIcc).le _))

end Early

open Early

lemma early_half :
    ∃ D₀, ∀ {D T g}, D₀ ≤ D → 0 < T → SkyClose 10 D T g → Half (extend g) (Iic 0) := by
  obtain ⟨δ, hδ, C, L, hL, pert⟩ := across
  have he : Tendsto error atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have hs := he.const_mul (8*L)
  rw [mul_zero] at hs
  obtain ⟨D₀, h₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    ((he.eventually (ge_mem_nhds hδ)).and (hs.eventually (ge_mem_nhds allowance_pos))))
  refine ⟨D₀, ?_⟩
  intro D T g hD hT h
  have hp := (h₀ D hD).1
  have ht {t} (ht : t ≤ 0) := h₀ (D-t) (hD.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ht)))
  have hw {t} (h' : t ≤ 0) := window h (h'.trans_lt hT) rfl (ht h').1
  exact ⟨fun hx h' => (hw h').regular rfl hx,
    C, rate L D, rate_cont hp L, fun _ h' => pert (hw h') (ht h').2.1,
    fun _ ha _ hb => (rate_integral hp hL ha hb).trans (ht (max_le ha hb)).2.2⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
