module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.RefStation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Shoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicRaychaudhuri
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Cross
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal

/-!
# Expanding DN entry

Start with the local station model (outer chart); parametrize its
(would-be Cauchy) horizon CH along the generator flow from a fixed cut. Uniform angular
growth control of the backward map, together with the echo scaling, gives
growth of the section metric along every generator. Hence positive
expansion by Raychaudhuri (cf. [V], B2.4).

This gives data for the shooting construction after correction across CH
via `Control.cross`. We get the DN input for the extension to Scri, with
the required positive expansion; see [V], Q5.1 + start of Q4.1.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Station

set_option autoImplicit false
open scoped Accelerate
open ContinuousLinearMap renaming
  map_zero → clm_zero, map_smul → clm_smul, map_neg → clm_neg
set_option synthInstance.maxSize 512

open Set Filter Topology Cyl

open Opt Shoot

section
open scoped EO Est Price

variable (S : Station) {x : X 4} {n : X 3} {c t : ℝ}

def exterior := S.m.phys .outer

lemma good_ext (hx : rad x ≤ 1) : GoodAt 200500 S.exterior x := by
  have hj := S.high
  exact (S.phys_good.good .outer x hx).of_le (by enat_omega)

lemma vac_ext (hx : rad x ≤ 1) (hg : 0 ≤ gap S.m.H x) : ric S.exterior x = 0 :=
  S.dss.vacuum .outer x hx (fun _ => hg)

lemma exterior_null (hg : gap S.m.H x = 0) :
    Lightlike (S.exterior x) dtCov
      ((S.exterior x).inv.mv (normal .outer S.m.H x)) := by
  have h := S.null.null x trivial hg
  rw [exterior, Model.phys, Cyl.phys, lightlike_smul (Real.exp_pos _), Mat.inv_smul, Mat.smul_mv]
  exact h.smul (inv_pos.mpr (Real.exp_pos _))

/-! ## Generator parametrization -/

def rot (p : ℝ × ℝ × X 3) :=
  horFlow .outer (S.m.g .outer) S.m.H p.1 p.2.1 p.2.2

def put (p : ℝ × X 3) := horPos S.m.H p.1 p.2

/-- From time c and angle label, follow CH to specified time. -/
def gen (c : ℝ) (p : ℝ × X 3) :=
  X.cons p.1 (S.put (p.1, S.rot (c, p)))

lemma side : GoodSide 200500 .outer (S.m.g .outer) := by
  have := S.high
  exact (S.dss.good.side _).of_le (by enat_omega)

lemma two : GoodSide 2 .outer (S.m.g .outer) := S.side.of_le (by decide)

@[local est] lemma rot_reg {p : ℝ × ℝ × X 3} (hp : p.2.2 ≠ 0) : CAt 200499 S.rot p :=
  S.null.reg_flow_high S.side (by decide) (by decide) _ _ hp

lemma rot_unit (hn : n ≠ 0) : len (S.rot (c, t, n)) = 1 :=
  S.dss.horizon.flow_mem S.two _ _ hn

lemma rot_ne (hn : n ≠ 0) : S.rot (c, t, n) ≠ 0 := ne_zero_of_mem_shell (S.rot_unit hn)

@[local est] lemma put_reg {p : ℝ × X 3} (hp : p.2 ≠ 0) : CAt 200500 S.put p :=
  S.null.reg_pos trivial hp

variable {p : ℝ × X 3}

@[local est] lemma gen_reg (c : ℝ) (hp : p.2 ≠ 0) : CAt 200499 (S.gen c) p := by
  unfold gen; est
  exact S.rot_ne hp

lemma gen_gap (hp : p.2 ≠ 0) : gap S.m.H (S.gen c p) = 0 :=
  S.null.gap_pos_eq trivial (S.rot_ne hp)

lemma gen_rad (hp : p.2 ≠ 0) : rad (S.gen c p) ∈ Ioo 0 1 :=
  Ioo_subset_Ioo (by price) (by price) (S.null.rad_mem trivial (S.gen_gap hp))

lemma gen_good (hp : p.2 ≠ 0) : GoodAt 200500 S.exterior (S.gen c p) :=
  S.good_ext (S.gen_rad hp).2.le

lemma gen_dir (hp : p.2 ≠ 0) : dir (S.gen c p) = S.rot (c, p) := by
  rw [dir, gen, X.tail_cons]
  exact (S.null.ang_pos trivial (S.rot_ne hp)).trans (ang_of_mem (S.rot_unit hp))

lemma gen_time (hp : p.2 ≠ 0) (v : ℝ × X 3) :
    fderiv ℝ (S.gen c) p v 0 = v.1 := by
  have e : (fun p => S.gen c p 0) =ᶠ[𝓝 p] Prod.fst :=
    Eventually.of_forall (fun _ => X.cons_zero ..)
  exact variation_eq e v

def vec (c t : ℝ) (n v : X 3) := fderiv ℝ (S.gen c) (t, n) (0, v)

/-- Send angular variation forward by gen; measure the angular component
at the image point and apply the derivative of backward rotation. This
recovers the input variation (up to derivative of normalization). -/
lemma recover (c t : ℝ) (hn : n ≠ 0) (v : X 3) :
    fderiv ℝ ang n v =
      fderiv ℝ (horFlow .outer (S.m.g .outer) S.m.H t c) (S.rot (c, t, n))
        (fderiv ℝ dir (S.gen c (t, n)) (S.vec c t n v)) := by
  let f := horFlow .outer (S.m.g .outer) S.m.H c t
  have hf : CAt 1 f n := by
    change CAt _ (fun z => S.rot (c, t, z)) _
    est
  have hx : ret (S.gen c (t, n)) < 0 := ret_neg (S.gen_rad hn).1
  have e : (fun z => dir (S.gen c (t, z))) =ᶠ[𝓝 n] f :=
    (eventually_ne_nhds hn).mono (fun _ hz => S.gen_dir hz)
  have d := variation_eq e v
  rw [vec, d]
  exact (S.dss.horizon.diff_flow_symm S.two c t hn v).symm

/-- Full rank when restricting the angular variation to a transverse plane. -/
lemma kernel {v z : X 3} {s : ℝ} (hn : n ≠ 0) (one : z ⬝ᵥ n = 1) (tan : z ⬝ᵥ v = 0)
    (h : fderiv ℝ (S.gen c) (t, n) (s, v) = 0) : s = 0 ∧ v = 0 := by
  have ht : s = 0 := by
    have eq := S.gen_time (p := (t, n)) (c := c) hn (s, v)
    rw [h] at eq
    exact eq.symm
  subst s
  have dz : fderiv ℝ ang n v = 0 := by rw [S.recover c t hn, vec, h, clm_zero, clm_zero]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, v = a • n := by
    have il := inv_ne_zero (len_pos.mpr hn).ne'
    rw [fderiv_ang hn, smul_eq_zero_iff_right il, tanPart, sub_eq_zero] at dz
    exact ⟨_, dz.trans (smul_smul _ _ _)⟩
  subst v
  rw [dotProduct_smul, one, smul_eq_mul, mul_one] at tan
  exact ⟨rfl, by rw [tan, zero_smul]⟩

lemma gen_null (hp : p.2 ≠ 0) :
    Lightlike (S.exterior (S.gen c p)) dtCov (fderiv ℝ (S.gen c) p (1, 0)) := by
  rw [exterior, Model.phys, Cyl.phys, lightlike_smul (Real.exp_pos _)]
  obtain ⟨t, n⟩ := p
  let z := horLift .outer S.m.H c n
  let Z s := Ray.flow (S.m.g .outer) 0 c s z
  let Z' := Ray.rhs (S.m.g .outer) 0 t (Z t)
  have e (s) : S.gen c (s, n) = Ray.event s (Z s) :=
    congrArg (fun z => Ray.event s z) (S.dss.horizon.dflow_lift S.two c s hp).symm
  have hf := (S.dss.horizon.segment_lift S.two c t hp).flows
  have dZ : Moves Z t 1 (Z t) Z' := Moves.of_deriv hf.hasDerivAt
  have d := variation_eq (x := t) (Eventually.of_forall e) 1 (by est) (by unfold Ray.event; est)
  rw [d, e]
  exact hf.good.lightlike

lemma gen_normal (hp : p.2 ≠ 0) (w : ℝ × X 3) :
    (S.exterior (S.gen c p)).bil (fderiv ℝ (S.gen c) p (1, 0)) (fderiv ℝ (S.gen c) p w) = 0 := by
  let N := normal .outer S.m.H (S.gen c p)
  have hg := S.gen_good (c := c) hp
  have e : (fun p => gap S.m.H (S.gen c p)) =ᶠ[𝓝 p] (fun _ => 0) :=
    (continuousAt_snd.eventually (eventually_ne_nhds hp)).mono (fun _ => S.gen_gap)
  have hx := (S.gen_rad (c := c) hp).1
  have ortho (w) :
      (S.exterior (S.gen c p)).bil ((S.exterior (S.gen c p)).inv.mv N)
        (fderiv ℝ (S.gen c) p w) = 0 := by
    rw [hg.metricAt.isMetric.bil_inv_mv_left]
    have d := variation_eq e w (by est [S.null.reg_gap trivial hx])
    rwa [S.null.fderiv_gap (by decide) trivial hx, Side.sign, one_mul] at d
  have hN := S.exterior_null (S.gen_gap (c := c) hp)
  obtain ⟨a, _, ha⟩ := hg.temporal.bil_eq_zero hN.future (S.gen_null hp).future hN.ne (ortho _)
  rw [ha, Mat.bil_smul_left, ortho, smul_zero]

/-! ## Growth by echo and generator dynamics -/

/-- Physical section metric with angles labeled from the cut at c. -/
def sigma (c t : ℝ) (n v w : X 3) :=
  (S.exterior (S.gen c (t, n))).bil (S.vec c t n v) (S.vec c t n w)

lemma sigma_symm (c t : ℝ) (hn : n ≠ 0) (v w : X 3) :
    S.sigma c t n v w = S.sigma c t n w v := (S.gen_good hn).temporal.lorentz.symm.bil _ _

lemma sigma_scale (a : ℝ) (v : X 3) :
    S.sigma c t n (a • v) (a • v) = a * (a * S.sigma c t n v v) := by
  unfold sigma vec
  rw [show ((0, a • v) : ℝ × X 3) = a • (0, v) by simp,
    clm_smul, Mat.bil_smul_left, Mat.bil_smul_right]
  rfl

def rim (c : ℝ) := {x : X 4 | x 0 ∈ ({c} : Set ℝ) ∧ rad x - 1 ∈ Icc (-0.8) 0}

/-- Spatial metric uniformly positive: it can absorb σ pulled back by
dθ followed by a sufficiently small linear map A. -/
lemma spatial (c : ℝ) (n : X 3) :
    ∀ᶠ A : X 3 →L[ℝ] X 3 in 𝓝 0, ∀ x ∈ rim c, ∀ w : X 4, w 0 = 0 → w ≠ 0 →
      let v := A (fderiv ℝ dir x w)
      S.sigma c c n v v < (S.exterior x).bil w w := by
  let K := shell 4 ∩ {w | w 0 = 0}
  have hk : IsCompact (rim c ×ˢ K) :=
    (compact_rect isCompact_singleton isCompact_Icc).prod
      ((isCompact_shell 4).inter_right (isClosed_eq (by fun_prop) continuous_const))
  have e := hk.eventually_forall_of_forall_eventually (x₀ := (0 : X 3 →L[ℝ] X 3))
    (P := fun A p =>
      let v := A (fderiv ℝ dir p.1 p.2)
      S.sigma c c n v v < (S.exterior p.1).bil p.2 p.2) (by
      rintro ⟨x, w⟩ ⟨⟨-, hx⟩, hw, ht⟩
      change rad x - 1 ∈ _ at hx
      have hu : ret x < 0 := ret_neg (by price)
      have hg := S.good_ext (x := x) (by price)
      apply ContinuousAt.eventually_lt
      · unfold sigma vec; est
      · est [hg.smooth]
      · change S.sigma _ _ _ 0 0 < (S.exterior x).bil w w
        rw [sigma, vec, Prod.mk_zero_zero, clm_zero, Mat.bil_zero_left]
        exact hg.temporal.pos (ne_zero_of_mem_shell hw) ((dtCov_dot w).trans ht))
  filter_upwards [e] with A h x hx w ht hw
  have wk : ang w ∈ K := ⟨ang_mem hw, by change ang w 0 = 0; simp [ang, ht]⟩
  have hi := h (x, ang w) ⟨hx, wk⟩
  dsimp only at hi ⊢
  have ha := len_pos.mpr hw
  rw [← len_smul_ang w, clm_smul, clm_smul, S.sigma_scale,
    Mat.bil_smul_left, Mat.bil_smul_right]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hi ha) ha

lemma dir_echo (x : X 4) (T : ℝ) :
    fderiv ℝ dir (echo .outer T x) = fderiv ℝ dir x := by
  rw [echo_eq, ← fderiv_comp_add_right]
  unfold dir; simp

/-- Derivative of backward rotation, scaled by the inverse length-growth
factor for an echo of time T. Goes to zero (angular growth hypothesis). -/
def shrink (c T : ℝ) (n : X 3) := Real.exp (-S.m.c*T) •
  fderiv ℝ (horFlow .outer (S.m.g .outer) S.m.H (c+T) c) (S.rot (c, c+T, n))

lemma shrink_small (c : ℝ) (hn : n ≠ 0) :
    Tendsto (fun T => S.shrink c T n) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, C, _, bound⟩ := S.growth
  have e : Tendsto (fun T => C * Real.exp ((μ-S.m.c)*T)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hμ))).const_mul C
  apply squeeze_zero_norm' _ e
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [shrink, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    show (μ-S.m.c)*T = -S.m.c*T + μ*T by ring, Real.exp_add, mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa [abs_of_nonneg hT] using bound (c+T) c _ (S.rot_unit hn)

/-- Advance sufficiently many periods. Physical section metric, measured
on angular vectors based at n (time c), strictly increases. -/
lemma growth_metric (c : ℝ) (hn : len n = 1) :
    ∃ t ≥ c, ∀ v : X 3, n ⬝ᵥ v = 0 → v ≠ 0 →
      S.sigma c c n v v < S.sigma c t n v v := by
  have ne := ne_zero_of_mem_shell hn
  have he : Tendsto (fun k : ℤ => (k:ℝ)*S.m.L) atTop atTop :=
    Tendsto.atTop_mul_const S.dss.pos tendsto_intCast_atTop_atTop
  obtain ⟨k, hT, h⟩ := (he.eventually ((eventually_ge_atTop 0).and
    ((S.shrink_small c ne).eventually (S.spatial c n)))).exists
  let T := (k:ℝ)*S.m.L
  let t := c+T
  change 0 ≤ T at hT
  refine ⟨t, le_add_of_nonneg_right hT, ?_⟩
  intro v hv hv'
  let x := S.gen c (t, n)
  let w := S.vec c t n v
  have hr : rad x ∈ Ioo 0.24 0.26 := S.null.rad_mem trivial (S.gen_gap ne)
  have hw : w 0 = 0 := S.gen_time ne _
  have hm : echo .outer T x ∈ rim c := by
    constructor
    · rw [mem_singleton_iff, echo_time, Side.sign, one_mul]
      change c+T-T=c; ring
    · rw [rad_echo]; price only [hr]
  have hi := h _ hm w hw fun hz => hv' (S.kernel ne (dot_of_mem_shell hn) hv hz).2
  dsimp only at hi
  rw [dir_echo, shrink, smul_apply,
    ← S.recover c t ne v, fderiv_ang_of_mem hn, tanPart_of_dot hv] at hi
  have scale : S.exterior (echo .outer T x) = Real.exp (-2*S.m.c*T) • S.exterior x :=
    (S.dss.scale.int_mul k).phys_echo ((S.dss.periodic .outer).int_mul k) x
  rw [S.sigma_scale, ← mul_assoc, ← Real.exp_add,
    show -S.m.c*T + -S.m.c*T = -2*S.m.c*T by ring,
    scale, Mat.smul_bil] at hi
  exact lt_of_mul_lt_mul_left hi (Real.exp_pos _).le

/-! ## Raychaudhuri along an arbitrary generator -/

/-- Choose two angle coordinates giving an orthonormal frame at the cut. -/
structure Frame where
  z : ℝ
  n : X 3
  e : Fin 2 → X 3
  unit : len n = 1
  tangent (i) : n ⬝ᵥ e i = 0
  orth (i j) : S.sigma z z n (e i) (e j) = if i = j then 1 else 0

namespace Frame
open Coord

variable {S} (B : S.Frame)

def lin (v : X 2) := v 0 • B.e 0 + v 1 • B.e 1

lemma tangent_lin (v : X 2) : B.n ⬝ᵥ B.lin v = 0 := by
  simp [lin, dotProduct_add, B.tangent]

def plane (p : X 3) := B.n + B.lin (X.tail p)

lemma dot (p : X 3) : B.n ⬝ᵥ B.plane p = 1 := by
  rw [plane, dotProduct_add, B.tangent_lin, add_zero]
  exact dot_of_mem_shell B.unit

lemma plane_ne (p : X 3) : B.plane p ≠ 0 := by
  intro h
  have i := B.dot p
  rw [h, dotProduct_zero] at i
  exact zero_ne_one i

/-- Chart on horizon, with angular coordinates
from central projection of tangent plane measured in the frame. -/
def chart (p : X 3) := S.gen B.z (p 0, B.plane p)
def gram := sectionGram S.exterior B.chart

variable {k : ℕ∞}

@[local est] lemma plane_reg (p : X 3) : CAt k B.plane p := by unfold plane lin; est

lemma chart_reg (p : X 3) : CAt 3 B.chart p := by unfold chart; est; exact B.plane_ne p

lemma plane_d (p v : X 3) : fderiv ℝ B.plane p v = B.lin (X.tail v) := by
  unfold plane lin
  rw [(variation _ p v).velocity]; simp

lemma chart_d (p v : X 3) :
    fderiv ℝ B.chart p v =
      fderiv ℝ (S.gen B.z) (p 0, B.plane p) (v 0, B.lin (X.tail v)) := by
  unfold chart
  rw [(variation _ p v (by est; exact B.plane_ne p)).velocity, B.plane_d]

lemma good (p : X 3) : GoodAt 200500 S.exterior (B.chart p) := S.gen_good (B.plane_ne p)

lemma lin_zero : B.lin 0 = 0 := by simp [lin]

lemma lin_axis (i : Fin 2) : B.lin (axis (X 2) i) = B.e i := by
  fin_cases i <;> simp [lin]

lemma gram_bil (t : ℝ) (v w : X 2) :
    (B.gram (X.cons t 0)).bil v w = S.sigma B.z t B.n (B.lin v) (B.lin w) := by
  rw [gram, sectionGram, ← Mat.bil_slice, pullMetric, Mat.pull_bil,
    jac_mv, jac_mv, B.chart_d, B.chart_d, chart]
  simp only [plane, X.cons_zero, X.tail_cons, B.lin_zero, add_zero]
  rfl

lemma gram_apply (t : ℝ) (i j : Fin 2) :
    B.gram (X.cons t 0) i j = S.sigma B.z t B.n (B.e i) (B.e j) := by
  simpa [B.lin_axis] using B.gram_bil t (axis _ i) (axis _ j)

lemma gram_z : B.gram (X.cons B.z 0) = Mat.one 2 := by
  funext i j
  rw [B.gram_apply, B.orth, Mat.one_apply]

lemma ker_lin (v : X 2) (hv : B.lin v = 0) : v = 0 := by
  have i := B.gram_bil B.z v v
  rw [hv, B.gram_z, Mat.one_bil, sigma, vec, Prod.mk_zero_zero, clm_zero, Mat.bil_zero_left] at i
  exact dotProduct_self_eq_zero.mp i

lemma ker_chart (p v : X 3) (hv : fderiv ℝ B.chart p v = 0) : v = 0 := by
  rw [B.chart_d] at hv
  obtain ⟨ht, hx⟩ := S.kernel (B.plane_ne p) (B.dot p) (B.tangent_lin _) hv
  rw [← X.cons_tail v, ht, B.ker_lin _ hx, X.cons_zero_zero]

lemma axis_zero : axis (X 3) 0 = X.cons 1 0 := by funext i; fin_cases i <;> rfl

lemma null (p : X 3) : NullSlice S.exterior B.chart p := by
  apply NullSlice.of_injective (B.good p).temporal.lorentz
  · intro i
    rw [pd, pd, B.chart_d, B.chart_d, axis_zero, X.cons_zero, X.tail_cons, B.lin_zero]
    exact S.gen_normal (B.plane_ne p) _
  · exact (injective_iff_map_eq_zero _).mpr (B.ker_chart p)

lemma det_two (g : Mat 2) : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
  Matrix.det_fin_two _

lemma det_gt_one (g : Mat 2) (hg : (g - Mat.one 2).PosDef) : 1 < g.det := by
  have d (i : Fin 2) : 0 < g i i - 1 := by
    have ne : axis (X 2) i ≠ 0 := fun h => by simpa using congrFun h i
    simpa [Mat.one_apply] using hg.pos _ ne
  have hd := hg.det_pos
  rw [det_two] at hd
  change 0 < (g 0 0 - 1) * (g 1 1 - 1) - (g 0 1 - 0) * (g 1 0 - 0) at hd
  rw [sub_zero, sub_zero] at hd
  rw [det_two]
  price only [hd, d 0, d 1]

/-- Raychaudhuri from a strict area increase gives positive initial expansion. -/
lemma area_pos : 0 < pd 0 (fun p => (B.gram p).det) (X.cons B.z 0) := by
  obtain ⟨t, ht, hi⟩ := S.growth_metric B.z B.unit
  refine pd_det_sectionGram_pos ht uniqueDiffOn_univ (fun _ _ => trivial)
    (fun p _ => B.null p) (fun _ _ => (B.good _).metricAt.lower (by decide))
    (fun _ _ => B.chart_reg _) ?_ ?_
  · rintro _ _ p
    have hx := (S.gen_rad (p := (p 0, B.plane p)) (c := B.z) (B.plane_ne p)).2
    rw [S.vac_ext (x := B.chart p) hx.le (S.gen_gap (B.plane_ne p)).ge, Mat.zero_bil]
  change (B.gram _).det < (B.gram _).det
  rw [B.gram_z, Mat.det_one]
  apply det_gt_one
  rw [← B.gram_z]
  have symm (p) : (B.gram p).Symm := (B.null p).pos.symm
  refine ⟨(symm _).sub (symm _), fun v hv => ?_⟩
  rw [Mat.sub_bil, B.gram_bil, B.gram_bil]
  exact sub_pos.mpr (hi _ (B.tangent_lin _) (mt (B.ker_lin _) hv))

/-- Trace test: in this frame, σ has derivative of positive trace at the cut. -/
lemma sum_pos (a : Fin 2 → Fin 2 → ℝ)
    (ha : ∀ i j, HasDerivAt (fun t => S.sigma B.z t B.n (B.e i) (B.e j)) (a i j) B.z) :
    0 < a 0 0 + a 1 1 := by
  let D p := (B.gram p).det
  let z : X 3 := X.cons B.z 0
  have h : 0 < fderiv ℝ D z (axis (X 3) 0) := B.area_pos
  have hd : DifferentiableAt ℝ D z := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at h
    exact lt_irrefl _ h
  have d : HasDerivAt (fun t => D (X.cons t 0)) (fderiv ℝ D z (axis (X 3) 0)) B.z := by
    rw [axis_zero]
    exact (variation (fun t => D (X.cons t 0)) B.z 1).to_deriv
  have d' : HasDerivAt (fun t => D (X.cons t 0)) (a 0 0 + a 1 1) B.z := by
    simp only [D, det_two, B.gram_apply]
    simpa [B.orth] using! (((ha 0 0).mul (ha 1 1)).sub ((ha 0 1).mul (ha 1 0)))
  rwa [← d.unique d']

end Frame

/-! ## Cross a cut -/

/-- Corrected vacuum strip around the horizon at station time z. -/
structure Patch where
  z : ℝ
  b : ℝ
  small : b ∈ Ioo 0 1
  W : Set (X 4)
  open_W : IsOpen W
  mem {t : ℝ} {n : X 3} : |t-z| ≤ b → n ≠ 0 → S.gen z (t, n) ∈ W
  G : GField
  reg {x : X 4} : x ∈ W → GoodAt 200000 G x
  vac {x : X 4} : x ∈ W → ric G x = 0
  eq {x : X 4} : x ∈ W → 0 ≤ gap S.m.H x → G x = S.exterior x

lemma patch : Nonempty S.Patch := by
  -- Use the compact CH section at time zero as cut for crossing.
  let I := (fun n => S.put (0, n)) '' shell 3
  have hI : IsCompact I := (isCompact_shell 3).image_of_continuousOn (by
    intro n hn
    apply ContinuousAt.continuousWithinAt
    est
    exact ne_zero_of_mem_shell hn)
  have hn (n) (hn : n ∈ I) : ‖n‖ < 3 := by
    obtain ⟨n, hn, rfl⟩ := hn
    have h : len (S.put (0, n)) < 0.26 := (S.null.len_pos_mem trivial (ne_zero_of_mem_shell hn)).2
    exact (norm_le_len _).trans_lt (h.trans (by price))
  have hopen : IsOpen (rad ⁻¹' Ioo 0 1) := isOpen_Ioo.preimage continuous_rad
  have hd (x) (hx : rad x ∈ Ioo 0 1) : CAt 200500 (gap S.m.H) x :=
    S.null.reg_gap trivial hx.1
  obtain ⟨W, _, ho, hw, G, g⟩ := Control.cross (g := S.exterior) (t := 0) (k := 200500) (Λ := 0)
    (d := fun x => -gap S.m.H x) (by decide) hI hn hopen
    (by
      rintro _ ⟨n, hn, rfl⟩
      have hv : gap S.m.H (X.cons 0 (S.put (0, n))) = 0 :=
        S.null.gap_pos_eq trivial (ne_zero_of_mem_shell hn)
      exact ⟨Ioo_subset_Ioo (by price) (by price) (S.null.rad_mem trivial hv),
        neg_eq_zero.mpr hv⟩)
    (fun _ hx => (S.good_ext hx.2.le).smooth)
    (fun _ hx => (S.good_ext hx.2.le).temporal)
    (fun _ hx hv => by rw [zero_smul]; exact S.vac_ext hx.2.le (neg_nonpos.mp hv))
    (fun x hx => by est [hd x hx])
    (by
      intro x hx hv
      have e : (fun i => pd i (fun x => -gap S.m.H x) x) = -normal .outer S.m.H x := by
        funext i; rw [pd_neg, normal, Side.sign, one_smul]; rfl
      rw [e, Mat.mv_neg, neg_neg]
      exact S.exterior_null (neg_eq_zero.mp hv))
  -- Now step a little into the corrected vacuum neighborhood for the entry cut.
  have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ n ∈ shell 3, X.cons t (S.put (t, n)) ∈ W := by
    apply (isCompact_shell 3).eventually_forall_of_forall_eventually
    intro n hn
    have hc := near (fun p : ℝ × X 3 => X.cons p.1 (S.put p)) (0, n)
      (by est; exact ne_zero_of_mem_shell hn)
    exact hc.eventually (ho.eventually_mem (hw _ ⟨n, hn, rfl⟩))
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp e
  have hW : IsOpen (W ∩ {x | 0 < x 0}) :=
    ho.inter (isOpen_lt continuous_const (continuous_apply _))
  refine ⟨d/2, min (d/4) (1/2), by price, _, hW, ?_, G, ?_, ?_, ?_⟩
  · intro t n ht hn
    exact ⟨he (y := t) (by price) _ (S.rot_unit hn),
      by change 0 < X.cons t _ 0; rw [X.cons_zero]; price⟩
  · intro x hx
    exact ⟨(g x hx.1 hx.2).1.lower (by decide),
      (hW.eventually_mem hx).mono fun y hy => (g y hy.1 hy.2).2.1⟩
  · intro x hx
    rw [(g x hx.1 hx.2).2.2.1, zero_smul]
  · intro x hx hv
    exact (g x hx.1 hx.2).2.2.2 (neg_nonpos.mpr hv)

namespace Patch

variable {S} (P : S.Patch)

/-! ## DN entry -/

/-- Seed edge map: parametrization of CH. -/
def face (x : X 4) := S.gen P.z (P.z + 1 - uncY x, dir x)

lemma face_deriv (hx : ret x < 0) (v : X 4) :
    fderiv ℝ P.face x v =
      fderiv ℝ (S.gen P.z) (P.z + 1 - uncY x, dir x) (-(dy x ⬝ᵥ v), fderiv ℝ dir x v) := by
  unfold face
  rw [(variation _ x v (by est; exact ne_zero_of_mem_shell (len_dir hx))).velocity, zero_sub]

lemma face_gap (hx : ret x < 0) : gap S.m.H (P.face x) = 0 :=
  S.gen_gap (ne_zero_of_mem_shell (len_dir hx))

lemma face_mem (hx : ret x < 0) (hy : uncY x ∈ Icc (1-P.b) (1+P.b)) :
    P.face x ∈ P.W := P.mem (by price) (ne_zero_of_mem_shell (len_dir hx))

def seed : Seed where
  k := 190000
  two := by decide
  fin := by simp
  lo := 1-P.b
  hi := 1+P.b
  lt := by price only [P.small]
  g := P.G
  H := P.face
  P := fun _ => -dtCov
  data := by
    intro x hu hy
    have hx : ret x < 0 := by price
    have hn : dir x ≠ 0 := ne_zero_of_mem_shell (len_dir hx)
    have hm := P.face_mem hx hy
    have hg := P.reg hm
    refine ⟨by unfold face; est, by est, hg.metricAt.lower (by decide), ?_, ?_, ?_⟩
    · intro v
      rw [neg_dotProduct, dtCov_dot, P.face_deriv hx, S.gen_time hn, neg_neg]
    · intro v
      rw [P.eq hm (P.face_gap hx).ge, P.face_deriv hx, P.face_deriv hx, dy_K hx, dir_K hx,
        show ((-1, 0) : ℝ × X 3) = -(1, 0) by simp, clm_neg, Mat.bil_neg_left]
      exact neg_eq_zero.mpr (S.gen_normal hn _)
    · intro v huv hv
      rw [P.face_deriv hx] at hv
      obtain ⟨hyv, hd⟩ := S.kernel hn (dot_dir hx) (tangent_dir hx v) hv
      exact vector_ext hx ((neg_eq_zero.mp hyv).trans (dotProduct_zero _).symm)
        (by simp [huv]) (by simp [hd])

/-- Metric on the DN band, in the conformal convention. -/
def conf (x : X 4) := uncY x ^ 2 • pullMetric P.seed.F P.G x

lemma physical (hy : 0 < uncY x) : Opt.phys P.conf x = pullMetric P.seed.F P.G x := by
  rw [Opt.phys, conf, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hy.ne'), one_smul]

lemma cut_edge (hu : ret x = -1) (hy : uncY x = 1) : P.seed.Edge x :=
  ⟨hu, show uncY x ∈ Icc (1-P.b) (1+P.b) by price only [hy, P.small]⟩

lemma germ (hu : ret x = -1) (hy : uncY x = 1) :
    ∀ᶠ z in 𝓝 x,
      DNAt 180000 P.conf z ∧ JoinAt S P.conf P.z P.seed.F z := by
  have e := P.cut_edge hu hy
  have hm : P.seed.F x ∈ P.W := by rw [e.agree]; exact P.face_mem e.neg e.y
  have hb : uncY x ∈ Ioo (1-P.b) (1+P.b) := by price only [hy, P.small]
  filter_upwards [e.ready.ev, e.ready.reg.continuousAt.eventually (P.open_W.eventually_mem hm),
    (uncY_C (k := 0) e.neg).continuousAt.eventually (isOpen_Ioo.eventually_mem hb)] with z r hw hz
  have ys : P.seed.strip z := Ioo_subset_Icc_self hz
  have pos : 0 < uncY z := by price only [hz, P.small]
  have hx : ret z < 0 := r.neg
  have hg := (P.reg hw).metricAt
  have hf : CAt 190000 P.seed.F z := r.reg
  have hpull : MetricAt 180000 (pullMetric P.seed.F P.G) z :=
    (hg.lower (by decide)).pull (hf.lower (by decide)) r.det
  have sq := pow_pos pos 2
  refine ⟨⟨hpull.conformal (smooth _ (fun x => uncY x ^ 2) z) sq.ne',
    (r.form ys (P.reg hw).temporal.lorentz).smul sq, fun _ => ?_, fun he => (pos.ne' he).elim⟩,
    ⟨hf.lower (by decide), ?_, ?_, ?_⟩⟩
  · refine vac_congr ?_ (vac_pull (hg.lower (by decide)) (hf.lower (by decide)) r.det (P.vac hw))
    exact ((near uncY z).eventually (lt_mem_nhds pos)).mono (fun _ => P.physical)
  · intro hu; rw [(show P.seed.Edge z from ⟨hu, ys⟩).agree]
    exact P.face_gap hx
  · intro hu; rw [(show P.seed.Edge z from ⟨hu, ys⟩).agree]
    rfl
  · intro hv; rw [P.physical pos, pullMetric, P.eq hw hv]; rfl

lemma collar : ∃ r ∈ Ioo 0 1, DNOn 180000 P.conf (entry r) := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp
    (planar_guard (u := -1) (y := 1) (by price) (fun _ => P.germ))
  refine ⟨min (d/2) (1/2), by price, fun z hz => (@h (ret z, uncY z) ?_ z rfl rfl).1⟩
  change (ret z, uncY z) ∈ entry _ at hz
  rw [Prod.dist_eq]
  simp only [entry, mem_prod] at hz; dsimp; price

lemma join (hn : len n = 1) :
    dir (P.seed.F (cut n)) = n ∧
      ∀ᶠ x in 𝓝 (cut n), JoinAt S P.conf P.z P.seed.F x := by
  have hu : ret (cut n) = -1 := ret_projectBasic (by price) hn
  have hy : uncY (cut n) = 1 := uncY_projectBasic (by price) hn
  have hd : dir (cut n) = n := dir_projectBasic (by price) hn
  refine ⟨?_, (P.germ hu hy).mono fun _ => And.right⟩
  have ne : n ≠ 0 := ne_zero_of_mem_shell hn
  have f : P.seed.F (cut n) = P.face (cut n) := (P.cut_edge hu hy).agree
  rw [f, face, hy, add_sub_cancel_right, hd, S.gen_dir ne]
  exact (S.null.flow_self trivial ne).trans (ang_of_mem hn)

/-! ### Transfer the expansion -/

/-- Induced conformal section metric along CH is y²σ. -/
lemma sect_eq (e : P.seed.Edge x) {v w : X 3} (hv : dir x ⬝ᵥ v = 0) (hw : dir x ⬝ᵥ w = 0) :
    sect x (P.conf x) v w = uncY x ^ 2 * S.sigma P.z (P.z+1-uncY x) (dir x) v w := by
  have d {v : X 3} (hv : dir x ⬝ᵥ v = 0) :
      fderiv ℝ P.seed.F x (A x v) = S.vec P.z (P.z+1-uncY x) (dir x) v := by
    rw [e.agree_d (du_A e.neg hv)]
    change fderiv ℝ P.face _ _ = _
    rw [P.face_deriv e.neg, dy_A e.neg hv, dir_A e.neg hv, neg_zero]
    rfl
  rw [sect, conf, Mat.smul_bil, pull_bil, d hv, d hw, e.agree]
  have m : P.seed.H x ∈ P.W := P.face_mem e.neg e.y
  rw [P.eq m (P.face_gap e.neg).ge]
  rfl

/-- Comparison through first derivative, at cut y = 1. -/
lemma compare (hu : ret x = -1) (hy : uncY x = 1)
    {v w : X 3} (hv : dir x ⬝ᵥ v = 0) (hw : dir x ⬝ᵥ w = 0) :
    S.sigma P.z P.z (dir x) v w = sect x (P.conf x) v w ∧
    HasDerivAt (fun t => S.sigma P.z t (dir x) v w)
      (dSect P.conf x v w + 2 * sect x (P.conf x) v w) P.z := by
  constructor
  · simpa [hy] using (P.sect_eq (P.cut_edge hu hy) hv hw).symm
  have hx : ret x < 0 := by price
  let y t := P.z+1-t
  have y0 : y P.z = 1 := by unfold y; ring
  have yd : HasDerivAt y (-1) P.z := (hasDerivAt_id P.z).const_sub _
  have x0 : byY (dir x) (y P.z) = x := by rw [byY, y0, ← hu, ← hy, projectBasic_self hx]
  have hn := len_dir hx
  have reg : CAt 1 P.conf (byY (dir x) (y P.z)) := by
    rw [x0]; exact (P.germ hu hy).self_of_nhds.1.metric.reg.lower (by decide)
  have d : HasDerivAt (fun t => sheet P.conf (dir x) v w (y t) / y t ^ 2)
      (dSect P.conf x v w + 2 * sect x (P.conf x) v w) P.z := by
    have d := ((dsheet hn reg v w).comp _ yd).div (yd.pow 2) (by simp [y0])
    rw [Function.comp_apply, sheet, x0] at d
    simpa [y0, mul_comm _ (2 : ℝ)] using! d
  refine d.congr_of_eventuallyEq ?_
  have yb : y P.z ∈ Ioo (1-P.b) (1+P.b) := by price only [P.small, y0]
  filter_upwards [yd.continuousAt.eventually (isOpen_Ioo.eventually_mem yb)] with t yt
  have e : P.seed.Edge (byY (dir x) (y t)) := ⟨byY_u hn, by
    unfold Seed.strip; rw [byY_y hn]; exact Ioo_subset_Icc_self yt⟩
  rw [sheet, P.sect_eq e
    (by rwa [byY_dir hn]) (by rwa [byY_dir hn]), byY_y hn, byY_dir hn,
    show P.z+1-y t=t by unfold y; ring, mul_div_cancel_left₀ _ (by price only [yt, P.small])]

lemma expands (x : X 4) (hx : x ∈ base {(-1, 1)}) :
    Expands P.conf x := by
  change (ret x, uncY x) = _ at hx
  obtain ⟨hu, hy⟩ := Prod.mk.inj hx
  intro v w pair
  have unit := len_dir (x := x) (by price)
  let E := ![v, w]
  have ht (i) : dir x ⬝ᵥ E i = 0 := by fin_cases i; exact pair.tan₁; exact pair.tan₂
  have eq (i j) := P.compare hu hy (ht i) (ht j)
  have orth (i j) : S.sigma P.z P.z (dir x) (E i) (E j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j
    · exact (eq 0 0).1.trans pair.norm₁
    · exact (eq 0 1).1.trans pair.orth
    · rw [S.sigma_symm _ _ (ne_zero_of_mem_shell unit)]
      exact (eq 0 1).1.trans pair.orth
    · exact (eq 1 1).1.trans pair.norm₂
  let B : S.Frame := ⟨P.z, dir x, E, unit, ht, orth⟩
  have h := B.sum_pos
    (fun i j => dSect P.conf x (E i) (E j) + 2 * sect x (P.conf x) (E i) (E j))
    (fun i j => (eq i j).2)
  dsimp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [pair.norm₁, pair.norm₂] at h
  rw [chiTrace, hy]
  price only [h]

end Patch
end

/-- Double null entry band, matching across the cut. -/
public theorem entry (S : Station) :
    ∃ (r t : ℝ) (h : GField) (F : X 4 → X 4),
      r ∈ Ioo 0 1 ∧ Opt.DNOn 180000 h (Opt.entry r) ∧
      (∀ x ∈ base {(-1, 1)}, Opt.Expands h x) ∧
      ∀ n, len n = 1 →
        Opt.dir (F (cut n)) = n ∧ ∀ᶠ x in 𝓝 (cut n), JoinAt S h t F x := by
  obtain ⟨P⟩ := S.patch
  obtain ⟨r, hr, h⟩ := P.collar
  exact ⟨r, P.z, P.conf, P.seed.F, hr, h, P.expands, fun _ => P.join⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Station
