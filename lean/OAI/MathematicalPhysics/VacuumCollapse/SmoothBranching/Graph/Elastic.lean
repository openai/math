module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.Ambient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Elastic height scaling: ambient Hamiltonian and blow-up

We work in a gauge with a center radius function and a positive scale.
The Hamiltonian in these variables is determined by causal support
on the unit sphere, on the range of heights of interest. Here we
give the extension used for the graph transform.

We also describe the convergence to the effective linear model as the
scale shrinks. This uses only an estimate for the residual at the
center (along with weak assumptions such as convergence of scaling
profiles); it does not require travel or rate estimates for the
perturbed metric. A separate (higher precision) test for the upper
barrier enables trapping even without strict contact decay.

Key lemmas:

* `Gauge.elastic_support`, `Gauge.elastic_cd_sphere` (for `Gauge.Valid`),
  `Gauge.elastic_cd` (global),
* `Gauge.elastic_res` (for barrier tests),
* `res_negligible` (residual stability),
* `Gauge.Blowup.tends` and `Gauge.Blowup.slow` for the convergence.

See Ai and Aj. Also used in tracking (Ak).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set _root_.Filter World

open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => ℝ × V 3
local notation "Y" => ℝ × Slope
local notation "Q" => ℝ × V 3 × HJ.Fiber (V 3)
local notation "Met" => V 4 → Mat 4 4

namespace Elastic

open HJ HJ.Ambient

/-- Smooth lower clip of the radius; used only to extend the Hamiltonian. -/
def clip (r : ℝ) :=
  rim / 2 + Real.smoothTransition ((r - rim / 2) / (rim / 2)) * (r - rim / 2)

lemma clip_pos (r : ℝ) : 0 < clip r := by
  have hr : 0 < rim / 2 := half_pos rim_pos
  unfold clip
  rcases le_total r (rim / 2) with hh | hh
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hr.le), zero_mul, add_zero]
    exact hr
  · exact add_pos_of_pos_of_nonneg hr
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hh))

lemma clip_eq {r : ℝ} (h : rim ≤ r) : clip r = r := by
  rw [clip, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  exact (le_div_iff₀ (half_pos rim_pos)).mpr (by rarith [h])

lemma clip_cd : ContDiff ℝ ∞ clip := by
  have h := contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((h.sub contDiff_const).div_const _)).mul (h.sub contDiff_const))

def coord (q : Q) : X := (q.1, q.2.1)
def project (q : Q) : Q := (q.1, angle q.2.1, q.2.2)
def cut (j : Jet) : Jet := (j.1, clip j.2.1, j.2.2)
def pair (f : X → ℝ) (x : X) : Y := (f x, fderiv ℝ f x)

/-- Negative of the change in the radial jet induced by height
and scaled angular derivative. -/
def delta (τ : ℝ) (l : Y × Fiber (V 3)) : Y :=
  (l.1.1 * l.2.1, l.2.1 • l.1.2 + (l.1.1 * τ⁻¹) • (l.2.2.comp (.snd ..)))

def variation (τ : ℝ) (scale : X → ℝ) (q : Q) : Y :=
  delta τ (pair scale (coord q), q.2.2)

def jet (s : Gauge) (τ : ℝ) (q : Q) : Jet :=
  (coord q, pair s.center (coord q) - variation τ s.scale q)

def core (s : Gauge) (g : Met) (τ : ℝ) (q : Q) : ℝ :=
  speed g (cut (jet s τ q)) / s.scale (coord q)

def extra (K τ : ℝ) (q : Q) : ℝ :=
  K * err q.2.1 * q.2.2.1 + τ⁻¹ * q.2.2.2 (beta q.2.1)

end Elastic

open HJ.Ambient Elastic

namespace Gauge

/-- Extended HJ Hamiltonian for a height gauge. On the sphere and
when the radius is in range it computes the scaled support function
as in `Gauge.Valid`. Off the sphere it incorporates the artificial
angular and height adjustments, cf. `HJ.Ambient`. -/
def elastic (s : Gauge) (g : Met) (K τ : ℝ) (q : Q) : ℝ :=
  chi q.2.1 * core s g τ (project q) - extra K τ q

def shift (s : Gauge) (t : ℝ) : Gauge where
  center := HJ.shift t s.center
  scale := HJ.shift t s.scale

lemma elastic_shift (s : Gauge) (g : Met) (K τ a : ℝ) :
    HJ.shift a (s.elastic g K τ) =
      (s.shift a).elastic (fun p => g (tx a 0 + p)) K τ := by
  have core_eq (q : Q) :
      core s g τ (a + q.1, q.2) =
      core (s.shift a) (fun p => g (tx a 0 + p)) τ q := by
    have he : cut (jet s τ (a + q.1, q.2)) = cut (jet (s.shift a) τ q) + ((a, 0), 0, 0) := by
      simp only [cut, jet, variation, pair, coord, shift, HJ.fderiv_shift, Prod.mk_add_mk,
        add_zero]
      rw [add_comm q.1 a]
      rfl
    rw [core, he, speed_shift (g' := fun p => g (tx a 0 + p)) (fun p => by rw [add_comm])]
    rfl
  funext q
  change chi _ * core s g τ (a + (project q).1, (project q).2) - _ = _
  rw [core_eq (project q)]
  rfl

variable {s : Gauge} {g : Met} {K τ : ℝ} {q : Q}

lemma elastic_conformal {g' : Met} (h : ∀ p, ∃ c > (0 : ℝ), g' p = c • g p) :
    s.elastic g' K τ = s.elastic g K τ := by
  funext q
  unfold elastic core
  rw [speed_conformal h]

private lemma elastic_off (hh : chi q.2.1 = 0) :
    s.elastic g K τ q = -(K * err q.2.1 * q.2.2.1) := by
  rw [elastic, hh, zero_mul, zero_sub, extra, beta_zero hh, map_zero, mul_zero, add_zero]

lemma elastic_reg (hp : 0 < τ) (hc : ContDiff ℝ 1 (s.elastic g K τ)) :
    HJ.Reg τ (s.elastic g K τ) := by
  refine ⟨hp, hc, fun t x hx z p => ?_⟩
  have hh := chi_far ((by norm_num : (2 : ℝ) ≤ 8).trans hx)
  rw [elastic_off (q := (t, x, z, p)) hh, elastic_off (q := (t, x, z, 0)) hh]

lemma project_eq (hq : rad q.2.1 = 1) : project q = q := by
  rw [project, angle_eq hq]

lemma elastic_core (hq : rad q.2.1 = 1) :
    s.elastic g K τ q = core s g τ q := by
  rw [elastic, chi_eq_one hq, project_eq hq, one_mul, extra,
    err_zero.mpr hq, beta_eq_zero hq, map_zero, mul_zero, mul_zero, zero_mul, add_zero, sub_zero]

lemma elastic_jet (hq : rad q.2.1 = 1) (hr : rim ≤ s.radius q.1 q.2.1 q.2.2.1) :
    s.elastic g K τ q = speed g (jet s τ q) / s.scale (coord q) := by
  have hh : rim ≤ (jet s τ q).2.1 := hr
  rw [elastic_core hq, core, cut, clip_eq hh]

lemma elastic_retract (q : Q) :
    s.elastic g K τ q =
      chi q.2.1 * s.elastic g K τ (project q) - extra K τ q := by
  rw [elastic_core (q := project q) (rad_angle _)]
  rfl

variable {t z : ℝ} {x : V 3}

lemma elastic_zero_momentum (t x z) :
    s.elastic g K τ (t, x, z, 0) =
      chi x * s.elastic g K τ (t, angle x, z, 0) - K * err x * z := by
  rw [elastic_retract, extra]
  simp only [zero_apply, mul_zero, add_zero]
  rfl

lemma elastic_res (hx : rad x = 1) (hr : rim ≤ s.radius t x z)
    (hc : DifferentiableAt ℝ s.center (t, x)) (hs : DifferentiableAt ℝ s.scale (t, x)) :
    s.elastic g K τ (t, x, z, 0) = Aj.res (speed g)
      (fun y => s.radius y.1 y.2 z) (t, x) / s.scale (t, x) := by
  have eq : (fun y : X => s.radius y.1 y.2 z) = s.center - z • s.scale := by
    funext y
    rw [radius, mul_comm]
    rfl
  rw [elastic_jet (q := (t, x, z, 0)) hx hr, Aj.res]
  have he : fderiv ℝ (fun y : X => s.radius y.1 y.2 z) (t, x) =
      fderiv ℝ s.center (t, x) - z • fderiv ℝ s.scale (t, x) := by
    rw [eq, fderiv_sub hc (hs.const_smul z), fderiv_const_smul_field]
    rfl
  simp only [jet, variation, delta, ContinuousLinearMap.zero_comp, smul_zero, add_zero, he]
  rfl

/-! ### Geometry -/

open RadGraph

private lemma strict {m : Mat 4 4} {r : ℝ} {j : Slope} {f : ℝ} {w v : V 4}
    (hs : Sliced m) (hr : 0 < r) (ho : Optimal m x r j f w)
    (ht : v 0 = 1) (hv : bil m v v < 0) :
    -f < normal x r j ⬝ᵥ v := by
  let u (a : ℝ) := v - a • tx 0 (angle x)
  have cu : Continuous u := continuous_const.sub (continuous_id.smul continuous_const)
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), bil m (u a) (u a) < 0 := by
    have h : bil m (u 0) (u 0) < 0 := by simpa only [u, zero_smul, sub_zero] using hv
    exact (continuous_const.bil cu cu).continuousWithinAt (gt_mem_nhds h)
  obtain ⟨a, ha, h⟩ := ((eventually_mem_nhdsWithin).and ev).exists
  have he : u a 0 = 1 := by
    change v 0 - a • tx 0 (angle x) 0 = 1
    rw [ht, tx_zero, smul_zero, sub_zero]
  have hl := ho.le (hs.causal_iff.mpr ⟨h.le, he.ge.trans' zero_le_one⟩)
  rw [he, mul_one] at hl
  unfold u at hl
  rw [dotProduct_sub, dotProduct_smul, normal_ray _ hr, smul_eq_mul, mul_one] at hl
  exact hl.trans_lt (sub_lt_self _ ha)

/-- Equation by geometric velocities; strict version for timelike tests. -/
lemma elastic_support [SpeedAPI] (K τ : ℝ) (p : V 3 →L[ℝ] ℝ)
    (hx : rad x = 1) (hr : rim ≤ s.radius t x z)
    (hc : ContDiffAt ℝ 1 s.center (t, x)) (hd : ContDiffAt ℝ 1 s.scale (t, x))
    (hp : 0 < s.scale (t, x)) (hm : Sliced (g (s.place t x z))) :
    let b := s.place t x z
    let ℓ := fun v => fderiv ℝ s.height b v - τ⁻¹ * p (fderiv ℝ base b v).2
    let H := s.elastic g K τ (t, x, z, p)
    IsGreatest (ℓ '' {v | (Cone.ofSlice (g b)).causal v ∧ v 0 = 1}) H ∧
    ∀ v, v 0 = 1 → bil (g b) v v < 0 → ℓ v < H := by
  rw [elastic_jet (q := (t, x, z, p)) hx hr]
  intro b ℓ
  let r := s.radius t x z
  let j : Slope := fderiv ℝ s.center (t, x) -
    (z • fderiv ℝ s.scale (t, x) + (s.scale (t, x) * τ⁻¹) • p.comp (.snd ..))
  have hpos : 0 < r := rim_pos.trans_le hr
  have hb : Graph.place (t, x) r = b := by
    rw [Graph.place, angle_eq hx]
    rfl
  have ho := optimal (g := g) (q := (t, x)) hpos (by rw [hb]; exact hm) j
  rw [hb] at ho
  have eq (v) : ℓ v = -(normal x r j ⬝ᵥ v) / s.scale (t, x) := by
    have he : base b = (t, x) := base_place hx hpos
    have hz : s.height b = z := height_place hx hpos hp.ne'
    have h := fderiv_height (s := s) (p := b)
      (hb ▸ place_ne (t, x) hpos) (he.symm ▸ hc) (he.symm ▸ hd) (he.symm ▸ hp.ne') v
    rw [hz, he] at h
    have n := normal_eq (t, x) hpos j v
    rw [hb] at n
    apply (eq_div_iff hp.ne').mpr
    rw [n]
    simp only [j, sub_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ℓ]
    rarith [h]
  refine ⟨⟨⟨_, ⟨ho.causal, ho.time⟩, ?_⟩, ?_⟩, fun v ht hv => ?_⟩
  · rw [eq, ho.eq, neg_neg]
    rfl
  · rintro _ ⟨v, ⟨hc', ht⟩, rfl⟩
    have le := ho.le hc'
    rw [ht, mul_one] at le
    rw [eq]
    exact div_le_div_of_nonneg_right (neg_le.mp le) hp.le
  · rw [eq]
    exact div_lt_div_of_pos_right (neg_lt.mp (strict hm hpos ho ht hv)) hp

/-- For a solution in this gauge, the resulting graph has zero speed
on the sphere (pointwise result). -/
lemma speed_zero [SpeedAPI] {u : ℝ × V 3 → HJ.Fiber (V 3)}
    (hu : HJ.SolAt τ (s.elastic g K τ) u (t, x))
    (hx : rad x = 1) (hr : rim ≤ (s.front u).r (t, x))
    (hc : DifferentiableAt ℝ s.center (t, x)) (hd : DifferentiableAt ℝ s.scale (t, x))
    (hp : s.scale (t, x) ≠ 0) (hm : Sliced (g ((s.front u).pt (t, x)))) :
    speed g ((s.front u).jet (t, x)) = 0 := by
  let y := (t, x)
  let q : Q := (t, x, u y)
  let H := s.elastic g K τ q
  let r := (s.front u).r y
  let j : Slope := fderiv ℝ s.center y -
    ((u y).1 • fderiv ℝ s.scale y + (s.scale y * τ⁻¹) • (u y).2.comp (.snd ..))
  have eq : H = speed g (y, r, j) / s.scale y := elastic_jet (q := q) hx hr
  let d := fderiv ℝ (s.front u).r y - j
  have dc : ∀ v, angle y.2 ⬝ᵥ v = 0 → d (1, v) = -(H * s.scale y) := by
    intro v _
    have h := (hc.hasFDerivAt.sub (hd.hasFDerivAt.mul hu)).fderiv
    change fderiv ℝ (s.front u).r y =
      fderiv ℝ s.center y - (s.scale y •
      (H • ContinuousLinearMap.fst ℝ ℝ (V 3) + τ⁻¹ • (u y).2.comp (.snd ..)) +
      (u y).1 • fderiv ℝ s.scale y) at h
    simp only [d, j, h, smul_add, sub_sub_sub_cancel_left, sub_apply, add_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', mul_one]
    rarith
  have hs : Sliced (g (Graph.place y r)) := by
    unfold r
    rwa [place_pt (q := y) _ hx]
  have h := speed_add (rim_pos.trans_le hr) hs j d _ dc
  have he : H * s.scale y = speed g (y, r, j) := (eq_div_iff hp).mp eq
  rw [he, add_neg_cancel, show j + d = fderiv ℝ (s.front u).r y from add_sub_cancel ..] at h
  exact h

end Gauge

variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}
variable {g g' : ι → V 4 → Mat 4 4} {g₀ : V 4 → Mat 4 4}
variable {f f' : ι → (ℝ × V 3) → ℝ} {f₀ : (ℝ × V 3) → ℝ}

private lemma step (hk : k ≤ ∞) : k + 1 ≤ ∞ := add_le_add_left hk _

private lemma fin (hk : k ≤ ∞) : k ≠ ω := (hk.trans_lt (by decide)).ne

/-! ### Stability of speed and residual -/

namespace Elastic

def loc (j : Jet) : V 4 := place j.1 j.2.1

def readout (g : Met) (j : Jet) : Mat 4 4 × V 3 × Y :=
  (g (loc j), j.1.2, j.2)

lemma pair_tends {y} (h : TendsCAt (k + 1) l f f₀ y) :
    TendsCAt k l (fun i => pair (f i)) (pair f₀) y :=
  (h.of_le le_self_add).prodMk (h.fderiv_right le_rfl)

variable {j : Jet}

lemma loc_cd (hx : j.1.2 ≠ 0) : ContDiffAt ℝ k loc j :=
  (place_cd hx j.2.1).comp j (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma readout_tends (hx : j.1.2 ≠ 0) (h : TendsCAt k l g g₀ (loc j)) :
    TendsCAt k l (fun i => readout (g i)) (readout g₀) j :=
  ((loc_cd hx).tendsCAt.andThen h).prodMk (tendsCAt_fst.snd.prodMk tendsCAt_snd)

end Elastic

section Stability

variable [SpeedAPI] {c : ι → ℝ}

lemma speed_tends {j : Jet} (hk : k ≤ ∞) (hx : j.1.2 ≠ 0) (hr : 0 < j.2.1)
    (hs : Sliced (g₀ (loc j))) (h : TendsCAt k l g g₀ (loc j)) :
    TendsCAt k l (fun i => speed (g i)) (speed g₀) j :=
  (readout_tends hx h).post (speedAt_cd hk hs hx hr _)

lemma speed_negligible {j : Jet} (hk : k ≤ ∞) (hx : j.1.2 ≠ 0) (hr : 0 < j.2.1)
    (hs : Sliced (g₀ (loc j))) (h : TendsCAt k l g g₀ (loc j))
    (h' : TendsCAt k l g' g₀ (loc j))
    (hd : TendsCAt k l (fun i x => c i • (g i x - g' i x)) (fun _ => 0) (loc j)) :
    TendsCAt k l (fun i z => c i • (speed (g i) z - speed (g' i) z)) (fun _ => 0) j := by
  have d : TendsCAt k l (fun i z => c i • (readout (g i) z - readout (g' i) z))
      (fun _ => 0) j := by
    refine (((loc_cd hx).tendsCAt.andThen hd).prodMk (tendsCAt_fixed (c := (0 : V 3 × Y)))).congr
      (.of_forall fun _ => ?_) .rfl
    rw [readout, readout, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
  simpa only [map_zero] using! (readout_tends hx h').smul_sub_post (readout_tends hx h) d
    (speedAt_cd (step hk) hs hx hr _).tendsCAt le_rfl (fin hk)

/-- Comparing two residuals, at arbitrary scale. -/
lemma res_negligible {y : X} (hk : k ≤ ∞) (hx : y.2 ≠ 0) (hr : 0 < f₀ y)
    (hs : Sliced (g₀ (place y (f₀ y))))
    (hf : TendsCAt (k + 1) l f f₀ y) (hf' : TendsCAt (k + 1) l f' f₀ y)
    (df : TendsCAt (k + 1) l (fun i z => c i • (f i z - f' i z)) (fun _ => 0) y)
    (hg : TendsCAt k l g g₀ (place y (f₀ y))) (hg' : TendsCAt (k + 1) l g' g₀ (place y (f₀ y)))
    (dg : TendsCAt k l (fun i x => c i • (g i x - g' i x)) (fun _ => 0) (place y (f₀ y))) :
    TendsCAt k l (fun i z => c i •
      (Aj.res (speed (g i)) (f i) z - Aj.res (speed (g' i)) (f' i) z)) (fun _ => 0) y := by
  have J := tendsCAt_id.prodMk (pair_tends hf)
  have J' := tendsCAt_id.prodMk (pair_tends hf')
  have d : TendsCAt k l (fun i z =>
      c i • ((z, pair (f i) z) - (z, pair (f' i) z))) (fun _ => (0 : Jet)) y := by
    refine ((tendsCAt_fixed (c := (0 : X))).prodMk (pair_tends df)).congr ?_ ?_
    · filter_upwards [hf.eventually_differentiableAt le_add_self,
        hf'.eventually_differentiableAt le_add_self] with ⟨i, z⟩ h h'
      rw [Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
      congr 1
      change pair (c i • (f i - f' i)) z = _
      simp only [pair, fderiv_const_smul_field, Pi.smul_apply, fderiv_sub h h']
      rfl
    · exact .of_forall fun _ => by dsimp only; rw [pair, fderiv_fun_const]; rfl
  let j : Jet := (y, pair f₀ y)
  have change_metric := J.andThen (speed_negligible (j := j) hk hx hr hs hg
    (hg'.of_le le_self_add) dg)
  have change_graph := J'.smul_sub_post J d
    (speed_tends (j := j) (step hk) hx hr hs hg') le_rfl (fin hk)
  simpa only [map_zero, zero_add, ← smul_add, sub_add_sub_cancel] using!
    change_metric.add change_graph

end Stability

/-! ### The jet map -/

namespace Elastic

lemma coord_cd : ContDiff ℝ k coord :=
  contDiff_fst.prodMk contDiff_snd.fst

lemma project_cd {q : Q} (hq : q.2.1 ≠ 0) : ContDiffAt ℝ k project q :=
  contDiffAt_fst.prodMk (((contDiffAt_angle hq).comp q contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)

lemma cut_eq {j : Jet} (hj : rim ≤ j.2.1) : cut j = j := by
  rw [cut, clip_eq hj]

lemma cut_cd : ContDiff ℝ ∞ cut :=
  contDiff_fst.prodMk ((clip_cd.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

lemma delta_cd (τ : ℝ) : ContDiff ℝ k (delta τ) :=
  (contDiff_fst.fst.mul contDiff_snd.fst).prodMk <|
    (contDiff_snd.fst.smul contDiff_fst.snd).add
      ((contDiff_fst.fst.mul contDiff_const).smul (contDiff_snd.snd.clm_comp contDiff_const))

lemma extra_cd (K τ : ℝ) : ContDiff ℝ ∞ (extra K τ) :=
  ((contDiff_const.mul (contDiff_err.comp contDiff_snd.fst)).mul contDiff_snd.snd.fst).add
    (contDiff_const.mul (contDiff_snd.snd.snd.clm_apply (contDiff_beta.comp contDiff_snd.fst)))

lemma pair_smul (a : ℝ) (F : X → ℝ) (y : X) :
    pair (fun z => a • F z) y = a • pair F y := by
  change pair (a • F) y = _
  rw [pair, fderiv_const_smul_field]
  rfl

lemma variation_smul (τ a : ℝ) (F : X → ℝ) (q : Q) :
    variation τ (fun z => a • F z) q = a • variation τ F q := by
  simp only [variation, pair_smul, delta, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]
  rw [smul_comm _ a, smul_smul a (_ * τ⁻¹), smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]

lemma variation_zero (τ : ℝ) (q : Q) :
    variation τ (fun _ => 0) q = 0 := by
  simpa only [zero_smul] using variation_smul τ 0 (fun _ => 0) q

variable {q : ℝ × V 3 × HJ.Fiber (V 3)} {s : ι → Gauge} {s₀ : Gauge}

lemma variation_tends (τ : ℝ) (h : TendsCAt (k + 1) l f f₀ (coord q)) :
    TendsCAt k l (fun i => variation τ (f i)) (variation τ f₀) q :=
  ((coord_cd.contDiffAt.tendsCAt.andThen (pair_tends h)).prodMk tendsCAt_snd.snd).post
    (delta_cd τ).contDiffAt

lemma jet_tends (τ : ℝ)
    (hc : TendsCAt (k + 1) l (fun i => (s i).center) s₀.center (coord q))
    (hs : TendsCAt (k + 1) l (fun i => (s i).scale) s₀.scale (coord q)) :
    TendsCAt k l (fun i => jet (s i) τ) (jet s₀ τ) q :=
  coord_cd.contDiffAt.tendsCAt.prodMk
    ((coord_cd.contDiffAt.tendsCAt.andThen (pair_tends hc)).sub (variation_tends τ hs))

lemma core_cd [SpeedAPI] (hk : k ≤ ∞) (τ : ℝ) (hq : q.2.1 ≠ 0)
    (hc : ContDiffAt ℝ (k + 1) s₀.center (coord q)) (hs : ContDiffAt ℝ (k + 1) s₀.scale (coord q))
    (hp : 0 < s₀.scale (coord q))
    (hg : ContDiffAt ℝ k g₀ (loc (cut (jet s₀ τ q)))) (hm : Sliced (g₀ (loc (cut (jet s₀ τ q))))) :
    ContDiffAt ℝ k (core s₀ g₀ τ) q := by
  have h := (jet_tends (s := fun _ => s₀) (s₀ := s₀) (l := (⊤ : Filter Unit)) τ
    hc.tendsCAt hs.tendsCAt).contDiffAt
  have hh : ContDiffAt ℝ k (speed g₀) (cut (jet s₀ τ q)) :=
    (speed_tends (l := (⊤ : Filter Unit)) (j := cut (jet s₀ τ q)) hk hq (clip_pos _)
      hm hg.tendsCAt).contDiffAt
  exact (hh.comp q ((cut_cd.of_le hk).contDiffAt.comp q h)).div
    ((hs.of_le le_self_add).comp q coord_cd.contDiffAt) hp.ne'

end Elastic

private lemma ne {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

namespace Gauge

section Cd

variable [SpeedAPI] {s : Gauge}

lemma elastic_cd_sphere (hk : k ≤ ∞) (K τ : ℝ) {t x z} (p : V 3 →L[ℝ] ℝ)
    (hx : rad x = 1) (hr : rim ≤ s.radius t x z)
    (hc : ContDiffAt ℝ (k + 1) s.center (t, x)) (hs : ContDiffAt ℝ (k + 1) s.scale (t, x))
    (hp : 0 < s.scale (t, x))
    (hg : ContDiffAt ℝ k g₀ (s.place t x z)) (hm : Sliced (g₀ (s.place t x z))) :
    ContDiffAt ℝ k (s.elastic g₀ K τ) (t, x, z, p) := by
  let q : Q := (t, x, z, p)
  have eq : loc (cut (jet s τ q)) = s.place t x z := by
    rw [cut_eq hr]
    change Graph.place (t, x) _ = _
    rw [Graph.place, angle_eq hx]
    rfl
  have cd : ContDiffAt ℝ k (core s g₀ τ) (project q) := by
    rw [project_eq (q := q) hx]
    exact core_cd hk τ (ne hx) hc hs hp (eq.symm ▸ hg) (eq.symm ▸ hm)
  exact (((contDiff_chi.of_le hk).contDiffAt.comp q contDiffAt_snd.fst).mul
    (cd.comp q (project_cd (ne hx)))).sub ((extra_cd K τ).of_le hk).contDiffAt

lemma elastic_cd (hk : k ≤ ∞) (K τ : ℝ)
    (hc : ∀ y, rad y.2 = 1 → ContDiffAt ℝ (k + 1) s.center y)
    (hs : ∀ y, rad y.2 = 1 → ContDiffAt ℝ (k + 1) s.scale y)
    (hp : ∀ y, rad y.2 = 1 → 0 < s.scale y)
    (hg : ContDiff ℝ k g₀) (hm : ∀ b, Sliced (g₀ b)) :
    ContDiff ℝ k (s.elastic g₀ K τ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have h : rad (coord (project q)).2 = 1 := rad_angle _
  have cd := core_cd (q := project q) hk τ (ne h) (hc _ h) (hs _ h) (hp _ h)
    hg.contDiffAt (hm _)
  exact (contDiffAt_chi_smul hk contDiffAt_snd.fst (fun hx => cd.comp q
    (project_cd hx))).sub ((extra_cd K τ).of_le hk).contDiffAt

end Cd

/-! ### Blow-up limit -/

/-- Conditions for convergence of the Hamiltonian to its linear model.
For the center only the rescaled residual has to tend to zero, not the
rescaled difference from the limiting graph. -/
structure Blowup {ι : Type*} (k : ℕ∞ω) (l : Filter ι) (s : ι → Gauge) (g : ι → Met)
    (Γ : RadGraph) (g₀ : Met) (L : X → ℝ) (d : ι → ℝ) : Prop where
  le : k ≤ ∞
  width (y : X) : rad y.2 = 1 → rim < Γ.r y
  pos (y : X) : rad y.2 = 1 → 0 < L y
  sliced (y : X) : rad y.2 = 1 → Sliced (g₀ (Γ.pt y))
  small : Tendsto d l (𝓝[>] 0)
  metric (y : X) : rad y.2 = 1 → TendsCAt (k + 1) l g g₀ (Γ.pt y)
  center (y : X) : rad y.2 = 1 → TendsCAt (k + 1) l (fun i => (s i).center) Γ.r y
  scale (y : X) : rad y.2 = 1 →
    TendsCAt (k + 1) l (fun i x => (d i)⁻¹ • (s i).scale x) L y
  residual (y : X) : rad y.2 = 1 →
    TendsCAt k l (fun i x => (d i)⁻¹ • Aj.res (speed (g i)) (s i).center (Aj.proj x))
      (fun _ => 0) y

variable {s : ι → Gauge} {Γ : RadGraph} {L : (ℝ × V 3) → ℝ} {d : ι → ℝ}
variable {q : ℝ × V 3 × HJ.Fiber (V 3)}

namespace Blowup

variable (h : Blowup k l s g Γ g₀ L d)
include h

lemma nonzero : ∀ᶠ i in l, d i ≠ 0 :=
  (h.small.eventually eventually_mem_nhdsWithin).mono fun i hi => (show 0 < d i from hi).ne'

lemma scale_zero (y) (hy : rad y.2 = 1) :
    TendsCAt (k + 1) l (fun i => (s i).scale) (fun _ => 0) y :=
  ((tendsCAt_const (h.small.mono_right nhdsWithin_le_nhds)).smul (h.scale y hy)).congr
    ((tendsto_fst.eventually h.nonzero).mono fun _ hi => smul_inv_smul₀ hi _)
    (.of_forall fun _ => zero_smul ..)

lemma jet_limit (τ : ℝ) (hq : rad q.2.1 = 1) :
    TendsCAt k l (fun i => jet (s i) τ) (fun u => Γ.jet (coord u)) q :=
  (jet_tends (s₀ := ⟨Γ.r, fun _ => 0⟩) (s := s) τ (h.center (coord q) hq)
    (h.scale_zero (coord q) hq)).congr (.of_forall fun _ => rfl) (.of_forall fun u => by
      simp only [jet, variation_zero, sub_zero]; rfl)

lemma cut_eventually (τ : ℝ) (hq : rad q.2.1 = 1) :
    ∀ᶠ z in l ×ˢ 𝓝 q, cut (jet (s z.1) τ z.2) = jet (s z.1) τ z.2 :=
  ((h.jet_limit τ hq).snd.fst.tendsto.eventually
    (le_mem_nhds (h.width (coord q) hq))).mono fun _ => cut_eq

variable [SpeedAPI]

lemma speed_limit (y) (hy : rad y.2 = 1) :
    TendsCAt (k + 1) l (fun i => speed (g i)) (speed g₀) (Γ.jet y) := by
  have he : loc (Γ.jet y) = Γ.pt y := place_pt Γ hy
  exact speed_tends (j := Γ.jet y) (step h.le) (ne hy) (rim_pos.trans (h.width y hy))
    (he.symm ▸ h.sliced y hy) (he.symm ▸ h.metric y hy)

omit h [SpeedAPI] in
/-- Candidate limit for speed divided by `d`. -/
def gain (Γ : RadGraph) (g₀ : Met) (L : X → ℝ) (τ : ℝ) (u : Q) : ℝ :=
  fderiv ℝ (speed g₀) (Γ.jet (coord u)) (0, -variation τ L u)

private lemma speed_difference (τ : ℝ) (hq : rad q.2.1 = 1) :
    TendsCAt k l (fun i u => (d i)⁻¹ •
      (speed (g i) (cut (jet (s i) τ u)) - Aj.res (speed (g i)) (s i).center (coord u)))
      (gain Γ g₀ L τ) q := by
  let J i u : Jet := (coord u, pair (s i).center (coord u))
  have base : TendsCAt k l J (fun u => Γ.jet (coord u)) q :=
    coord_cd.contDiffAt.tendsCAt.prodMk
      (coord_cd.contDiffAt.tendsCAt.andThen (pair_tends (h.center (coord q) hq)))
  have diff : TendsCAt k l (fun i u => (d i)⁻¹ • (jet (s i) τ u - J i u))
      (fun u => (0, -variation τ L u)) q := by
    refine ((tendsCAt_fixed (c := (0 : X))).prodMk (variation_tends τ
      (h.scale (coord q) hq)).neg).congr (.of_forall fun _ => ?_) .rfl
    rw [variation_smul, jet]
    unfold J
    rw [Prod.mk_sub_mk, sub_self, sub_sub_cancel_left]
    symm
    rw [Prod.smul_mk, smul_zero, smul_neg]
  refine (base.smul_sub_post (h.jet_limit τ hq) diff (h.speed_limit (coord q) hq) le_rfl
    (fin h.le)).congr ?_ .rfl
  exact (h.cut_eventually τ hq).mono fun z hz => by rw [hz]; rfl

private lemma core_limit (τ : ℝ) (hq : q.2.1 ≠ 0) :
    TendsCAt k l (fun i u => core (s i) (g i) τ (project u))
      (fun u => gain Γ g₀ L τ (project u) / L (coord (project u))) q := by
  have cp : TendsCAt k l (fun _ => project) project q := (project_cd hq).tendsCAt
  have hy (u) : rad (coord (project u)).2 = 1 := rad_angle _
  have num := (cp.andThen (h.speed_difference τ (q := project q) (hy q))).add
    ((cp.post coord_cd.contDiffAt).andThen (h.residual _ (hy q)))
  have den := (cp.post coord_cd.contDiffAt).andThen ((h.scale _ (hy q)).of_le le_self_add)
  refine (num.div den (h.pos _ (hy q)).ne').congr ?_ (.of_forall fun _ => by simp only [add_zero])
  refine (tendsto_fst.eventually h.nonzero).mono fun ⟨i, u⟩ hi => ?_
  dsimp only
  rw [Aj.proj_eq (hy u), ← smul_add, sub_add_cancel, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero hi)]
  rfl

private lemma gain_eq (τ : ℝ) (hq : rad q.2.1 = 1) :
    let b := B (fun y => angular g₀ (Γ.jet y))
    let a := Aj.rate b (fun y => alpha g₀ (Γ.jet y)) L
    gain Γ g₀ L τ q / L (coord q) = a (coord q) * q.2.2.1 - τ⁻¹ * q.2.2.2 (b (coord q)) := by
  let y := coord q
  have hd := (h.speed_limit y hq).contDiffAt.differentiableAt
    (ne_of_gt (zero_lt_one.trans_le le_add_self))
  have hs : Sliced (g₀ (Graph.place y (Γ.r y))) :=
    (place_pt Γ (q := y) hq).symm ▸ h.sliced y hq
  let v := -variation τ L q
  have he : gain Γ g₀ L τ q =
      v.2 (1, angular g₀ (Γ.jet y)) - alpha g₀ (Γ.jet y) * v.1 :=
    fderiv_speed (rim_pos.trans (h.width y hq)) hs hd v.1 v.2
  dsimp only
  have hb : B (fun y => angular g₀ (Γ.jet y)) y = angular g₀ (Γ.jet y) := B_eq hq
  rw [he, Aj.rate, hb]
  simp only [v, variation, delta, pair, Prod.fst_neg, Prod.snd_neg, neg_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [(h.pos (coord q) hq).ne']
  rarith

private lemma full_eq (K τ : ℝ) (u : Q) :
    let b := B (fun y => angular g₀ (Γ.jet y))
    let a := A K (Aj.rate b (fun y => alpha g₀ (Γ.jet y)) L)
    chi u.2.1 * (gain Γ g₀ L τ (project u) / L (coord (project u))) - extra K τ u =
      a (coord u) * u.2.2.1 - τ⁻¹ * u.2.2.2 (b (coord u)) := by
  dsimp only
  rcases eq_or_ne (chi u.2.1) 0 with hz | hz
  · rw [hz, zero_mul, extra, beta_zero hz, A]
    simp only [coord, B_zero hz, ext_zero hz, map_zero, mul_zero]
    rarith
  have hy : rad (coord (project u)).2 = 1 := rad_angle _
  rw [h.gain_eq (q := project u) τ hy]
  have hb : B (fun y => angular g₀ (Γ.jet y)) (coord (project u)) =
      angular g₀ (Γ.jet (coord (project u))) := B_eq hy
  rw [hb, extra]
  simp only [coord, project, A, B, HJ.Ambient.ext, angle_eq_dir (chi_ne_zero_imp hz), map_add,
    map_smul, smul_eq_mul]
  rarith

/-- Convergence to the linear model (`HJ.Linear.ham` formula). -/
theorem tends (K τ : ℝ) (q : Q) :
    let b := B (fun y => angular g₀ (Γ.jet y))
    let a := A K (Aj.rate b (fun y => alpha g₀ (Γ.jet y)) L)
    TendsCAt k l (fun i => (s i).elastic (g i) K τ)
      (fun u => a (coord u) * u.2.2.1 - τ⁻¹ * u.2.2.2 (b (coord u))) q := by
  have num : TendsCAt k l (fun i u => chi u.2.1 * core (s i) (g i) τ (project u))
      (fun u => chi u.2.1 * (gain Γ g₀ L τ (project u) / L (coord (project u)))) q := by
    rcases eq_or_ne q.2.1 0 with hz | hz
    · have ev : ∀ᶠ u in 𝓝 q, chi u.2.1 = 0 :=
        continuousAt_snd.fst.eventually (hz.symm ▸ chi_zero_nhds)
      refine (tendsCAt_fixed (c := (0 : ℝ))).congr ((tendsto_snd.eventually ev).mono
        fun _ he => ?_) (ev.mono fun _ he => ?_) <;> simp only [he, zero_mul]
    · exact (tendsCAt_snd.fst.post (contDiff_chi.of_le h.le).contDiffAt).mul (h.core_limit τ hz)
  exact (num.sub ((extra_cd K τ).of_le h.le).contDiffAt.tendsCAt).congr
    (.of_forall fun _ => rfl) (.of_forall (h.full_eq K τ))

end Blowup

end Gauge

/-! ### Slow growth of higher derivatives -/

variable {n : ι → ℝ}

namespace Elastic

lemma slow_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ι → ℝ} {F : ι → E → ℝ} {x : E}
    (hc : Slow l n c) (hf : SlowCAt l n F x) :
    SlowCAt l n (fun i y => c i * F i y) x :=
  .of_slowJet (hf.slowJet.andThen (slowJet_clm
    ((hc.comp tendsto_fst).smul (slow_const (ContinuousLinearMap.id ℝ ℝ))) hf.slow))

@[elab_without_expected_type]
private lemma slow_post {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ι → E → F} {g : F → G} {x : E} {y : F}
    (hf : SlowCAt l n f x) (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (hc : ContDiffAt ℝ ∞ g y)
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ g (f z.1 z.2)) :
    SlowCAt l n (fun i u => g (f i u)) x :=
  .of_slowJet (hf.slowJet.andThen ⟨he, fun _ hj =>
    .of_tendsto ((hc.continuousAt_iteratedFDeriv hj).tendsto.comp ht)⟩)

private lemma speed_slow [SpeedAPI] {j : Jet}
    (hx : j.1.2 ≠ 0) (hr : 0 < j.2.1) (hs : Sliced (g₀ (loc j)))
    (h : TendsCAt k l g g₀ (loc j)) (hs' : ∀ᶠ i in l, ∀ b, Sliced (g i b))
    (hg : SlowCAt l n g (loc j)) :
    SlowCAt l n (fun i => speed (g i)) j := by
  have xev : ∀ᶠ a in 𝓝 j, a.1.2 ≠ 0 := continuousAt_fst.snd.eventually_ne hx
  have readout : SlowCAt l n (fun i => readout (g i)) j :=
    ((slowCAt_fixed (xev.mono fun _ => loc_cd)).andThen
      (loc_cd (k := 0) hx).tendsCAt.tendsto hg).prodMk (slowCAt_id.fst.snd.prodMk slowCAt_id.snd)
  refine slow_post readout (readout_tends hx h).tendsto (speedAt_cd le_rfl hs hx hr _) ?_
  filter_upwards [tendsto_fst.eventually hs', tendsto_snd.eventually xev,
    tendsto_snd.eventually (continuousAt_snd.fst.eventually (lt_mem_nhds hr))] with z h₁ h₂ h₃
  exact speedAt_cd le_rfl (h₁ _) h₂ h₃ _

end Elastic

namespace Gauge.Blowup

variable {s : ι → Gauge} {Γ : RadGraph} {L : (ℝ × V 3) → ℝ} {d : ι → ℝ}
variable {q : ℝ × V 3 × HJ.Fiber (V 3)}
variable (h : Blowup k l s g Γ g₀ L d)
include h

private lemma jet_slow (τ : ℝ) (hq : rad q.2.1 = 1)
    (hc : SlowCAt l n (fun i => (s i).center) (coord q))
    (hs : SlowCAt l n (fun i => (s i).scale) (coord q)) :
    SlowCAt l n (fun i => jet (s i) τ) q := by
  have cp := (coord_cd (k := k)).contDiffAt.tendsCAt (l := l) (x := q)
  have hd := cp.andThen (pair_tends (h.scale_zero (coord q) hq))
  have sc := coord_cd.slowCAt.andThen cp.tendsto (hc.prodMk hc.fderiv_right)
  have ss := coord_cd.slowCAt.andThen cp.tendsto (hs.prodMk hs.fderiv_right)
  have sd := (ss.prodMk slowCAt_id.snd.snd).andThen (hd.prodMk tendsCAt_snd.snd).tendsto
    (delta_cd τ).slowCAt
  exact coord_cd.slowCAt.prodMk (sc.sub sd)

variable [SpeedAPI]

private lemma core_slow (τ : ℝ) (hq : rad q.2.1 = 1)
    (hc : SlowCAt l n (fun i => (s i).center) (coord q))
    (hs : SlowCAt l n (fun i => (s i).scale) (coord q))
    (hg : SlowCAt l n g (Γ.pt (coord q))) (hs' : ∀ᶠ i in l, ∀ b, Sliced (g i b))
    (hd : Slow l n (fun i => (d i)⁻¹)) :
    SlowCAt l n (fun i => core (s i) (g i) τ) q := by
  let y := coord q
  have cp := (coord_cd (k := k + 1)).contDiffAt.tendsCAt (l := l) (x := q)
  have he : loc (Γ.jet y) = Γ.pt y := place_pt Γ hq
  have hf : SlowCAt l n (fun i => speed (g i)) (Γ.jet y) :=
    speed_slow (ne hq) (rim_pos.trans (h.width y hq)) (he.symm ▸ h.sliced y hq)
      (he.symm ▸ h.metric y hq) hs' (he.symm ▸ hg)
  have pair := ((h.jet_slow τ hq hc hs).andThen (h.jet_limit τ hq).tendsto hf).prodMk
    (coord_cd.slowCAt.andThen cp.tendsto (slow_scale hd hs))
  have tend := ((h.jet_limit τ hq).andThen ((h.speed_limit y hq).of_le le_self_add)).tendsto
  have tden := (cp.andThen (h.scale y hq)).tendsto
  have div := pair.andThen (tend.prodMk_nhds tden) (slowCAt_fixed (g := fun a => a.1 / a.2)
    ((continuousAt_snd.eventually_ne (h.pos y hq).ne').mono fun _ =>
      contDiffAt_fst.div contDiffAt_snd))
  apply (slow_scale hd div).congr
  filter_upwards [h.cut_eventually τ hq, tendsto_fst.eventually h.nonzero] with z hz hn
  rw [core, hz]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (inv_ne_zero hn)]

/-- All-orders slow hypothesis near a point of the graph propagates
to one for the Hamiltonian (also at ambient evaluations over that
angle). -/
lemma slow (K τ : ℝ) (hq : q.2.1 ≠ 0)
    (hc : SlowCAt l n (fun i => (s i).center) (coord (project q)))
    (hs : SlowCAt l n (fun i => (s i).scale) (coord (project q)))
    (hg : SlowCAt l n g (Γ.pt (coord (project q))))
    (hs' : ∀ᶠ i in l, ∀ b, Sliced (g i b))
    (hd : Slow l n (fun i => (d i)⁻¹)) :
    SlowCAt l n (fun i => (s i).elastic (g i) K τ) q := by
  have sp : SlowCAt l n (fun _ => project) q :=
    slowCAt_fixed ((continuousAt_snd.fst.eventually_ne hq).mono fun _ => project_cd)
  have ss := sp.andThen (project_cd (k := k) hq).tendsCAt.tendsto
    (h.core_slow τ (rad_angle _) hc hs hg hs' hd)
  have c : ContDiff ℝ ∞ (fun z : Q × ℝ => chi z.1.2.1 * z.2) :=
    (contDiff_chi.comp contDiff_fst.snd.fst).mul contDiff_snd
  exact ((slowCAt_id.prodMk ss).andThen (tendsto_snd.prodMk_nhds (h.core_limit τ hq).tendsto)
    c.slowCAt).sub (extra_cd K τ).slowCAt

end Gauge.Blowup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
