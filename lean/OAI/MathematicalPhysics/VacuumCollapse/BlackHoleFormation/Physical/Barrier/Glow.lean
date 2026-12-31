module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical.Optical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.BarrierKerrAPI
import Mathlib.Analysis.Matrix.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Tools

/-!
# A glowing horizon
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances
open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

section
open SmoothBranching SmoothBranching.Extensions

/-!
## A tube of horizon generators
-/

section

open Area.Optical

variable {h : Graph.Horizon}

structure Tube (h : Graph.Horizon) where
  label : V 2 → V 3
  rad (y : V 2) : SmoothBranching.rad (label y) = 1
  smooth : ContDiffAt ℝ 3 label 0

namespace Tube

variable (T : Tube h) (B : h.Basic 3 univ) (t : ℝ)

def σ (z : ℝ × V 2) := h.cyl (z.1, T.label z.2)

def J : V 2 →L[ℝ] V 4 := fderiv ℝ (fun y => T.σ (t, y)) 0

theorem time (z : ℝ × V 2) : T.σ z 0 = z.1 := h.cyl_time _

include B

theorem mark (y : V 2) : h.mark (T.σ (t, y)) = T.label y :=
  B.mark_cyl trivial (T.rad y)

theorem zero (z : ℝ × V 2) : h.gap (T.σ z) = 0 :=
  B.gap_cyl trivial (T.rad _)

theorem cd : ContDiffAt ℝ 3 T.σ (t, 0) := by
  refine ContDiffAt.comp (f := fun z : ℝ × V 2 => (z.1, T.label z.2)) (g := h.cyl) _ ?_ ?_
  · exact B.cd_cyl trivial (T.rad _)
  exact contDiffAt_fst.prodMk (ContDiffAt.comp (g := T.label) (f := Prod.snd) _
    T.smooth contDiffAt_snd)

theorem J_deriv : HasFDerivAt (fun y => T.σ (t, y)) (T.J t) 0 :=
  (DifferentiableAt.comp (f := fun y => (t, y)) (g := T.σ) 0
    ((T.cd B t).differentiableAt (by decide)) (by fun_prop)).hasFDerivAt

theorem J_time (v : V 2) : T.J t v 0 = 0 := by
  have e := DFunLike.congr_fun (fderiv_apply (T.J_deriv B t).differentiableAt 0).symm v
  simp only [time, fderiv_fun_const] at e
  exact e

theorem J_ker (v : V 2) : T.J t v = 0 ↔ fderiv ℝ T.label 0 v = 0 := by
  constructor
  · intro hv
    have Hd := ((B.cd_mark trivial (B.reg.sp_ne trivial (T.zero B (t, 0)))).differentiableAt
      (by decide)).hasFDerivAt
    have e := (HasFDerivAt.comp (f := fun y => T.σ (t, y)) _ Hd (T.J_deriv B t)).fderiv
    rw [show h.mark ∘ _ = T.label from funext (T.mark B t)] at e
    rw [e, ContinuousLinearMap.comp_apply, hv, map_zero]
  · intro hv
    have Hd := ((B.cd_cyl (mem_univ t) (T.rad 0)).differentiableAt (by decide)).hasFDerivAt
    have e := (T.J_deriv B t).unique (HasFDerivAt.comp (f := fun y => (t, T.label y)) _ Hd
      ((hasFDerivAt_const _ _).prodMk (T.smooth.differentiableAt (by decide)).hasFDerivAt))
    rw [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv]
    exact map_zero _

omit B in
theorem col_all (z v : ℝ × V 2) :
    col (M := flat 4) T.σ z v = fderiv ℝ T.σ z v := by
  rw [col, jac_eq_fderiv, linCL_symm_mulVec]
  simp
  rfl

theorem col_J (v : V 2) : col (M := flat 4) T.σ (t, 0) (0, v) = T.J t v := by
  have d := ((T.cd B t).differentiableAt (by decide)).hasFDerivAt
  rw [col_all, (T.J_deriv B t).unique (HasFDerivAt.comp (f := fun y => (t, y)) _ d
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))]
  rfl

omit B in
def RegularTube : Prop := ∀ v : V 2, v ≠ 0 → fderiv ℝ T.label 0 v ≠ 0

variable {g : V 4 → Mat 4 4}

theorem bil_gram (v : V 2) :
    bil (gram (Lor.ofSlice g) T.σ (t, 0)) v v = bil (g (T.σ (t, 0))) (T.J t v) (T.J t v) := by
  rw [← sum_smul_single_one v]
  simp only [map_sum, map_smul, bil_sum_left, bil_sum_right, bil_smul_left, bil_smul_right,
    bil_single, gram, Matrix.of_apply, col_J T B]
  rfl

omit B in
theorem gram_symm (hg : ∀ p, Sliced (g p)) :
    Matrix.IsSymm (gram (Lor.ofSlice g) T.σ (t, 0)) := by
  ext i j
  exact bil_comm (hg _).isSymm _ _

theorem regular (h0 : gram (Lor.ofSlice g) T.σ (t, 0) = 1) : T.RegularTube := by
  intro v hv e
  have hp : 0 < bil 1 v v := Matrix.PosDef.one.bil_pos hv
  rw [← h0, T.bil_gram B, (T.J_ker B t v).mpr e, bil_zero_left] at hp
  exact lt_irrefl _ hp

theorem gram_det_pos (hg : ∀ p, Sliced (g p)) (hr : T.RegularTube) :
    0 < (gram (Lor.ofSlice g) T.σ (t, 0)).det := by
  apply Matrix.PosDef.det_pos
  refine posDef_iff_bil.mpr ⟨T.gram_symm t hg, fun v hv => ?_⟩
  rw [T.bil_gram B]
  exact (hg _).bil_pos (T.J_time B t v) ((T.J_ker B t v).not.mpr (hr v hv))

theorem make {p : V 4} (hp : h.gap p = 0) (e : Fin 2 → V 4)
    (he : ∀ i, fderiv ℝ h.gap p (e i) = 0) (ht : ∀ i, e i 0 = 0) :
    ∃ T : Tube h, T.σ (p 0, 0) = p ∧ ∀ i, T.J (p 0) (Pi.single i 1) = e i := by
  let L : V 2 →L[ℝ] V 4 := ∑ i, (ContinuousLinearMap.proj i).smulRight (e i)
  have LL (v : V 2) : L v = ∑ i, v i • e i := by simp [L]
  have li (i : Fin 2) : L (Pi.single i 1) = e i := by simp [LL, Pi.single_apply]
  let f := fun y => p + L y
  have f0 : f 0 = p := by simp [f]
  have ft (y) : f y 0 = p 0 := by simp [f, LL, ht]
  have hsp := B.reg.sp_ne trivial hp
  let T : Tube h := {
    label := h.mark ∘ f
    rad := fun _ => B.rad_mark trivial
    smooth := ContDiffAt.comp _ (by rw [f0]; exact B.cd_mark trivial hsp) (by unfold f; fun_prop)
  }
  refine ⟨T, ?_, fun i => ?_⟩
  · change h.cyl (p 0, h.mark (f 0)) = p
    rw [f0]
    exact B.cyl_mark trivial hp
  have σ : (fun y => T.σ (p 0, y)) = (h.pt ∘ RadGraph.base) ∘ f := by
    funext y
    change h.cyl (p 0, h.mark (f y)) = _
    rw [← ft y]
    exact B.cyl_mark_proj trivial
  have hf : HasFDerivAt f L 0 := L.hasFDerivAt.const_add p
  have hb := (RadGraph.cd_base (k := 3) hsp).differentiableAt (by decide)
  have hd : DifferentiableAt ℝ h.pt (RadGraph.base p) :=
    (B.reg.cd_pt trivial (rad_angle _)).differentiableAt (by decide)
  rw [J, σ, fderiv_comp _ (by rw [f0]; exact hd.comp _ hb) hf.differentiableAt,
    f0, fderiv_comp _ hd hb, hf.fderiv, ContinuousLinearMap.comp_apply, li]
  exact RadGraph.fderiv_pt_base hsp hp
    ((B.reg.cd_gap trivial hsp).differentiableAt (by decide)) hd (he i)

end Tube

end

/-!
## Area growth for a horizon tube in the echo model
-/

section

open Area.Optical
open scoped Matrix.Norms.Elementwise

namespace Tube

variable {ρ : ℝ} {c : ADS.Star.Core} {g : V 4 → Mat 4 4} {h : Graph.Horizon}
variable (E : Law.Echo ρ c g h)

include E

theorem flow_est (n : ℕ) (x y : V 3) (hx : SmoothBranching.rad x = 1) (hy : SmoothBranching.rad y = 1) :
    dist x y ≤ Real.exp (ρ * (n * c.T) / 2) *
      dist (h.flow (n * c.T, x)) (h.flow (n * c.T, y)) := by
  induction n generalizing x y with
  | zero => simp [E.horizon.zero hx, E.horizon.zero hy]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, E.shift _ _ hx, E.shift _ _ hy,
      mul_add, add_div, add_comm (_ / 2), Real.exp_add, mul_assoc]
    have fx := E.horizon.rad_flow (mem_univ c.T) hx
    have fy := E.horizon.rad_flow (mem_univ c.T) hy
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih _ _ fx fy) (Real.exp_pos _).le)
    have k := E.lip _ _ fx fy
    rw [← E.shift _ _ hx, ← E.shift _ _ hy, neg_add_cancel, E.horizon.zero hx,
      E.horizon.zero hy] at k
    exact k

theorem scale_iterate (n : ℕ) (p : V 4) :
    g (p + tx (n * c.T) 0) = Real.exp (2 * ρ * (n * c.T)) • g p := by
  induction n with
  | zero => simp [tx_zero_zero]
  | succ n ih =>
    have eq : tx ((n : ℝ) * c.T + c.T) (0 : V 3) = tx (n * c.T) 0 + tx c.T 0 := by
      rw [← tx_add, add_zero]
    rw [Nat.cast_succ, add_mul, one_mul, eq, ← add_assoc, E.scale, ih,
      smul_smul, ← Real.exp_add, add_comm, ← mul_add]

theorem cyl_iterate (n : ℕ) (x : V 3) (hx : SmoothBranching.rad x = 1) :
    h.cyl (n * c.T, x) = h.cyl (0, h.flow (n * c.T, x)) + tx (n * c.T) 0 := by
  have H (y : V 3) (hy : SmoothBranching.rad y = 1) : h.r (n * c.T, y) = h.r (0, y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, E.height _ _ hy, ih]
  have fx := E.horizon.rad_flow (mem_univ ((n : ℝ) * c.T)) hx
  unfold Graph.Horizon.cyl
  simp only [E.horizon.zero fx, RadGraph.pt, H _ fx, ← tx_add, zero_add, add_zero]

omit E in
theorem compare_deriv {u v : V 2 → V 3} {A B : V 2 →L[ℝ] V 3} {r : ℝ}
    (hu : HasFDerivAt u A 0) (hv : HasFDerivAt v B 0)
    (hle : ∀ y, dist (u y) (u 0) ≤ r * dist (v y) (v 0))
    (w : V 2) : ‖A w‖ ≤ r * ‖B w‖ := by
  have slope {f : V 2 → V 3} {F : V 2 →L[ℝ] V 3} (hf : HasFDerivAt f F 0) :
      HasDerivAt (f ∘ (fun t : ℝ => t • w)) (F w) 0 := by
    apply HasFDerivAt.comp_hasDerivAt
    · rwa [zero_smul]
    · simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  refine le_of_tendsto_of_tendsto' (slope hu).tendsto_slope.norm
    ((slope hv).tendsto_slope.norm.const_mul r) fun t => ?_
  simp only [slope_def_module, Function.comp_apply, zero_smul, norm_smul, ← dist_eq_norm_sub]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)

theorem label_est (T : Tube h) (n : ℕ) (v : V 2) :
    let b := (n : ℝ) * c.T
    let x := h.flow (b, T.label 0)
    ‖fderiv ℝ T.label 0 v‖ ≤ Real.exp (ρ * b / 2) *
      ‖fderiv ℝ h.mark (h.cyl (0, x)) (T.J b v)‖ := by
  intro b x
  let f (y : V 2) := T.σ (b, y) - tx b 0
  have fe y : f y = h.cyl (0, h.flow (b, T.label y)) :=
    sub_eq_iff_eq_add.mpr (cyl_iterate E n _ (T.rad y))
  have hx y := E.horizon.rad_flow (mem_univ b) (T.rad y)
  have fm y : (h.mark ∘ f) y = h.flow (b, T.label y) := by
    rw [Function.comp_apply, fe, E.horizon.mark_cyl trivial (hx y)]
  have md := ((E.horizon.cd_mark trivial (E.horizon.reg.sp_ne trivial
    (E.horizon.gap_cyl (mem_univ 0) (hx 0)))).differentiableAt (by decide)).hasFDerivAt
  have fd : HasFDerivAt f (T.J b) 0 := (T.J_deriv E.horizon b).sub_const _
  rw [show h.cyl (0, x) = f 0 from (fe 0).symm]
  rw [← fe 0] at md
  exact compare_deriv ((T.smooth.differentiableAt (by decide)).hasFDerivAt)
    (md.comp 0 fd) (fun y => by rw [fm, fm]; exact flow_est E n _ _ (T.rad y) (T.rad 0)) v

omit E in
lemma ratio {X : Type} [TopologicalSpace X] {K : Set X} {f g : X → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hp : ∀ x ∈ K, 0 < g x) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, f x ≤ C * g x := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hf.div hg (fun x hx => (hp x hx).ne'))
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx =>
    (div_le_iff₀ (hp x hx)).mp ((hC (mem_image_of_mem _ hx)).trans (le_max_right _ _))⟩

omit E in
lemma unit {m : ℕ} {v : V m} (hv : v ≠ 0) :
    ∃ w ∈ Metric.sphere (0 : V m) 1, ∃ r : ℝ, 0 < r ∧ v = r • w := by
  have hp := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hp.ne'], ‖v‖, hp,
    (smul_inv_smul₀ hp.ne' _).symm⟩

theorem mark_bound :
    ∃ C, 0 < C ∧ ∀ x : V 3, SmoothBranching.rad x = 1 → ∀ v : V 4, v 0 = 0 → v ≠ 0 →
      ‖fderiv ℝ h.mark (h.cyl (0, x)) v‖ ^ 2 ≤ C * bil (g (h.cyl (0, x))) v v := by
  let K := {x : V 3 | SmoothBranching.rad x = 1} ×ˢ
    (Metric.sphere (0 : V 4) 1 ∩ {v | v 0 = 0})
  have hK : IsCompact K := (isCompact_rad_eq _).prod ((isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_apply _) continuous_const))
  have hc : ContinuousOn (fun z => h.cyl (0, z.1)) K := fun z hz =>
    (E.horizon.cd_cyl trivial hz.1).continuousAt.comp_continuousWithinAt
      (f := fun z : V 3 × V 4 => (0, z.1)) (by fun_prop)
  have hd : ContinuousOn (fun z => fderiv ℝ h.mark (h.cyl (0, z.1))) K := fun z hz =>
    ((E.horizon.cd_mark trivial (E.horizon.reg.sp_ne trivial
      (E.horizon.gap_cyl trivial hz.1))).continuousAt_fderiv (by decide)).comp_continuousWithinAt
      (f := fun z : V 3 × V 4 => h.cyl (0, z.1)) (hc z hz)
  have hg := E.smooth.continuous.comp_continuousOn hc
  obtain ⟨C, hC, hb⟩ := ratio
    (f := fun z : V 3 × V 4 => ‖fderiv ℝ h.mark (h.cyl (0, z.1)) z.2‖ ^ (2 : ℕ))
    (g := fun z : V 3 × V 4 => bil (g (h.cyl (0, z.1))) z.2 z.2) hK
    ((hd.clm_apply continuousOn_snd).norm.pow 2)
    (hg.bil continuousOn_snd continuousOn_snd)
    (fun z hz => (E.slice _).bil_pos hz.2.2 (by
      have := hz.2.1; intro h0; simp [h0] at this))
  refine ⟨C, hC, fun x hx v h0 hv => ?_⟩
  obtain ⟨w, hw, r, hr, rfl⟩ := unit hv
  rw [map_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, bil_smul_left, bil_smul_right,
    ← mul_assoc r r, ← sq, mul_left_comm C]
  have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left hr.ne'
  exact mul_le_mul_of_nonneg_left (hb (x, w) ⟨hx, hw, hw0⟩) (sq_nonneg _)

omit E in
theorem det_bound {P : Mat 2 2} (hs : Matrix.IsSymm P)
    (h : ∀ v ∈ Metric.sphere (0 : V 2) 1, bil 1 v v < bil P v v) :
    1 < P.det := by
  have pd : Matrix.PosDef (P - 1) := by
    refine posDef_iff_bil.mpr ⟨hs.sub Matrix.isSymm_one, fun v hv => ?_⟩
    obtain ⟨w, hw, r, hr, rfl⟩ := unit hv
    rw [bil_smul_left, bil_smul_right, sub_bil]
    exact mul_pos hr (mul_pos hr (sub_pos.mpr (h w hw)))
  have id : P.det = 1 + ((P - 1).trace + (P - 1).det) := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [id]
  exact lt_add_of_pos_right _ (add_pos pd.trace_pos pd.det_pos)

theorem growth (T : Tube h) (hr : T.RegularTube) (a : ℝ) :
    ∃ b > a, 1 < (gram (Lor.ofSlice g) T.σ (b, 0)).det := by
  have ne {v : V 2} (hv : v ∈ Metric.sphere (0 : V 2) 1) : v ≠ 0 := by
    intro e; simp [e] at hv
  obtain ⟨C, hC, hb⟩ := mark_bound E
  obtain ⟨D, hD, hd⟩ := ratio (f := fun v : V 2 => bil 1 v v)
    (g := fun v => ‖fderiv ℝ T.label 0 v‖ ^ (2 : ℕ)) (isCompact_sphere 0 1)
    (continuousOn_const.bil continuousOn_id continuousOn_id)
    ((fderiv ℝ T.label 0).continuous.norm.pow 2).continuousOn
    (fun v hv => pow_pos (norm_pos_iff.mpr (hr v (ne hv))) _)
  have t : Tendsto (fun n : ℕ => (n : ℝ) * c.T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const E.time
  have k := Real.tendsto_exp_atTop.comp (t.const_mul_atTop E.pos)
  obtain ⟨n, hn, hn'⟩ := ((t.eventually (eventually_gt_atTop a)).and
    (k.eventually (eventually_gt_atTop (D * C)))).exists
  let b := (n : ℝ) * c.T
  change D * C < Real.exp (ρ * b) at hn'
  refine ⟨b, hn, det_bound (T.gram_symm b E.slice) ?_⟩
  intro v hv
  let x := h.flow (b, T.label 0)
  let q := h.cyl (0, x)
  let w := T.J b v
  have w0 := T.J_time E.horizon b v
  have hw := (T.J_ker E.horizon b v).not.mpr (hr v (ne hv))
  have hp : 0 < bil (g q) w w := (E.slice q).bil_pos w0 hw
  have e : T.σ (b, 0) = q + tx (n * c.T) 0 := cyl_iterate E n _ (T.rad 0)
  rw [T.bil_gram E.horizon, e, scale_iterate E, smul_bil]
  calc
    bil 1 v v ≤ _ := hd v hv
    _ ≤ D * (Real.exp (ρ * b / 2) * ‖fderiv ℝ h.mark q w‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (label_est E T n v) 2) hD.le
    _ ≤ D * (Real.exp (ρ * b) * (C * bil (g q) w w)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hb x (E.horizon.rad_flow trivial (T.rad _)) w w0 hw) (Real.exp_pos _).le) hD.le
    _ = D * C * Real.exp (ρ * b) * bil (g q) w w := by ring
    _ < Real.exp (2 * ρ * b) * bil (g q) w w := by
      rw [mul_assoc 2, two_mul, Real.exp_add]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn' (Real.exp_pos _)) hp

end Tube

end

/-!
## A glowing horizon

Area growth and Raychaudhuri give positive expansion on every horizon cut.
-/

section

open Area.Optical

variable {ρ : ℝ} {c : ADS.Star.Core} {g : V 4 → Mat 4 4} {h : Graph.Horizon}
variable (E : Law.Echo ρ c g h)

namespace Glow

include E

theorem future {p} (hp : h.gap p = 0) :
    (Cone.ofSlice (g p)).causal (-Coord.gradUp g h.gap p) := by
  have : (Cone.ofSlice (g p)).mono (row (fderiv ℝ h.gap p)) := by
    intro v hv
    rw [row_dot]
    exact E.null.outflow trivial hp hv
  exact (E.slice p).good.mono_iff.mp this

theorem inner (p v : V 4) : bil (g p) (Coord.gradUp g h.gap p) v = fderiv ℝ h.gap p v := by
  rw [grad_eq, (E.slice p).bil_raise_left, row_dot]

theorem ne {p} (hp : h.gap p = 0) : Coord.gradUp g h.gap p ≠ 0 := by
  intro he
  have e := RadGraph.fderiv_gap_ray (E.horizon.reg.sp_ne trivial hp)
    ((E.horizon.reg.cd_gap_zero trivial hp).differentiableAt (by decide))
  rw [← inner E, he, bil_zero_left] at e
  exact zero_ne_one e

theorem along (t : ℝ) (x : V 3) (hx : rad x = 1) :
    ∃ r : ℝ, 0 < r ∧ -Coord.gradUp g h.gap (h.cyl (t, x)) =
      r • deriv (fun s => h.cyl (s, x)) t := by
  have hp := E.horizon.gap_cyl (mem_univ t) hx
  apply SameRay.exists_pos_right _ (neg_ne_zero.mpr (ne E hp))
  · have k := E.horizon.deriv_cyl_time (by decide) (mem_univ t) hx
    intro e; simp [e] at k
  · apply (E.slice _).good.sameRay (future E hp) (E.null.causal trivial hx)
    change bil (g _) _ _ = 0
    rw [bil_neg_left, inner E, E.horizon.deriv_gap_cyl (by decide)
      uniqueDiffOn_univ trivial hx, neg_zero]

theorem null {p} (hp : h.gap p = 0) :
    bil (g p) (Coord.gradUp g h.gap p) (Coord.gradUp g h.gap p) = 0 ∧
    0 < (-Coord.gradUp g h.gap p) 0 := by
  have hx := E.horizon.rad_mark (p := p) trivial
  rw [← E.horizon.cyl_mark trivial hp]
  obtain ⟨r, hr, e⟩ := along E (p 0) _ hx
  rw [inner E, e, neg_eq_iff_eq_neg.mp e, map_neg, map_smul,
    E.horizon.deriv_gap_cyl (by decide) uniqueDiffOn_univ trivial hx,
    smul_zero, neg_zero, Pi.smul_apply, E.horizon.deriv_cyl_time (by decide) trivial hx,
    smul_eq_mul, mul_one]
  exact ⟨rfl, hr⟩

variable (T : Tube h)

theorem ray_eq {z : ℝ × V 2} (hz : DifferentiableAt ℝ T.σ z) :
    ∃ r : ℝ, 0 < r ∧ -Coord.gradUp g h.gap (T.σ z) =
      r • ray (M := flat 4) T.σ z := by
  rcases z with ⟨t, y⟩
  have h0 : HasDerivAt (fun s => (s, y)) (1, 0) t :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasDerivAt
  have hd := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, y)) t hz.hasFDerivAt h0
  rw [ray, T.col_all, ← hd.deriv]
  exact along E t _ (T.rad _)

theorem radical {z} (hz : DifferentiableAt ℝ T.σ z) :
    Radical (Lor.ofSlice g) T.σ z := by
  obtain ⟨r, hr, e⟩ := ray_eq E T hz
  have hp := T.zero E.horizon z
  constructor
  · intro h0
    rw [h0, smul_zero, neg_eq_zero] at e
    exact ne E hp e
  · intro v
    have c := fderiv_comp z
      ((E.horizon.reg.cd_gap_zero trivial hp).differentiableAt (by decide)) hz
    rw [show h.gap ∘ T.σ = fun _ => 0 from funext (T.zero E.horizon), fderiv_fun_const] at c
    change bil (g _) _ _ = 0
    apply (mul_eq_zero.mp _).resolve_left hr.ne'
    rw [← bil_smul_left, ← e, bil_neg_left, inner E, T.col_all, neg_eq_zero]
    exact DFunLike.congr_fun c.symm v

theorem hess_eq [ConnectAPI] (a : ℝ) (i : Fin 2) :
    let p := T.σ (a, 0)
    let v := T.J a (Pi.single i 1)
    bil (Coord.hessian g h.gap p) v v =
      bil (g p) (-Coord.gradUp g h.gap p)
        ((flat 4).accel g (fun s => T.σ (a, Pi.single i s)) 0) := by
  let L := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
  let f := (fun y => T.σ (a, y)) ∘ L
  have f0 : f 0 = T.σ (a, 0) := by simp [f]
  have fc : CdAt line (flat 4) 2 f 0 := by
    rw [cdAt_iff_contDiffAt]
    exact ContDiffAt.comp (f := fun s => (a, L s)) (g := T.σ) _
      (by rw [map_zero]; exact (T.cd E.horizon _).of_le (by decide))
      (contDiffAt_const.prodMk L.contDiff.contDiffAt)
  have fd : vel (flat 4) f 0 = T.J a (Pi.single i 1) := by
    rw [vel_eq_deriv]
    exact (HasFDerivAt.comp (g := fun y => T.σ (a, y)) _
      (by rw [map_zero]; exact T.J_deriv E.horizon _) L.hasFDerivAt).hasDerivAt.deriv
  have k := (along_flat (g := g) fc ((E.horizon.reg.cd_gap_zero trivial
    (show h.gap (f 0) = 0 from T.zero E.horizon _)).of_le (by decide))).2
  rw [show h.gap ∘ f = fun _ => 0 from funext fun _ => T.zero E.horizon _, fd, f0] at k
  intro p v
  rw [bil_neg_left, inner E, eq_neg_iff_add_eq_zero]
  exact k.unique (by simp; exact hasDerivAt_const _ _)

variable [ConnectAPI] [Area.Optical.API]

open scoped Matrix.Norms.Elementwise in
theorem trace (a : ℝ) (ha : gram (Lor.ofSlice g) T.σ (a, 0) = 1) :
    ∑ i : Fin 2, bil (Coord.hessian g h.gap (T.σ (a, 0)))
      (T.J a (Pi.single i 1)) (T.J a (Pi.single i 1)) < 0 := by
  have hr := T.regular E.horizon a ha
  obtain ⟨b, ab, hb⟩ := T.growth E hr a
  obtain ⟨r, rpos, re⟩ := ray_eq E T ((T.cd E.horizon a).differentiableAt (by decide))
  simp only [hess_eq E T a, re, bil_smul_left, ← Finset.mul_sum]
  apply mul_neg_of_pos_of_neg rpos
  refine Area.Optical.API.growth (g := Lor.ofSlice g) (σ := T.σ) ab (U := univ) ?_ ?_ ha hb
  · exact Lor.regular_ofSlice (fun x _ => E.slice x) isOpen_univ
      (E.smooth.of_le (by decide)).contDiffOn
  intro t _
  refine ⟨trivial, ?_, ?_, ?_, T.gram_det_pos E.horizon t E.slice hr⟩
  · rw [Mfd.ricci_flat]
    exact E.ricci _ (T.zero E.horizon _)
  · rw [cdAt_iff_contDiffAt]
    exact T.cd E.horizon t
  · filter_upwards [(T.cd E.horizon t).eventually (by decide)] with z hz
    exact radical E T (hz.differentiableAt (by decide))

theorem expanding {p} (hp : h.gap p = 0) :
    Expanding (Lor.ofSlice g) p h.gap (fun x => x 0) := by
  have dt (v : V 4) : fderiv ℝ (fun x => x 0) p v = v 0 := by
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact DFunLike.congr_fun L.hasFDerivAt.fderiv v
  refine ⟨(E.horizon.reg.cd_gap_zero trivial hp).of_le (by decide), by fun_prop, future E hp,
    (null E hp).1, by rw [dt]; exact (null E hp).2, ?_⟩
  intro e he hz ht
  simp only [dt] at ht
  obtain ⟨S, hp', hj⟩ := Tube.make E.horizon hp e hz ht
  have ha : gram (Lor.ofSlice g) S.σ (p 0, 0) = 1 := by
    ext i j
    rw [gram, Matrix.of_apply, hp', S.col_J E.horizon, S.col_J E.horizon, hj, hj, Matrix.one_apply]
    exact he i j
  have h := trace E S _ ha
  simp only [hj, hp'] at h
  exact h

end Glow

public theorem glowAPI [ConnectAPI] [Area.Optical.API] : GlowAPI :=
  ⟨fun E _ hp => Glow.expanding E hp⟩

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.Barrier.glowAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
