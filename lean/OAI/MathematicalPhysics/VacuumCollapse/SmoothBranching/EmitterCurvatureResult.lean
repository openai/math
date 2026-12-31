module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Curvature conclusions for tracked emitters (Ih1.3, end of Ap)

The nonvanishing test, and the strict winding test when requested, are hypotheses
on the station. We show both the unboundedness conclusion and the winding conclusion
for actual emitters. The interfaces implemented are `KAPI` (also used for other
purposes) and `WindsAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology
open scoped Matrix

/-! ## Naturality, continuity and scaling of quadratic curvature invariants

We give the continuity and scaling arguments for the full pair, and naturality
for the Kretschmann scalar (the pseudoscalar is not needed invariantly).
-/

section

namespace Curvature

/-! `k` is invariant under pullback by an invertible matrix.
Group indices in pairs. Then `k` is a trace, and invariance follows by applying
matrix pullback with the Kronecker square of the change-of-frame matrix.
-/

open scoped Kronecker

private abbrev Ix := Fin 4 × Fin 4

private def pairs (r : T4 4) : Matrix Ix Ix ℝ :=
  Matrix.of fun i j => r i.1 i.2 j.1 j.2

private def sqMat (A : Mat 4 4) : Matrix Ix Ix ℝ := A ⊗ₖ A

private lemma sqMat_mul (A B : Mat 4 4) : sqMat (A * B) = sqMat A * sqMat B :=
  Matrix.mul_kronecker_mul A B A B

private lemma sqMat_transpose (A : Mat 4 4) : sqMat Aᵀ = (sqMat A)ᵀ := rfl

private lemma contract_trace (r s : T4 4) :
    contract r s = (pairs r * pairs s).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

private lemma pairs_swapped (r : T4 4) : pairs (swapped r) = (pairs r)ᵀ := rfl

private lemma pairs_raise (g : Mat 4 4) (r : T4 4) :
    pairs (raise g r) = sqMat g⁻¹ * pairs r := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

private lemma pairs_pull (r : T4 4) (A : Mat 4 4) :
    pairs (pull4 r A) = (sqMat A)ᵀ * pairs r * sqMat A := by
  rw [Matrix.mul_assoc]
  refine Matrix.ext fun i j => ?_
  simp only [pairs, pull4, eval4, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sqMat, Matrix.col_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ac_rfl

private lemma trace_pull {B R H H' : Matrix Ix Ix ℝ}
    (h : B * H' * Bᵀ = H) :
    (H' * (Bᵀ * R * B) * (H' * (Bᵀ * R * B)ᵀ)).trace = (H * R * (H * Rᵀ)).trace := by
  rw [← h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ B]
  simp only [Matrix.mul_assoc]

private lemma sqMat_pull_inv (A g : Mat 4 4) (h : A.det ≠ 0) :
    sqMat A * sqMat (Aᵀ * g * A)⁻¹ * (sqMat A)ᵀ = sqMat g⁻¹ := by
  rw [← sqMat_transpose, ← sqMat_mul, ← sqMat_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mul_assoc A, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
  rwa [Matrix.det_transpose, isUnit_iff_ne_zero]

lemma k_pull (A g : Mat 4 4) (h : A.det ≠ 0) (r : T4 4) :
    k (pull g A) (pull4 r A) = k g r := by
  simp only [k, contract_trace, pairs_raise, pairs_swapped, pairs_pull]
  exact trace_pull (sqMat_pull_inv A g h)

/-! Behavior under constant rescaling `(g,r) ↦ (c g, c r)`. -/

private lemma raise_smul (g : Mat 4 4) (r : T4 4) {c : ℝ} (hc : c ≠ 0) :
    raise (c • g) (c • r) = c⁻¹ • raise g r := by
  funext i j k l
  simp only [raise, Coord.inv_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

private lemma sqrt_det_smul (c : ℝ) (g : Mat 4 4) :
    Real.sqrt |(c • g).det| = c ^ 2 * Real.sqrt |g.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, show c ^ 4 = (c ^ 2)^2 from (pow_mul c 2 2),
    abs_mul, abs_of_nonneg (sq_nonneg (c ^ 2)), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]

private lemma dual_smul (g : Mat 4 4) (r : T4 4) {c : ℝ} (hc : c ≠ 0) :
    dual (c • g) (c • r) = c⁻¹ • dual g r := by
  funext i j k l
  simp only [dual, sqrt_det_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_inv]
  field_simp

private lemma swapped_smul (r : T4 4) (c : ℝ) : swapped (c • r) = c • swapped r := rfl

private lemma contract_smul (r s : T4 4) (c : ℝ) :
    contract (c • r) (c • s) = c^2 * contract r s := by
  simp only [contract, pow_two, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _

lemma k_smul (g : Mat 4 4) (r : T4 4) {c : ℝ} (hc : c ≠ 0) :
    k (c • g) (c • r) = c⁻¹^2 * k g r := by
  rw [k, k, swapped_smul, raise_smul g _ hc, raise_smul g _ hc, contract_smul]

lemma p_smul (g : Mat 4 4) (r : T4 4) {c : ℝ} (hc : c ≠ 0) :
    p (c • g) (c • r) = c⁻¹^2 * p g r := by
  rw [p, p, swapped_smul, dual_smul g _ hc, raise_smul g _ hc, contract_smul]

/-! Continuity on nondegenerate metrics. -/

variable {ι : Type} {L : Filter ι} {R S : ι → T4 4} {r s : T4 4}
  {G : ι → Mat 4 4} {g : Mat 4 4}

private lemma tends_comp :
    Tendsto R L (𝓝 r) ↔ ∀ i j k l, Tendsto (fun u => R u i j k l) L (𝓝 (r i j k l)) := by
  simp only [T4, tendsto_pi_nhds]

private lemma tends_swapped (hr : Tendsto R L (𝓝 r)) :
    Tendsto (fun u => swapped (R u)) L (𝓝 (swapped r)) :=
  tends_comp.mpr fun i j k l => (tends_comp.mp hr) k l i j

private lemma tends_contract (hr : Tendsto R L (𝓝 r)) (hs : Tendsto S L (𝓝 s)) :
    Tendsto (fun u => contract (R u) (S u)) L (𝓝 (contract r s)) := by
  unfold contract
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  exact (tends_comp.mp hr i j k l).mul (tends_comp.mp hs k l i j)

private lemma tends_raise (hg : g.det ≠ 0) (hG : Tendsto G L (𝓝 g))
    (hR : Tendsto R L (𝓝 r)) :
    Tendsto (fun u => raise (G u) (R u)) L (𝓝 (raise g r)) := by
  have hi : ContinuousAt Inv.inv g := continuousAt_matrix_inv g (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hg)
  have he (i j : Fin 4) : Tendsto (fun u => (G u)⁻¹ i j) L (𝓝 (g⁻¹ i j)) :=
    ((continuous_id.matrix_elem i j).tendsto _).comp (hi.tendsto.comp hG)
  refine tends_comp.mpr fun i j k l => ?_
  unfold raise
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact ((he i a).mul (he j b)).mul (tends_comp.mp hR a b k l)

private lemma tends_dual (hg : g.det ≠ 0) (hG : Tendsto G L (𝓝 g))
    (hR : Tendsto R L (𝓝 r)) :
    Tendsto (fun u => dual (G u) (R u)) L (𝓝 (dual g r)) := by
  have hd : Tendsto (fun u => (G u).det) L (𝓝 g.det) :=
    (continuous_id.matrix_det.tendsto _).comp hG
  have hn := (Real.sqrt_pos.mpr (abs_pos.mpr hg)).ne'
  refine tends_comp.mpr fun i j k l => ?_
  unfold dual
  refine ((hd.abs.sqrt.inv₀ hn).neg.div_const 2).mul ?_
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact tendsto_const_nhds.mul (tends_comp.mp hR a b k l)

lemma tends_k (hg : g.det ≠ 0) (hG : Tendsto G L (𝓝 g)) (hR : Tendsto R L (𝓝 r)) :
    Tendsto (fun u => k (G u) (R u)) L (𝓝 (k g r)) :=
  tends_contract (tends_raise hg hG hR) (tends_raise hg hG (tends_swapped hR))

lemma tends_p (hg : g.det ≠ 0) (hG : Tendsto G L (𝓝 g)) (hR : Tendsto R L (𝓝 r)) :
    Tendsto (fun u => p (G u) (R u)) L (𝓝 (p g r)) :=
  tends_contract (tends_dual hg hG hR) (tends_raise hg hG (tends_swapped hR))

end Curvature

namespace Coord.IsMetricAt
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable {g : V 4 → Mat 4 4} {x : V 4}

lemma K_continuousAt (hg : IsMetricAt 2 g x) : ContinuousAt (K g) x :=
  Curvature.tends_k hg.det_ne hg.contDiffAt.continuousAt
    (hg.riemann_contDiffAt (s := 0) (by decide)).continuousAt

lemma P_continuousAt (hg : IsMetricAt 2 g x) : ContinuousAt (P g) x :=
  Curvature.tends_p hg.det_ne hg.contDiffAt.continuousAt
    (hg.riemann_contDiffAt (s := 0) (by decide)).continuousAt

end Coord.IsMetricAt

attribute [local irreducible] CdWithinAt

lemma Lor.kretsch_inChart [CurvatureAPI] {M : Mfd 4} {g : Lor M} {x : M}
    {e : OpenPartialHomeomorph M (V 4)} (hg : M.IsMetricAt 2 g.mat x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat 4) M 3 e.symm (e x)) :
    Coord.K (M.inChart g.mat e) (e x) = g.kretsch x := by
  rw [Coord.K, hg.riemann_inChart he hx hd, Mfd.inChart, Mfd.pullback, e.left_inv hx]
  exact Curvature.k_pull _ _ (he.det_jac_symm_ne (e.map_source hx)) _

theorem makeKAPI [CurvatureAPI] : KAPI where
  kretsch_continuousAt {M g U x} hg hx := by
    apply ((hg.isMetricAt hx).coord.K_continuousAt.comp
      ((M.chart x).continuousAt (M.mem x))).congr
    filter_upwards [hg.isOpen.mem_nhds hx, (M.chart x).open_source.mem_nhds (M.mem x)]
      with y hy hy'
    exact Lor.kretsch_inChart (hg.isMetricAt hy) (M.isChart x) hy'
      (cdAt_chart_symm (hg.regAt hy) hy')
  kretsch_chart {M g U x e} hg hx he hxe :=
    (Lor.kretsch_inChart (hg.isMetricAt hx) (he.of_le (by decide)) hxe
      (he.symm_cdAt (e.map_source hxe))).symm
  kretsch_iso {M N g h U W f x} hf hh hx := by
    have hg := hh.isMetricAt (hf.mapsTo hx)
    have he := hf.eventuallyEq_mat hx
    have hd := hf.det x hx
    rw [Lor.kretsch, Lor.kretsch, ← he.eq_of_nhds, ← M.riemann_congr he,
      hg.riemann_pullback (hf.cdAt hx) hd]
    exact (Curvature.k_pull _ _ hd _).symm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeKAPI

lemma Curvature.tends_complex {ι : Type} {F : Filter ι} {r i : ι → ℝ} {x y : ℝ}
    (hr : Tendsto r F (𝓝 x)) (hi : Tendsto i F (𝓝 y)) :
    Tendsto (fun t => Complex.mk (r t) (i t)) F (𝓝 (Complex.mk x y)) :=
  (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hr.prodMk_nhds hi)

lemma Lor.Regular.curvaturePair_continuousAt {M : Mfd 4} {g : Lor M} {x : M} {U : Set M}
    {e : OpenPartialHomeomorph M (V 4)} (hg : g.Regular 2 U) (hx : x ∈ U)
    (he : IsChart M 3 e) (hxe : x ∈ e.source) :
    ContinuousAt (g.curvaturePair e) x := by
  have hm := (hg.isMetricAt hx).inChart he hxe
  have ht := (e.continuousAt hxe).tendsto
  exact (Curvature.tends_complex hm.K_continuousAt hm.P_continuousAt).comp ht

end

/-! ## Winding stability

Continuous paths in the punctured plane with change of argument strictly larger in
magnitude than one revolution cover every radial direction; this strict change
persists under small uniform perturbations.
-/

open scoped Real

section
namespace Emitter

lemma phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  rw [phase, phase, phase, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

lemma phase_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : phase (r • z) = phase z := by
  have h : phase r = 1 := by
    rw [phase, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [Complex.real_smul, phase_mul, h, one_mul]

private lemma phase_arg {z : ℂ} (h : z ≠ 0) :
    phase z = Complex.exp (z.arg * Complex.I) := by
  rw [phase, div_eq_iff_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)),
    mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

variable {f : ℝ → ℂ} {a b : ℝ}

lemma Turns.covers (h : Turns f a b) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc a b, phase (f t) = z := by
  obtain ⟨hab, -, -, θ, hc, hp, hθ⟩ := h
  let e (r : ℝ) := Complex.exp (r * Complex.I)
  have he : Function.Periodic e (2 * π) := by
    intro r
    unfold e
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul]
    exact Complex.exp_periodic _
  have hze : z ∈ e '' Icc (min (θ a) (θ b)) (min (θ a) (θ b) + 2 * π) := by
    rw [he.image_Icc Real.two_pi_pos]
    exact ⟨z.arg, by simpa only [hz, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I z⟩
  obtain ⟨r, hr, heq⟩ := hze
  have hr' : r ∈ uIcc (θ a) (θ b) := by
    refine ⟨hr.1, hr.2.trans ?_⟩
    rw [← le_sub_iff_add_le', max_sub_min_eq_abs]
    exact hθ.le
  have hr'' : r ∈ θ '' Icc a b := by
    rw [← uIcc_of_le hab.le] at hc ⊢
    exact intermediate_value_uIcc hc hr'
  obtain ⟨t, ht, rfl⟩ := hr''
  exact ⟨t, ht, (hp t ht).trans heq⟩

/-- Stability of the strict test for convergence uniform on compact sets. -/
lemma Turns.stable {ι : Type} {l : Filter ι} {F : ι → ℝ → ℂ} (h : Turns f a b)
    (ht : ∀ t ∈ Icc a b, Tendsto (fun p => F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (f t)))
    (hc : ∀ᶠ i in l, ∀ t ∈ Icc a b, ContinuousAt (F i) t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, (∀ t ∈ Icc a b, c < ‖F i t‖) ∧ Turns (F i) a b := by
  obtain ⟨hab, hfc, hne, θ, hθ, hphase, hturn⟩ := h
  -- Pick c below the minimum modulus.
  have hcont : ContinuousOn f (Icc a b) :=
    fun t ht => (hfc t ht).continuousWithinAt
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hab.le) hcont.norm
  obtain ⟨c, hc0, hcx⟩ := exists_between (norm_pos_iff.mpr (hne x hx))
  refine ⟨c, hc0, ?_⟩
  -- The ratio converges to one. Eventually it stays within the slit plane
  -- throughout the interval, so a continuous argument follows from the limit's.
  let r (i : ι) (t : ℝ) := F i t / f t
  have hr (t : ℝ) (ht' : t ∈ Icc a b) :
      Tendsto (fun p => r p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 1) := by
    rw [← div_self (hne t ht')]
    exact (ht t ht').div ((hfc t ht').tendsto.comp tendsto_snd) (hne t ht')
  have hev : ∀ᶠ i in l, ∀ t ∈ Icc a b, c < ‖F i t‖ ∧ r i t ∈ Complex.slitPlane := by
    have hprod : ∀ᶠ p in l ×ˢ 𝓝ˢ (Icc a b),
        c < ‖F p.1 p.2‖ ∧ r p.1 p.2 ∈ Complex.slitPlane := by
      apply isCompact_Icc.mem_prod_nhdsSet_of_forall
      intro t ht'
      exact ((ht t ht').norm.eventually (lt_mem_nhds <| hcx.trans_le (hm ht'))).and
        ((hr t ht').eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
    exact hprod.curry.mono fun i hi t ht' => subset_of_mem_nhdsSet hi ht'
  let θ' (i : ι) (t : ℝ) := (r i t).arg + θ t
  have hθ' (t : ℝ) (ht' : t ∈ Icc a b) :
      Tendsto (fun i => θ' i t) l (𝓝 (θ t)) := by
    have ht1 : Tendsto (fun i => r i t) l (𝓝 1) :=
      (hr t ht').comp (tendsto_id.prodMk tendsto_const_nhds)
    have ht2 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp ht1
    simpa only [Function.comp_apply, θ', Complex.arg_one, zero_add] using ht2.add_const (θ t)
  have hd := ((hθ' b (right_mem_Icc.mpr hab.le)).sub
    (hθ' a (left_mem_Icc.mpr hab.le))).abs
  filter_upwards [hc, hev, hd.eventually (lt_mem_nhds hturn)] with i hci hi hti
  refine ⟨fun t ht' => (hi t ht').1, hab, hci, ?_, θ' i, ?_, ?_, hti⟩
  · exact fun t ht' => norm_pos_iff.mp (hc0.trans (hi t ht').1)
  · have hrc : ContinuousOn (r i) (Icc a b) := fun t ht' =>
      ((hci t ht').div (hfc t ht') (hne t ht')).continuousWithinAt
    exact (Complex.continuousOn_arg.comp hrc fun t ht' => (hi t ht').2).add hθ
  · intro t ht'
    have heq : F i t = r i t * f t := (div_mul_cancel₀ _ (hne t ht')).symm
    unfold θ'
    rw [heq, phase_mul, hphase t ht', phase_arg (Complex.slitPlane_ne_zero (hi t ht').2),
      Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma Turns.spins {u v T : ℝ} (h : Turns f u v) (hsub : Icc u v ⊆ Icc 0 T)
    (ha : a < 0)
    {G : ℝ → ℂ} {d : ℕ → ℝ} {τ : ℕ → ℝ → ℝ}
    (hconv : ∀ t ∈ Icc 0 T,
      Tendsto (fun p => d p.1 • G (τ p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (f t)))
    (hc : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ContinuousAt (fun s => d n • G (τ n s)) t)
    (hτ : ∀ᶠ n in atTop, 0 < d n ∧ τ n T < 0 ∧
      ContinuousOn (τ n) (Icc 0 T) ∧ StrictMonoOn (τ n) (Icc 0 T))
    (h0 : Tendsto (fun n => τ n 0) atTop (𝓝 0))
    (hT : Tendsto (fun n => τ n T ^ 2 / d n) atTop atTop) : Spins G a := by
  intro b hb B _
  obtain ⟨c, hc0, hev⟩ := h.stable (F := fun n t => d n • G (τ n t))
    (fun t ht => hconv t (hsub ht)) (hc.mono fun n hcn t ht => hcn t (hsub ht))
  have hm : max a b < 0 := max_lt ha hb
  obtain ⟨n, hn, ⟨hd, hend, hcont, hmono⟩, hstart, hlarge⟩ :=
    (hev.and (hτ.and ((h0.eventually (lt_mem_nhds hm)).and
      (hT.eventually (eventually_gt_atTop (B / c)))))).exists
  have hu := hsub (left_mem_Icc.mpr h.1.le)
  have hv := hsub (right_mem_Icc.mpr h.1.le)
  have hle := hu.1.trans hu.2
  have hbefore := max_lt_iff.mp (hstart.trans_le
    (hmono.monotoneOn (left_mem_Icc.mpr hle) hu hu.1))
  have hlast := hmono.monotoneOn hv (right_mem_Icc.mpr hle) hv.2
  -- Take this window's image segment in affine parameter.
  refine ⟨τ n u, τ n v, hbefore.1, hbefore.2, hmono hu hv h.1,
    hlast.trans_lt hend, ?_, ?_⟩
  · intro t ht
    have hsq : τ n T ^ 2 ≤ t ^ 2 := by
      rw [← neg_sq (τ n T), ← neg_sq t]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hend.le)
        (neg_le_neg (ht.2.trans hlast)) _
    have hlow : c < d n * ‖G t‖ := by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h.1.le (hcont.mono hsub) ht
      simpa only [norm_smul, Real.norm_of_nonneg hd.le] using hn.1 s hs
    calc
      B < τ n T ^ 2 / d n * c := (div_lt_iff₀ hc0).mp hlarge
      _ ≤ t ^ 2 / d n * (d n * ‖G t‖) :=
        mul_le_mul (div_le_div_of_nonneg_right hsq hd.le) hlow.le hc0.le
          (div_nonneg (sq_nonneg _) hd.le)
      _ = t ^ 2 * ‖G t‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
  · intro z hz
    obtain ⟨s, hs, he⟩ := hn.2.covers z hz
    rw [phase_smul hd] at he
    exact ⟨τ n s, ⟨hmono.monotoneOn hu (hsub hs) hs.1,
      hmono.monotoneOn (hsub hs) hv hs.2⟩, he⟩

/-! ## Curvature conclusions -/

namespace Lift

variable {p : Profile} {s : Station p} {g : MatField} {massive : Bool} {T : Track}
    {N : Mfd 4} {e : OpenPartialHomeomorph N (V 4)}
    {G : Lor N} {U : Set N} {γ : ℝ → Tangent N} {winding : Bool}

@[expose] def pair (g : MatField) (x : V 4) : ℂ :=
  ⟨Coord.K g x, Coord.P g x⟩

lemma pair_congr {g' : MatField} {x : V 4} (h : g =ᶠ[𝓝 x] g') :
    pair g x = pair g' x := by
  unfold pair Coord.K Coord.P
  rw [Coord.riemann_congr h, h.eq_of_nhds]

lemma pair_window (a L : ℝ) (hL : L ≠ 0) (x : V 4) :
    pair (Coord.window g a L) x = L ^ 4 • pair g (tx a 0 + x) := by
  have h := inv_ne_zero (pow_ne_zero 2 hL)
  unfold pair Coord.K Coord.P
  rw [Coord.riemann_window _ _ hL, Coord.window, Curvature.k_smul _ _ h,
    Curvature.p_smul _ _ h, inv_inv, ← pow_mul]
  symm
  apply Complex.ext
  · exact Complex.smul_re _ _
  · exact Complex.smul_im _ _

open scoped Matrix.Norms.Elementwise in
lemma pair_convergence {G : ℕ → MatField} {x : V 4}
    (h : Coord.TendsMetricAt 2 atTop G g x) :
    Tendsto (fun p => pair (G p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (pair g x)) := by
  have hn := h.metric.det_ne
  have hg := h.tends.tendsto
  have hr := (h.riemann (k := 0) (by decide)).tendsto
  exact Curvature.tends_complex (Curvature.tends_k hn hg hr) (Curvature.tends_p hn hg hr)

variable (h : Lift p s g massive T e G U γ) {ρ : ℝ} (hg : GoodBasic p s g ρ)
include h hg

/-- Windowed convergence of both invariants. The position tracks in the same
coordinates in which the window metric converges, so this holds as a joint limit
in window index and within-window time. -/
private lemma pair_tracks {t} (ht : t ∈ uIcc 0 p.P) :
    Tendsto (fun q : ℕ × ℝ =>
      s.L q.1 ^ 4 • G.curvaturePair e (γ (T.param (p.a q.1 + q.2))).base)
      (atTop ×ˢ 𝓝 t) (𝓝 (pair s.g (s.pos t))) := by
  let x (q : ℕ × ℝ) := tx q.2 (T.η (p.a q.1 + q.2)).1
  have hx : Tendsto x (atTop ×ˢ 𝓝 t) (𝓝 (s.pos t)) :=
    ((txCLE 3).continuous.tendsto _).comp
      (tendsto_snd.prodMk_nhds (h.track t ht).fst_nhds)
  have hm := hg.conv t ht _ (hg.stays.mem t ht)
  apply ((pair_convergence hm).comp (tendsto_fst.prodMk hx)).congr'
  have ha : Tendsto (fun q : ℕ × ℝ => p.a q.1 + q.2) (atTop ×ˢ 𝓝 t) atTop :=
    (hg.a_tendsto.comp tendsto_fst).atTop_add tendsto_snd
  filter_upwards [ha.eventually (eventually_ge_atTop T.t₀)] with q hq
  have he : tx (p.a q.1) 0 + x q = T.pos (p.a q.1 + q.2) := by
    unfold x
    rw [← tx_add, zero_add]
    rfl
  rw [Function.comp_apply, Station.window, pair_window _ _ (hg.scale _).ne', he,
    ← pair_congr (h.metric hq), Lor.curvaturePair, h.base hq]
  rfl

private lemma scale_compare :
    Tendsto (fun n => T.param (p.a n + p.P) ^ 2 / s.L n ^ 4) atTop atTop := by
  have hθ : 1 < s.θ ^ 2 / ρ ^ 4 := by
    apply (one_lt_div (pow_pos hg.ρ_pos 4)).mpr
    simpa only [← pow_mul] using pow_lt_pow_left₀ hg.blow (sq_nonneg _) (show 2 ≠ 0 by decide)
  simpa only [neg_sq, p.a_succ] using
    ((h.remaining_ratio.succ.pow 2).div (hg.ratio_L.pow 4)).tendsto_atTop hθ

private lemma unbounded [KAPI] (hw : s.Curvature winding) (B : ℝ) :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), B < t ^ 2 * |G.kretsch (γ t).base| := by
  obtain ⟨t, ht, hpeak⟩ := hw.peak
  have ha : Tendsto (fun n => p.a n + t) atTop atTop :=
    hg.a_tendsto.atTop_add tendsto_const_nhds
  apply (h.limit.comp ha).frequently
  apply Eventually.frequently
  -- Sample at a fixed phase with nonzero limiting Kretschmann scalar.
  have hp := (h.pair_tracks hg ht).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hk := ((Complex.continuous_re.tendsto _).comp hp).abs
  have hp' : 0 < |(pair s.g (s.pos t)).re| := abs_pos.mpr hpeak
  have htend := (h.scale_compare hg).atTop_mul_pos hp' hk
  rw [uIcc_of_le hg.period.le] at ht
  filter_upwards [htend.eventually (eventually_gt_atTop B),
    ha.eventually (eventually_ge_atTop T.t₀)] with n hn hdom
  have hd := pow_pos (hg.scale n) 4
  rw [Function.comp_apply, h.regular.kretsch_chart (h.inU hdom) h.chart (h.source hdom)]
  simp only [Function.comp_apply, id_eq, Complex.smul_re, smul_eq_mul, abs_mul,
    abs_of_pos hd, ← mul_assoc, div_mul_cancel₀ _ hd.ne'] at hn
  have hle : p.a n + t ≤ p.a n + p.P := by gcongr; exact ht.2
  have hsq : T.param (p.a n + p.P) ^ 2 ≤ T.param (p.a n + t) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_neg (h.param_neg _ (hdom.trans hle)), abs_of_neg (h.param_neg _ hdom)]
    exact neg_le_neg (h.toTracks.strictMono.monotoneOn hdom (hdom.trans hle) hle)
  exact hn.trans_le (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))

private lemma winds (hw : s.Curvature winding) (hwind : winding) :
    G.Winds (T.param T.t₀) (fun t => (γ t).base) := by
  refine ⟨e, h.chart, ?_, ?_⟩
  · intro t ht
    have ht' := Ioo_subset_Ico_self ht
    rw [← h.toTracks.image] at ht'
    obtain ⟨_, ht', rfl⟩ := ht'
    exact h.source ht'
  intro z
  obtain ⟨u, v, huv, ht⟩ := hw.winds hwind
  refine ht.spins (τ := fun n t => T.param (p.a n + t)) huv (h.param_neg _ self_mem_Ici)
    ?_ ?_ ?_ ?_ (h.scale_compare hg)
  · intro t ht
    have ha := (((hg.ratio_L.tendsto_zero hg.ρ_lt).pow 4).smul_const z).comp
      (tendsto_fst (g := 𝓝 t))
    simpa only [zero_pow (by decide : 4 ≠ 0), zero_smul, sub_zero, Function.comp_apply,
      ← smul_sub] using! (h.pair_tracks hg (Icc_subset_uIcc ht)).sub ha
  · -- Continuity in within-window time.
    filter_upwards [hg.eventually.mp ((eventually_ge_atTop T.t₀).and h.cont_tail)] with n hn
    intro t ht
    obtain ⟨hdom, hc⟩ := hn t (Icc_subset_uIcc ht)
    have hc' := h.regular.curvaturePair_continuousAt (h.inU hdom) h.chart (h.source hdom)
    have hc'' := (hc'.comp_of_eq hc rfl).comp (h.deriv _ hdom).continuousAt
    exact (continuousAt_const (y := s.L n ^ 4)).smul
      ((hc''.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const)
  · filter_upwards [hg.eventually.mp (eventually_ge_atTop T.t₀)] with n hn
    refine ⟨pow_pos (hg.scale n) 4, h.param_neg _ (hn _ right_mem_uIcc), ?_, ?_⟩
    · exact h.toTracks.continuous.comp (continuousOn_const.add continuousOn_id)
        fun t ht => hn t (Icc_subset_uIcc ht)
    · exact fun _ hx _ hy hxy => h.toTracks.strictMono
        (hn _ (Icc_subset_uIcc hx)) (hn _ (Icc_subset_uIcc hy)) (by gcongr)
  · exact (h.limit.comp (hg.a_tendsto.atTop_add tendsto_const_nhds)).mono_right
      nhdsWithin_le_nhds

end Lift

theorem makeWindsAPI [KAPI] : WindsAPI where
  curvature h hg hw := ⟨h.unbounded hg hw, h.winds hg hw⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.makeWindsAPI

end Emitter
end

namespace Lor

/-- Both signs of unbounded Kretschmann curvature, as used in the reflecting case. -/
lemma Winds.signedK_fast [KAPI] {M : Mfd 4} {g : Lor M} {a : ℝ} {γ : ℝ → M} {U : Set M}
    (h : g.Winds a γ) (hg : g.Regular 2 U) (hm : MapsTo γ (Ioo a 0) U)
    {s : ℝ} (hs : |s| = 1) (B : ℝ) :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), B < t ^ 2 * (s * g.kretsch (γ t)) := by
  obtain ⟨e, he, he', hspin⟩ := h
  specialize hspin 0
  simp only [sub_zero] at hspin
  rw [(nhdsLT_basis _).frequently_iff]
  intro b hb
  obtain ⟨u, v, hau, hbu, -, hv, hlo, hcov⟩ :=
    hspin b hb (max B 1) (lt_max_of_lt_right zero_lt_one)
  obtain ⟨t, ht, hp⟩ := hcov s (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have ht0 := ht.2.trans_lt hv
  refine ⟨t, ⟨hbu.trans_le ht.1, ht0⟩, ?_⟩
  let z := (g.curvaturePair e ∘ γ) t
  have hz : max B 1 < t ^ 2 * ‖z‖ := hlo t ht
  have hp' := congrArg Complex.re hp
  rw [Emitter.phase, Complex.div_ofReal_re, Complex.ofReal_re] at hp'
  have hz' := max_lt_iff.mp hz
  have pos : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans hz'.2) (sq_nonneg _)
  have hp'' : z.re = s * ‖z‖ := (div_eq_iff pos.ne').mp hp'
  have ht' : t ∈ Ioo a 0 := ⟨hau.trans_le ht.1, ht0⟩
  have hk : g.kretsch (γ t) = z.re := hg.kretsch_chart (hm ht') he (he' ht')
  rw [hk, hp'', ← mul_assoc s, ← sq, ← sq_abs s, hs, one_pow, one_mul]
  exact hz'.1

lemma Winds.signedK [KAPI] {M : Mfd 4} {g : Lor M} {a : ℝ} {γ : ℝ → M} {U : Set M}
    (h : g.Winds a γ) (hg : g.Regular 2 U) (hm : MapsTo γ (Ioo a 0) U)
    {s : ℝ} (hs : |s| = 1) (B : ℝ) :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), B < s * g.kretsch (γ t) := by
  have small : ∀ᶠ t : ℝ in 𝓝[<] 0, t ^ 2 ≤ 1 :=
    ((continuousAt_id.pow 2).eventually (ge_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  refine ((h.signedK_fast hg hm hs (max B 0)).and_eventually small).mono ?_
  rintro t ⟨hi, ht⟩
  obtain ⟨gt, pos⟩ := max_lt_iff.mp hi
  exact gt.trans_le (mul_le_of_le_one_left (pos_of_mul_pos_right pos (sq_nonneg _)).le ht)

end Lor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
