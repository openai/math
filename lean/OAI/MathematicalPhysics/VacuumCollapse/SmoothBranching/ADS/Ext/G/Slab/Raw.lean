module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Cartesian gauge operators

Here we verify basic identities on the spaces of `Base` for the
energy reduction. In particular:

* `omega_bRaw`, `lRaw_eq` (integration identities).
* pointwise bounds
* `B_rule`, `L_rule` and operator bounds.
* finite-dimensional modes and extraction of their coefficients.

For coercivity see `Ellipse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix TensorRing.Gen Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem D_comm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X3 → A} {x : X3} (h : ContDiffAt ℝ ∞ f x) (i j : I3) :
    D (D f) x i j = D (D f) x j i := by
  have t : Fine {x} f := by rintro _ rfl; exact h
  have e (i j : I3) : pd i (pd j f) x = D (D f) x i j :=
    (((Stencil.of_fine t).der.get j).pd_eq (Set.mem_singleton _) i)
  rw [← e, ← e]
  exact pd_comm (h.of_le (by norm_cast)) ..

section
variable (a b : M3)

theorem tf_mix (c : ℝ) : tf (c • a + b) = c • tf a + tf b := by
  ext i j
  simp only [tf, Matrix.of_apply, Matrix.trace_add, Matrix.trace_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem tf_symm : (tf a).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp [tf, add_comm, eq_comm]

theorem tf_self : mdot (tf a) b = mdot a (tf b) := by
  simp only [mdot, tf, Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
  tensor_ring

theorem tf_trace : (tf a).trace = 0 := by
  simp only [tf, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, ↓reduceIte]
  tensor_ring

theorem tf_twice : tf (tf a) = tf a := by
  conv_lhs => rw [tf]
  ext i j
  rw [Matrix.of_apply, tf_trace, (tf_symm a).apply i j]
  ring

private theorem tf_line : Line (fun _ => True) tf := fun c _ _ _ _ => tf_mix _ _ c

theorem tf_smul (c : ℝ) : tf (c • a) = c • tf a := tf_line.smul trivial c trivial

private def tfL : M3 →L[ℝ] M3 := LinearMap.toContinuousLinearMap
  { toFun := tf
    map_add' := fun _ _ => tf_line.add trivial trivial
    map_smul' := fun c a => tf_smul a c }

theorem tf_bound (a : Hy M3) : ‖tf a‖ ≲ ‖a‖ := by
  change ‖tfL a‖ ≲ _
  vgrow []

end

section

variable {U : Set X3}

theorem Stencil.clm {A C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {f : X3 → A} {p d}
    (h : Stencil U f p d) (T : A →L[ℝ] C) :
    Stencil U (fun x => T (f x)) p (fun x i => T (d x i)) := by
  have k : Fine U (fun x => T (f x)) := fun x hx =>
    T.contDiff.contDiffAt.comp x (h.fine x hx)
  refine ⟨k, fun _ hx _ => ?_, fun e => (h.supported e).via k ?_⟩
  · rw [pd_clm_comp T (h.diff hx), h.pd_eq hx]
  · intro x hx
    rw [hx, map_zero]

theorem stencil_tf {f : X3 → M3} {p d} (h : Stencil U f p d) :
    Stencil U (fun x => tf (f x)) p (fun x i => tf (d x i)) := h.clm tfL

/-- Matrix fed into tf for the strain. -/
def strainArg (m p : ℝ) (ξ : Smearing) (x : X3) : M3 :=
  Matrix.of fun i j => (D ξ x i).2 j + p * lead m x i * (ξ x).2 j

theorem strain_eq (m p : ℝ) (ξ : Smearing) :
    strain m p ξ = fun x => tf (strainArg m p ξ x) := rfl

variable {m : ℝ} {ξ : Smearing} (hU : U ⊆ ball m)

include hU

theorem stencil_arg (p : ℝ) (h : Test U ξ) :
    Stencil U (strainArg m p ξ) true (fun x k => Matrix.of fun i j =>
      (D (D ξ) x k i).2 j + (p * D (lead m) x k i * (ξ x).2 j +
        p * lead m x i * (D ξ x k).2 j)) := by
  apply usingStencil U (strainArg m p ξ)
  · unfold strainArg
    stencil [h, (stencil_lead hU).fine]
  · simp only [zero_mul, zero_add]
    exact id

theorem stencil_strain (p : ℝ) (h : Test U ξ) :
    Stencil U (strain m p ξ) true (fun x k => tf (Matrix.of fun i j =>
      (D (D ξ) x k i).2 j + (p * D (lead m) x k i * (ξ x).2 j +
        p * lead m x i * (D ξ x k).2 j))) := stencil_tf (stencil_arg hU p h)

theorem test_divW {f : X3 → M3} (h : Test U f) : Test U (divW m f) := by
  unfold divW
  stencil [h, (stencil_lead hU).fine]

private theorem fine_potential : Fine U (fun x => m / z m x) :=
  fun _ hx => contDiffAt_const.div (smooth_z m).contDiffAt (z_pos (hU hx)).ne'

theorem test_lDensity {φ} (k : Test U φ) (h : Test U ξ) :
    Test U (lDensity m φ ξ) := by
  unfold lDensity mdot
  stencil [h, k, (stencil_lead hU).fine, fine_potential hU,
    (stencil_strain hU 2 k).test, (stencil_strain hU 1 h).test]

theorem test_elliptic (h : Test U ξ) : Test U (elliptic m ξ) := by
  unfold elliptic
  stencil [h, (stencil_lead hU).fine, fine_potential hU,
    test_divW hU (stencil_strain hU 1 h).test]

end

theorem stencil_ψ3 (U : Set X3) :
    Stencil U (fun x => (ψ x)^3) false (fun x i => 3 * (ψ x)^2 * D ψ x i) := by
  simp only [pow_succ _ 2]
  have h := Stencil.of_global U smooth_ψ
  have s := h.square.mul h
  refine ⟨s.fine, fun x hx i => ?_, by simp⟩
  rw [s.pd_eq hx]; ring

theorem stencil_ψ4 (U : Set X3) :
    Stencil U (fun x => ((ψ x)^4)⁻¹) false
      (fun x i => -4 / (ψ x)^5 * D ψ x i) := by
  simp only [pow_succ _ 3]
  have s := ((stencil_ψ3 U).mul (Stencil.of_global U smooth_ψ)).inv
    fun x _ => (mul_pos (pow_pos (ψ_pos x) _) (ψ_pos x)).ne'
  refine ⟨s.fine, fun x hx i => ?_, by simp⟩
  rw [s.pd_eq hx]
  field_simp [(ψ_pos x).ne']
  ring

section

/-- Matrix fed to divW in the gauge expression. -/
def gaugeArg (u : FieldPair) (x : X3) : M3 :=
  ((ψ x)^4)⁻¹ • tf (u x).1

theorem gauge_eq (m : ℝ) (u : FieldPair) :
    gauge m u = fun x =>
      (-(ψ x)^3 * (u x).2.trace / 2, (2 : ℝ)⁻¹ • divW m (gaugeArg u) x) := rfl

variable {U : Set X3} {u : FieldPair}

theorem stencil_gaugeArg (h : Test U u) :
    Stencil U (gaugeArg u) true (fun x i =>
      (-4 / (ψ x)^5 * D ψ x i) • tf (u x).1 +
      ((ψ x)^4)⁻¹ • tf (D (fun y => (u y).1) x i)) :=
  (stencil_ψ4 U).smul (stencil_tf (.of_test h.fst))

variable {m : ℝ} {ξ : Smearing} (hU : U ⊆ ball m)

include hU

theorem test_gauge (h : Test U u) : Test U (gauge m u) := by
  rw [gauge_eq]
  simp only [Matrix.trace, Matrix.diag_apply]
  stencil [h, stencil_ψ3 U, test_divW hU (stencil_gaugeArg h).test]

theorem test_bRaw (h : Test U ξ) : PairTest U (bRaw m ξ) := by
  refine ⟨?_, fun _ => ⟨Matrix.isSymm_one.smul _, (tf_symm _).smul _⟩⟩
  unfold bRaw
  stencil [h, stencil_ψ3 U, stencil_ψ4 U, (stencil_strain hU 2 h).test]

end

section

variable (U : Set X3) (m : ℝ)

theorem line_strain (p : ℝ) : Line (Test U) (strain m p) := by
  intro c ξ η h k
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, strain, ← tf_mix]
  congr 1
  ext
  simp [line_D U c h k]
  ring

theorem line_bRaw : Line (Test U) (bRaw m) := by
  intro c ξ η h k
  funext x
  apply Prod.ext
  · simp only [bRaw, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      smul_smul, ← add_smul]
    congr 1; ring
  · simp only [bRaw, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
      line_strain U m 2 c h k, smul_add]
    rw [smul_comm _ c]

theorem line_divW : Line (Test U) (divW m) := by
  intro c f g h k
  funext x i
  simp only [divW, line_D U c h k, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem line_gauge : Line (Test U) (gauge m) := by
  intro c u v h k
  have e : gaugeArg (c • u + v) = c • gaugeArg u + gaugeArg v := by
    funext x
    simp only [gaugeArg, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, tf_mix, smul_add]
    rw [smul_comm _ c]
  funext x
  apply Prod.ext <;>
    simp [gauge_eq, e, line_divW U m c (stencil_gaugeArg h).test (stencil_gaugeArg k).test]
  · ring
  · exact smul_comm ..

variable {U m}

theorem line_elliptic (hU : U ⊆ ball m) : Line (Test U) (elliptic m) := by
  intro c ξ η h k
  funext x
  apply Prod.ext
  · simp only [elliptic, line_D U c h k, line_D U c h.der k.der, Pi.add_apply, Pi.smul_apply,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    tensor_ring
  · simp only [elliptic, line_strain U m 1 c h k,
      line_divW U m c (stencil_strain hU 1 h).test (stencil_strain hU 1 k).test,
      Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, smul_neg, neg_add]

end

/-! ## Integration identities -/

section

variable {m : ℝ} {φ ξ : Smearing} {u : FieldPair}

theorem tf_strain (m p : ℝ) (ξ : Smearing) (x : X3) :
    tf (strain m p ξ x) = strain m p ξ x := tf_twice _

theorem lRaw_eq (hφ : Test (ball m) φ) (hξ : Test (ball m) ξ) :
    lRaw m φ ξ = ∫ x, smearDot (φ x) (elliptic m ξ x) := by
  apply ibp (test_lDensity .rfl hφ hξ) (dotSmear.test hφ (test_elliptic .rfl hξ))
    (fun x i => (φ x).1 * (D ξ x i).1 + ∑ j, (φ x).2 j * strain m 1 ξ x i j)
  · stencil [hφ, hξ, (stencil_strain .rfl 1 hξ).test]
  · intro x _
    rw [lDensity, strain_eq _ 2, tf_self, tf_strain]
    simp only [strainArg, smearDot, mdot, dotProduct, elliptic, Pi.neg_apply, divW,
      Matrix.of_apply]
    unfold I3
    tensor_ring

private theorem gauge_mdot (u : FieldPair) (φ : Smearing) (m : ℝ) (x : X3) :
    mdot (u x).1 (bRaw m φ x).2 =
      mdot (gaugeArg u x) (strainArg m 2 φ x) / 2 := by
  simp only [bRaw, strain_eq, gaugeArg,
    (dotM.line _).smul trivial _ trivial, ← tf_self]
  have e := (dotM.line' (strainArg m 2 φ x)).smul trivial (((ψ x)^4)⁻¹)
    (x := tf (u x).1) trivial
  beta_reduce at e
  rw [e, smul_eq_mul, smul_eq_mul]
  ring

theorem omega_bRaw (hu : Test (ball m) u) (hφ : Test (ball m) φ) :
    omegaRaw u (bRaw m φ) = ∫ x, smearDot (gauge m u x) (φ x) := by
  have k := (test_bRaw .rfl hφ).toTest
  apply ibp _ (dotSmear.test (test_gauge .rfl hu) hφ)
    (fun x i => -(∑ j, (φ x).2 j * gaugeArg u x i j) / 2)
  · stencil [hφ, (stencil_gaugeArg hu).test]
  · intro x _
    rw [gauge_mdot, gauge_eq]
    simp only [smearDot, bRaw, mdot, dotProduct, strainArg, Matrix.of_apply, divW,
      Pi.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_apply, Matrix.one_apply]
    unfold I3
    tensor_ring
  · exact (dotM.test hu.snd k.fst).sub' (dotM.test hu.fst k.snd)

theorem gauge_bRaw (m : ℝ) (φ : Smearing) : gauge m (bRaw m φ) = 0 := by
  have z : tf 1 = 0 := by
    ext i j
    simp only [tf, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.zero_apply, ↓reduceIte]
    simp [eq_comm]
    split <;> norm_num
  have e : gaugeArg (bRaw m φ) = 0 := by
    funext x
    simp [gaugeArg, bRaw, tf_smul, z]
  rw [gauge_eq, e, (line_divW (ball m) m).zero Test.zero]
  ext <;> simp [bRaw, strain_eq, tf_trace]

theorem bRaw_iso (hφ : Test (ball m) φ) (hξ : Test (ball m) ξ) :
    omegaRaw (bRaw m φ) (bRaw m ξ) = 0 := by
  rw [omega_bRaw (test_bRaw .rfl hφ).toTest hξ, gauge_bRaw]
  simp [dotSmear.zero_left]

private theorem eInt (hφ : Test (ball m) φ) (hξ : Test (ball m) ξ) :
    Integrable (fun x => smearDot (φ x) (elliptic m ξ x)) :=
  (dotSmear.test hφ (test_elliptic .rfl hξ)).integrable

theorem lRaw_bilin (m : ℝ) :
    Bilin (Test (ball m)) (Test (ball m)) (lRaw m) := by
  constructor
  · intro η k c φ ξ hφ hξ
    beta_reduce
    rw [lRaw_eq (hφ.mix c hξ) k, lRaw_eq hφ k, lRaw_eq hξ k]
    simp only [Pi.add_apply, Pi.smul_apply, dotSmear.left]
    rw [integral_add ((eInt hφ k).const_mul c) (eInt hξ k), integral_const_mul, smul_eq_mul]
  · intro η k c φ ξ hφ hξ
    rw [lRaw_eq k (hφ.mix c hξ), lRaw_eq k hφ, lRaw_eq k hξ, line_elliptic .rfl c hφ hξ]
    simp only [Pi.add_apply, Pi.smul_apply, dotSmear.right]
    rw [integral_add ((eInt k hφ).const_mul c) (eInt k hξ), integral_const_mul, smul_eq_mul]

end

/-! ## Pointwise bounds -/

section

variable {m : Hy ℝ} {x : Hy X3}

/-- Components as a growth hint. -/
theorem h_info (ξ : Hy Smearing) (hx : Ev (x ∈ ball m)) :
    (‖D ξ x‖ ≲ ‖hval m ξ x‖) ∧
      (‖ξ x‖ ≲ ℓ m x * ‖hval m ξ x‖) := by
  unfold hval
  vgrow [hx.mono ℓ_pos]

theorem y_info (u : Hy FieldPair) (hx : Ev (x ∈ ball m)) :
    (‖D (fun y => (u y).1) x‖ ≲ ‖yval m u x‖) ∧
      (‖(u x).1‖ ≲ ℓ m x * ‖yval m u x‖) ∧
      (‖(u x).2‖ ≲ ‖yval m u x‖) := by
  unfold yval
  vgrow [hx.mono ℓ_pos]

theorem pi_bound {ι A : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup A]
    {f : Hy (ι → A)} {a : Hy ℝ} (h : ∀ i : Hy ι, ‖f i‖ ≲ a) : ‖f‖ ≲ a := by
  have e : Ev (‖f‖ = ‖f (Probe.champ f)‖) := .of_forall (Probe.pi f)
  ugrow [e, h (Probe.champ f)]

theorem trace_bound (a : Hy M3) : a.trace ≲ ‖a‖ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  slab_bound []

theorem strain_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    (p : ℝ) (ξ : Hy Smearing) :
    ‖strain m p ξ x‖ ≲ ‖hval m ξ x‖ := by
  unfold strain
  apply (tf_bound _).trans
  slab_bound [h_info ξ hx, lead_bound hm hx, hx.mono ℓ_pos]

theorem lDensity_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    (φ ξ : Hy Smearing) :
    lDensity m φ ξ x ≲ ‖hval m φ x‖ * ‖hval m ξ x‖ := by
  unfold lDensity
  slab_bound [local_bound hm hx, lead_bound hm hx, h_info φ hx, h_info ξ hx,
    strain_bound hm hx 2 φ, strain_bound hm hx 1 ξ,
    dotM.bound (strain m 2 φ x) (strain m 1 ξ x)]

theorem via_norm {A : Type} [Norm A] {x y : Hy A} {a : Hy ℝ} (e : Ev (x = y))
    (h : ‖y‖ ≲ a) : ‖x‖ ≲ a := by
  have g := e.mono fun k => congrArg norm k
  ugrow [h, g]

theorem Dstrain_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    (p : ℝ) {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    ‖D (strain m p ξ) x‖ ≲ size2 m ξ x := by
  apply pi_bound
  intro i
  have e := (h.and hx).mono fun k => congrFun ((stencil_strain .rfl p k.1).eval k.2) i
  beta_reduce at e
  apply via_norm e
  apply (tf_bound _).trans
  slab_bound [size_info ξ hx, h_info ξ hx, hx.mono ℓ_pos,
    lead_bound hm hx, Dlead_bound hm hx]

theorem elliptic_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    ‖elliptic m ξ x‖ ≲ size2 m ξ x := by
  unfold elliptic divW
  slab_bound [Dstrain_bound hm hx 1 h, strain_bound hm hx 1 ξ, size_info ξ hx, h_info ξ hx,
    lead_bound hm hx, local_bound hm hx]

theorem gauge_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    {u : Hy FieldPair} (h : Ev (Test (ball m) u)) :
    ‖gauge m u x‖ ≲ ‖yval m u x‖ := by
  have k : ‖gaugeArg u x‖ ≲ ℓ m x * ‖yval m u x‖ := by
    unfold gaugeArg
    vgrow [ψ_bound x, tf_bound (u x).1, y_info u hx]
  have d : ‖D (gaugeArg u) x‖ ≲ ‖yval m u x‖ := by
    apply pi_bound
    intro i
    have e := (h.and hx).mono fun r => congrFun ((stencil_gaugeArg r.1).eval r.2) i
    slab_bound [e, ψ_bound x, Dψ_bound x, y_info u hx, tf_bound (u x).1,
      tf_bound (D (fun y => (u y).1) x i), local_bound hm hx]
  simp only [gauge_eq]
  unfold divW
  slab_bound [d, k, lead_bound hm hx, ψ_bound x, trace_bound (u x).2, y_info u hx, hx.mono ℓ_pos]

theorem stencil_bfst {m : ℝ} {ξ : Smearing} (h : Test (ball m) ξ) :
    Stencil (ball m) (fun y => (bRaw m ξ y).1) true
      (fun y i => ((-(3 * ψ y ^ 2 * D ψ y i) * (ξ y).1 +
        -(ψ y)^3 * (D ξ y i).1) / 2) • (1 : M3)) := by
  simp only [bRaw]
  apply usingStencil (ball m) (fun y =>
    (-(ψ y)^3 * (ξ y).1 / 2) • (1 : M3))
  · stencil [h, stencil_ψ3 (ball m)]
  · simp only [smul_zero, add_zero]; exact id

theorem bRaw_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m))
    {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    ‖yval m (bRaw m ξ) x‖ ≲ ‖hval m ξ x‖ := by
  have e := (h.and hx).mono fun r => (stencil_bfst r.1).eval r.2
  unfold yval
  simp only [bRaw] at e ⊢
  slab_bound [e, ψ_bound x, Dψ_bound x, local_bound hm hx, h_info ξ hx,
    strain_bound hm hx 2 ξ]

theorem bRaw_size (hm : m ≲ 1) {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    ‖(yCore m).ι (bRaw m ξ)‖ ≲ ‖(hCore m).ι ξ‖ := by
  have k := h.mono (test_bRaw .rfl)
  apply (y_size k).1.trans
  apply Pool.ltwo
  pool_with [h_pool h]
  intro x t b
  rcases caseEv (x ∈ ball m) with hx|hx
  · exact (bRaw_bound hm hx h).trans b
  · have z := (k.and hx).mono fun r => (test_yval r.1.toTest).eq_zero r.2
    vgrow [z]

theorem lRaw_bound (hm : m ≲ 1) {φ ξ : Hy Smearing}
    (h : Ev (Test (ball m) φ)) (k : Ev (Test (ball m) ξ)) :
    lRaw m φ ξ ≲ ‖(hCore m).ι φ‖ * ‖(hCore m).ι ξ‖ := by
  apply Pool.integral
  pool_with [h_pool h, h_pool k]
  intro x t b c
  rcases caseEv (x ∈ ball m) with hx|hx
  · ugrow [lDensity_bound hm hx φ ξ, b, c]
  · have z := ((h.and k).and hx).mono fun r => (test_lDensity .rfl r.1.1 r.1.2).eq_zero r.2
    ugrow [z]

/-! ## Operators -/

private theorem B_ok (hm : m ≲ 1) :
    Ev ((hCore m).HasMap (fun φ => (yCore m).ι (bRaw m φ)) (B m)) ∧ (‖B m‖ ≲ 1) := by
  refine map_bound (.of_forall (hValid m)) (.of_forall ?_) (fun ξ h => (bRaw_size hm h).trans)
  intro i c φ ξ h k
  beta_reduce
  rw [line_bRaw (ball m) m c h k]
  exact (yValid m).lin c (test_bRaw .rfl h) (test_bRaw .rfl k)

private theorem L_ok (hm : m ≲ 1) :
    Ev ((hCore m).HasForm (hCore m) (lRaw m) (L m)) ∧ (‖L m‖ ≲ 1) := by
  refine form_bound (.of_forall (hValid m)) (.of_forall (hValid m))
    (.of_forall (lRaw_bilin m)) ?_
  intro φ ξ h k b c
  ugrow [lRaw_bound hm h k, b, c]

theorem B_bound (hm : m ≲ 1) : ‖B m‖ ≲ 1 := (B_ok hm).2

theorem L_bound (hm : m ≲ 1) : ‖L m‖ ≲ 1 := (L_ok hm).2

end

section

variable {m : ℝ} {φ ξ : Smearing}

theorem B_rule (h : Test (ball m) φ) : B m ((hCore m).ι φ) = (yCore m).ι (bRaw m φ) :=
  (ev_const.mp (B_ok (m := m) (by ugrow [])).1) h

theorem L_rule (h : Test (ball m) φ) (k : Test (ball m) ξ) :
    ⟪L m ((hCore m).ι φ), (hCore m).ι ξ⟫_ℝ = lRaw m φ ξ :=
  (ev_const.mp (L_ok (m := m) (by ugrow [])).1) h k

theorem B_iso (hp : 0 < m) (x y : H m) :
    ⟪symp m (B m x), B m y⟫_ℝ = 0 := by
  induction x using (hValid m).induct with
  | hc =>
    exact isClosed_eq (((symp m).continuous.comp (B m).continuous).inner continuous_const)
      continuous_const
  | hp hu =>
    induction y using (hValid m).induct with
    | hc => exact isClosed_eq (continuous_const.inner (B m).continuous) continuous_const
    | hp hv =>
      rw [B_rule hu, B_rule hv,
        symp_rule hp (test_bRaw .rfl hu) (test_bRaw .rfl hv)]
      exact bRaw_iso hu hv

end

/-! ## Measuring affine modes -/

def whirl (d : I3 → Smear) : X3 :=
  (2:ℝ)⁻¹ • ![(d 1).2 2 - (d 2).2 1, (d 2).2 0 - (d 0).2 2, (d 0).2 1 - (d 1).2 0]

def whirlL : (I3 → Smear) →L[ℝ] X3 := LinearMap.toContinuousLinearMap
  { toFun := whirl
    map_add' := by
      intro d e
      ext i
      fin_cases i <;> simp [whirl] <;> ring
    map_smul' := by
      intro c d
      ext i
      fin_cases i <;> simp [whirl] <;> ring }

def spinL : X3 →L[ℝ] M3 := LinearMap.toContinuousLinearMap
  { toFun := spin
    map_add' := by
      intro d e
      ext i j
      fin_cases i <;> fin_cases j <;> simp [spin, add_comm]
    map_smul' := by
      intro c d
      ext i j
      fin_cases i <;> fin_cases j <;> simp [spin] }

theorem spin_bound (a : Hy X3) : ‖spin a‖ ≲ ‖a‖ := by
  change ‖spinL a‖ ≲ _
  vgrow []

def modeDensity (ξ : Smearing) (x : X3) : Modes :=
  (((ξ x).1, (ξ x).2 - (spinL (whirlL (D ξ x))).mulVec x), whirlL (D ξ x))

theorem moments_eq (ξ : Smearing) :
    moments ξ = (volume.real probeBall)⁻¹ • ∫ x in probeBall, modeDensity ξ x := rfl

section

variable {U : Set X3} {ξ : Smearing}

theorem test_modeDensity (h : Test U ξ) : Test U (modeDensity ξ) := by
  have k := (Stencil.of_test h.der).clm whirlL
  unfold modeDensity Matrix.mulVec dotProduct
  stencil [h, k.test, (k.clm spinL).test]

theorem line_modeDensity (U : Set X3) : Line (Test U) modeDensity := by
  intro c ξ η h k
  funext x
  simp only [modeDensity, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, line_D U c h k, map_add, map_smul, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_sub, add_sub_add_comm]

theorem line_moments (U : Set X3) : Line (Test U) moments := by
  intro c ξ η h k
  simp only [moments_eq, line_modeDensity U c h k, Pi.add_apply, Pi.smul_apply]
  have j : Integrable (fun x => c • modeDensity ξ x) := (test_modeDensity h).integrable.smul c
  rw [integral_add j.integrableOn
    (test_modeDensity k).integrable.integrableOn, integral_smul, smul_add, smul_comm _ c]

end

theorem probe_volume_pos : 0 < volume.real probeBall := by
  apply ENNReal.toReal_pos _ probeBall_compact.measure_lt_top.ne
  have e : IsOpen {x | rad x < 1.7} := isOpen_lt rad_cont continuous_const
  have z : rad 0 < 1.7 := by rw [rad_zero]; norm_num
  have k : {x | rad x < 1.7} ⊆ probeBall := fun x h => (show rad x < 1.7 from h).le
  exact ((e.measure_pos volume ⟨0, z⟩).trans_le (measure_mono k)).ne'

theorem stencil_generator (U : Set X3) (a : Modes) :
    Stencil U (generator a) false (fun _ i => (0, fun j => spin a.2 j i)) := by
  apply usingStencil U (generator a)
  · unfold generator Matrix.mulVec dotProduct
    stencil []
  · simp only [zero_mul, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact id

theorem density_generator (a : Modes) (x : X3) : modeDensity (generator a) x = a := by
  rw [modeDensity, (stencil_generator Set.univ a).eval (Set.mem_univ x)]
  have e : whirlL (fun i => (0, fun j => spin a.2 j i)) = a.2 := by
    change whirl (fun i => (0, fun j => spin a.2 j i)) = a.2
    ext i
    fin_cases i <;> simp [whirl, spin] <;> ring
  rw [e]
  change ((a.1.1, (a.1.2 + (spin a.2).mulVec x) - (spin a.2).mulVec x), a.2) = a
  rw [add_sub_cancel_right]

theorem moments_of_generator {a : Modes} {ξ : Smearing}
    (h : ∀ x ∈ probeBall, ξ =ᶠ[𝓝 x] generator a) : moments ξ = a := by
  rw [moments_eq, setIntegral_congr_fun probeBall_compact.measurableSet (g := fun _ => a),
    setIntegral_const, inv_smul_smul₀ probe_volume_pos.ne']
  intro x hx
  change modeDensity _ _ = a
  rw [modeDensity, (h x hx).self_of_nhds, D_congr (h x hx)]
  exact density_generator ..

theorem edge_window : 1.85 < edge ∧ edge < 1.9 := by
  unfold edge
  constructor
  · have h : 1.7 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have h : Real.sqrt 3 < 1.8 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith

theorem probe_sub_fill : probeBall ⊆ fill := by
  intro x hx
  exact (show rad x ≤ 1.7 from hx).trans ((by norm_num : (1.7:ℝ) ≤ 1.85).trans edge_window.1.le)

theorem moments_zero {m : ℝ} {ξ : Smearing} (h : Test (exterior m) ξ) : moments ξ = 0 := by
  rw [moments_eq, setIntegral_congr_fun probeBall_compact.measurableSet (g := fun _ => 0),
    integral_zero, smul_zero]
  intro x hx
  exact (test_modeDensity h).eq_zero (fun k => k.2 (probe_sub_fill hx))

theorem Pool.compact {K : Set X3} (hk : IsCompact K) :
    Pool fun x t => Ev (x ∈ K) → (1 ≲ t) := by
  classical
  let w := K.indicator (fun _ => (1:ℝ))
  have hw : Integrable (fun x => ‖w x‖ ^ 2) := by
    have e : (fun x => ‖w x‖^2) = w := by
      ext x
      by_cases hx : x ∈ K <;> simp [w, hx]
    rw [e]
    exact (integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hk.measure_lt_top.ne)
  pool_with [Pool.ltwo_bound (.of_forall hw)]
  intro x t h hx
  have e : Ev (w x = 1) := hx.mono fun k => Set.indicator_of_mem k _
  ugrow [h, e]

theorem mulVec_bound (a : Hy M3) (x : Hy X3) : ‖a.mulVec x‖ ≲ ‖a‖ * ‖x‖ := by
  change ‖fun i => ∑ j, a i j * x j‖ ≲ _
  slab_bound []

theorem density_bound (ξ : Hy Smearing) {x : Hy X3} (hx : ‖x‖ ≲ 1) :
    ‖modeDensity ξ x‖ ≲ ‖ξ x‖ + ‖D ξ x‖ := by
  unfold modeDensity
  vgrow [hx, mulVec_bound (spinL (whirlL (D ξ x))) x]

theorem moments_bound {m : Hy ℝ} {ξ : Hy Smearing} (h : Ev (Test (ball m) ξ)) :
    ‖moments ξ‖ ≲ ‖(hCore m).ι ξ‖ := by
  classical
  simp only [moments_eq, ← integral_indicator probeBall_compact.measurableSet]
  suffices ‖∫ x, probeBall.indicator (modeDensity ξ) x‖ ≲ ‖(hCore m).ι ξ‖ by vgrow [this]
  apply Pool.norm_integral
  pool_with [h_pool h, Pool.compact probeBall_compact]
  intro x t b c
  rcases caseEv (x ∈ probeBall) with k|k
  · apply via_norm (k.mono fun j => Set.indicator_of_mem j _)
    rcases caseEv (x ∈ ball m) with hx|hx
    · have e := c k
      change Ev (rad x ≤ 1.7) at k
      have j : Ev (ℓ m x ≤ R x) := .of_forall (ℓ_le ..)
      have n : ‖x‖ ≲ 1 := by ugrow [rad_bound x, k]
      ugrow [b, e, rad_bound x, n, density_bound ξ n, h_info ξ hx, j, hx.mono ℓ_pos]
    · apply via_norm ((h.and hx).mono fun j => (test_modeDensity j.1).eq_zero j.2)
      vgrow []
  · apply via_norm (k.mono fun j => Set.indicator_of_notMem j _)
    vgrow []

private theorem readout_ok (m : Hy ℝ) :
    Ev ((hCore m).HasMap moments (readout m)) ∧ (‖readout m‖ ≲ 1) :=
  map_bound (.of_forall (hValid m)) (.of_forall (line_moments _))
    fun _ h => (moments_bound h).trans

theorem readout_bound (m : Hy ℝ) : ‖readout m‖ ≲ 1 := (readout_ok m).2

theorem readout_rule {m : ℝ} {ξ : Smearing} (h : Test (ball m) ξ) :
    readout m ((hCore m).ι ξ) = moments ξ := (ev_const.mp (readout_ok m).1) h

theorem readout_incl {m : ℝ} (v : He m) : readout m (incl m v) = 0 := by
  induction v using (eValid m).induct with
  | hc => exact isClosed_eq ((readout m).continuous.comp (incl m).continuous) continuous_const
  | hp h => rw [incl_rule h, readout_rule (Test.full h), moments_zero h]

section

variable {A C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] {f : A → X3 → C} {U : Set X3}

theorem Line.der (h : Line (fun _ => True) f) (t : ∀ a, Test U (f a)) :
    Line (fun _ => True) (fun a => D (f a)) := by
  intro c a b _ _
  beta_reduce
  rw [h c trivial trivial, line_D U c (t a) (t b)]

theorem Line.bound_test [FiniteDimensional ℝ A] (h : Line (fun _ => True) f)
    (t : ∀ a, Test U (f a)) (a : Hy A) (x : Hy X3) : ‖f a x‖ ≲ ‖a‖ := by
  choose k hk using (fun b => (t b).cpt.exists_bound_of_continuous (t b).smooth.continuous)
  let T : A →L[ℝ] BoundedContinuousFunction X3 C :=
    LinearMap.toContinuousLinearMap
      { toFun := fun b => .ofNormedAddCommGroup (f b) (t b).smooth.continuous (k b) (hk b)
        map_add' := fun _ _ => DFunLike.ext _ _ fun y => congrFun (h.add trivial trivial) y
        map_smul' := fun c _ => DFunLike.ext _ _ fun y => congrFun (h.smul trivial c trivial) y }
  have e : Ev (‖f a x‖ ≤ ‖T a‖) := .of_forall ((T a).norm_coe_le_norm x)
  vgrow [e]

end

theorem target_eq (a : Modes) {x : X3} (hx : rad x ≤ 2) :
    target a x = generator a x := by
  rw [target, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem target_eq_near (a : Modes) {x : X3} (hx : rad x < 2) :
    target a =ᶠ[𝓝 x] generator a :=
  (rad_cont.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h => target_eq a (le_of_lt h)

theorem test_target (a : Modes) : Test {x | rad x ≤ 2.5} (target a) := by
  apply Test.of_support _ (compact_rad_le 2.5) .rfl
  · intro x hx
    have l : 2.5 < rad x := lt_of_not_ge hx
    rw [target, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · intro x hx
    have k := (stencil_generator Set.univ a).fine x (Set.mem_univ x)
    by_cases h : rad x < 2
    · exact k.congr_of_eventuallyEq (target_eq_near a h)
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp _
        (contDiffAt_const.sub (contDiffAt_const.mul (smooth_rad (by linarith))))).smul k

theorem moments_target (a : Modes) : moments (target a) = a :=
  moments_of_generator fun x hx => target_eq_near a
    ((show rad x ≤ 1.7 from hx).trans_lt (by norm_num))

theorem line_generator : Line (fun _ => True) generator := by
  intro c a b _ _
  funext x
  have e : spin (c • a.2 + b.2) = c • spin a.2 + spin b.2 := by
    change spinL _ = _
    rw [map_add, map_smul]; rfl
  simp only [Pi.add_apply, Pi.smul_apply, generator]
  refine Prod.ext rfl ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, e, Matrix.add_mulVec,
    Matrix.smul_mulVec, smul_add]
  exact add_add_add_comm _ _ _ _

theorem line_target : Line (fun _ => True) target := by
  intro c a b _ _
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, target, line_generator c trivial trivial, smul_add]
  rw [smul_comm _ c]

theorem target_bound (a : Hy Modes) (x : Hy X3) :
    (‖target a x‖ ≲ ‖a‖) ∧ (‖D (target a) x‖ ≲ ‖a‖) ∧ (‖D (D (target a)) x‖ ≲ ‖a‖) :=
  ⟨line_target.bound_test test_target a x,
    (line_target.der test_target).bound_test (fun b => (test_target b).der) a x,
    ((line_target.der test_target).der (fun b => (test_target b).der)).bound_test
      (fun b => (test_target b).der.der) a x⟩

theorem fitting {m : Hy ℝ} (h : m ≺ 1) (r : ℝ) : Ev ({x | rad x ≤ r} ⊆ ball m) := by
  change Ev (∀ ⦃x⦄, rad x ≤ r → x ∈ ball m)
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  exact (in_ball (by ugrow [rad_bound x, h, hx])).1

theorem central_bound {m : Hy ℝ} {x : Hy X3} (h : m ≺ 1) (hx : rad x ≲ 1) :
    Ev (x ∈ ball m) ∧ (R x ≐ 1) ∧ (z m x ≐ 1) ∧ (ℓ m x ≐ 1) := by
  obtain ⟨k, j⟩ := in_ball (m := m) (x := x) (by ugrow [h, hx])
  refine ⟨k, ?_⟩
  unfold ℓ
  ugrow [rad_bound x, hx, j]

theorem target_cost {m : Hy ℝ} (h : m ≺ 1) (a : Hy Modes) :
    cost m (target a) ≲ ‖a‖ := by
  apply Pool.ltwo
  pool_with [Pool.compact (compact_rad_le 2.5)]
  intro x t b
  rcases caseEv (x ∈ {x | rad x ≤ 2.5}) with hx|hx
  · have bt := b hx
    change Ev (rad x ≤ 2.5) at hx
    have k := central_bound h (x := x) (by ugrow [hx, rad_bound x])
    unfold size2 hval
    vgrow [bt, k.2, target_bound a x]
  · have z : Ev (size2 m (target a) x = 0) := hx.mono fun l => by
      simp [size2, hval, (test_target a).eq_zero l, (test_target a).der.eq_zero l,
        (test_target a).der.der.eq_zero l]
    ugrow [z]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
