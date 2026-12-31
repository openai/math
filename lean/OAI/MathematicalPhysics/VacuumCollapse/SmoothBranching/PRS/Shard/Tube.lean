module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Adj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSignalFanTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary

/-!
# Optical tests: identities and through-tube estimates

For the local analysis of PRS III.D; see `Caps` for the overall proof map.

1. Test-functional calculus (`Scene.Estimate.crude`, etc.), wave conjugation
   (`act_twist`).
2. Limited optical costs. `Fee`: smoothness with limited jets to a specified
   finite order, at a point. A specialization/combination of `JetAt` and
   the idea of `SmoothJetAt`. Application to the tester operators (also with
   parameters); non-stationary estimates for the two kinds of sources.
3. Optical propagation result (`Tube.rapid`), improving on the crude
   distributional bound by using the equation and terminal condition:
   - differentiating tests;
   - the flux identity and transported profiles;
   - a bootstrap proof of rapid decay (see that section).

The analysis of frequencies away from characteristics is in `Decay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open _root_.Set _root_.Filter WJ Ultra Metric MeasureTheory
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastComplex

sb_fix_matrix

@[expose] public section

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma cd_section {f : E × F → G} {x y} {k : ℕ∞ω} (h : ContDiffAt ℝ k f (x, y)) :
    ContDiffAt ℝ k (sectionAt x f) y :=
  h.comp y (f := fun y => (x, y)) (contDiffAt_const.prodMk contDiffAt_id)

end

variable {I : Type} [Fintype I] {K : Set (V 4)}

/-! ## Test calculus -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem test_of_compact {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hs : Function.support f ⊆ K) :
    Test K f := by
  have h := closure_minimal hs hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport _) h,
    h⟩
  by_cases hx : x ∈ K
  · exact hf _ hx
  · have e : x ∉ tsupport f := mt (@h x) hx
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp e)

namespace Test

variable {K : Set E} {f : E → F}

theorem vanishes (hf : Test K f) {x} (hx : x ∉ K) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.supp x) hx)

theorem off (hf : Test K f) {x} (hx : x ∉ K) : f x = 0 :=
  (hf.vanishes hx).eq_of_nhds

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [Module R F]
  [IsBoundedSMul R F] [IsScalarTower ℝ R F]

theorem smul_func (hf : Test K f) {a : E → R} (ha : ∀ x ∈ K, ContDiffAt ℝ ∞ a x) :
    Test K (fun x => a x • f x) :=
  (test_of_compact hf.compact
    (fun x hx => (ha x (hf.supp hx)).smul hf.cd.contDiffAt)
    ((subset_tsupport _).trans (tsupport_smul_subset_right a f))).mono hf.supp

protected theorem smul (hf : Test K f) (c : R) : Test K (c • f) :=
  hf.smul_func (fun _ _ => contDiffAt_const)
end

end Test

end

namespace LinearOn

variable {f g : Field I} {w : Functional I}

theorem zero (h : LinearOn K w) : w 0 = 0 := by
  simpa using h 0 0 .zero .zero 0 0

protected theorem add (h : LinearOn K w) (hf : Test K f) (hg : Test K g) :
    w (f+g) = w f + w g := by simpa using h f g hf hg 1 1

protected theorem sub (h : LinearOn K w) (hf : Test K f) (hg : Test K g) :
    w (f-g) = w f - w g := by simpa [sub_eq_add_neg] using h f g hf hg 1 (-1)

protected theorem smul (h : LinearOn K w) (hf : Test K f) (c : ℂ) :
    w (c • f) = c • w f := by simpa using h _ _ hf hf c 0

theorem real_smul (h : LinearOn K w) (hf : Test K f) (c : ℝ) :
    w (c • f) = c • w f := by
  simpa only [Complex.coe_smul] using h.smul hf (c : ℂ)

theorem sum {α : Type} {f : α → Field I} (h : LinearOn K w) (hf : ∀ i, Test K (f i))
    (s : Finset α) :
    Test K (∑ i ∈ s, f i) ∧ w (∑ i ∈ s, f i) = ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨.zero, h.zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add (hf i) ih.1, ih.2]
    exact ⟨(hf i).add ih.1, rfl⟩

end LinearOn

/-! ## Rescaling the crude norm bound -/

variable {d : ℕ} {C : ℝ}

theorem finite_le (d : ℕ) : (d : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

/-- Unparametrized crude norm bound on a compact set. -/
structure Crude (d : ℕ) (C : ℝ) (K : Set (V 4)) (w : Functional I) : Prop where
  compact : IsCompact K
  linear : LinearOn K w
  bound : ∀ {f}, Test K f → (∀ x, jnorm d f x ≤ 1) → ‖w f‖ ≤ C

namespace Crude

variable {w : Functional I}

theorem scale (h : Crude d C K w) {f : Field I} (hf : Test K f)
    {R : ℝ} (hs : ∀ x, jnorm d f x ≤ R) : ‖w f‖ ≤ R*C := by
  rcases ((jnorm_nonneg ..).trans (hs 0)).eq_or_lt with rfl | hR
  · have e : f = 0 := funext fun x => norm_le_zero_iff.mp
      ((norm_le_jnorm ..).trans (hs x))
    rw [e, h.linear.zero, norm_zero, zero_mul]
  rw [← inv_mul_le_iff₀ hR, ← Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    ← norm_smul, ← h.linear.real_smul hf]
  refine h.bound (hf.smul _) ?_
  intro x
  rw [jnorm_const_smul _ ((hf.cd.of_le (finite_le d)).contDiffAt),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR, mul_one]
  exact hs x

end Crude

theorem jnorm_sectionAt {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {x : E} {y : F} (hf : ContDiffAt ℝ d f (x, y)) :
    jnorm d (sectionAt x f) y ≤ jnorm d f (x, y) := by
  let L := ContinuousLinearMap.inr ℝ E F
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    change ‖((0 : E), z)‖ ≤ _
    simp [Prod.norm_def]
  have e (z) : (x, 0) + L z = (x, z) := Prod.ext (add_zero x) (zero_add z)
  rw [← e y] at hf
  have g : ContDiffAt ℝ d (fun z => f ((x, 0) + z)) (L y) :=
    hf.comp _ (contDiffAt_const.add contDiffAt_id)
  simpa only [max_eq_left hL, one_pow, one_mul, e, jnorm_comp_add_left] using jnorm_comp_clm L g

namespace Scene.Estimate

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {A : Set Θ}
    {w : Θ → Functional I} {k : ℕ}

theorem crude (h : Scene.Estimate A K w k d C)
    (hK : IsCompact K) {θ} (hθ : θ ∈ A) (hw : LinearOn K (w θ)) :
    Crude d C K (w θ) where
  compact := hK
  linear := hw
  bound := by
    intro f hf hb
    let L := ContinuousLinearMap.snd ℝ Θ (V 4)
    have hL : ‖L‖ ≤ 1 :=
      L.opNorm_le_bound zero_le_one fun z => (norm_snd_le z).trans (one_mul _).symm.le
    have b (z) : jnorm d (fun y => f (L y)) z ≤ 1 :=
      (jnorm_comp_clm L (hf.cd.contDiffAt.of_le (finite_le d))).trans (by
        rw [max_eq_left hL, one_pow, one_mul]
        exact hb _)
    have e := (h _ (hf.cd.comp L.contDiff).contDiffOn
      (fun _ _ => hf.supp) (fun _ _ _ => b _)).2 _ hθ
    exact (norm_le_jnorm k _ θ).trans e

theorem scale (h : Scene.Estimate A K w k d C) (hA : IsOpen A) (hK : IsCompact K)
    (hw : ∀ θ ∈ A, LinearOn K (w θ)) {f : Θ × V 4 → I → ℂ}
    (hf : ∀ z ∈ A ×ˢ univ, ContDiffAt ℝ ∞ f z)
    (hs : ∀ θ ∈ A, tsupport (sectionAt θ f) ⊆ K)
    {R : ℝ} (hR : 0 < R) (hb : ∀ z ∈ A ×ˢ univ, jnorm d f z ≤ R) :
    ∀ θ ∈ A, ContDiffAt ℝ k (fun z => w z (sectionAt z f)) θ ∧
      jnorm k (fun z => w z (sectionAt z f)) θ ≤ R*C := by
  let g := R⁻¹ • f
  have cg (z) (hz : z ∈ A ×ˢ univ) : ContDiffAt ℝ ∞ g z :=
    (contDiffAt_const (c := R⁻¹)).smul (hf z hz)
  have sg (z) (hz : z ∈ A) : tsupport (sectionAt z g) ⊆ K :=
    (tsupport_smul_subset_right (fun _ => R⁻¹) (sectionAt z f)).trans (hs z hz)
  have bg (z) (hz : z ∈ A ×ˢ univ) : jnorm d g z ≤ 1 := by
    unfold g
    rw [jnorm_const_smul _ ((hf z hz).of_le (finite_le d)),
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR, mul_one]
    exact hb z hz
  obtain ⟨hc, he⟩ := h g (fun z hz => (cg z hz).contDiffWithinAt) sg
    (fun _ hz _ => bg _ ⟨hz, trivial⟩)
  intro θ hθ
  have m := hA.mem_nhds hθ
  have e : (fun z => w z (sectionAt z f)) =ᶠ[𝓝 θ] R • (fun z => w z (sectionAt z g)) := by
    filter_upwards [m] with z hz
    have t : Test K (sectionAt z f) :=
      test_of_compact hK
        (fun x _ => cd_section (hf (z, x) ⟨hz, trivial⟩))
        ((subset_tsupport _).trans (hs z hz))
    change _ = R • w z (R⁻¹ • sectionAt z f)
    rw [(hw _ hz).real_smul t, smul_inv_smul₀ hR.ne']
  have c := hc.contDiffAt m
  refine ⟨((contDiffAt_const (c := R)).smul c).congr_of_eventuallyEq e, ?_⟩
  rw [jnorm_congr e, jnorm_const_smul _ c, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (he _ hθ) hR.le

end Scene.Estimate

/-! ## Conjugating the operator -/

def osc (N : ℝ) : ℂ := Complex.I * N

def cis (N r : ℝ) : ℂ := Complex.exp (osc N * r)

def twist {E F : Type} [SMul ℂ F] (N : ℝ) (φ : E → ℝ) (a : E → F) (x : E) : F :=
  cis N (φ x) • a x

theorem osc_twice (N : ℝ) : osc N * osc N = -((N^2 : ℝ) : ℂ) := by
  rw [osc, mul_mul_mul_comm, Complex.I_mul_I]
  simp [sq]

theorem cis_cd (N : ℝ) : ContDiff ℝ ∞ (cis N) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {φ : E → ℝ} {a : E → F} {x : E}

theorem twist_cd (N : ℝ) (hp : ContDiffAt ℝ ∞ φ x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (twist N φ a) x :=
  ((cis_cd N).contDiffAt.fun_comp x hp).smul ha

theorem fderiv_twist (N : ℝ) (hp : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x)
    (v : E) :
    fderiv ℝ (twist N φ a) x v =
      cis N (φ x) • (fderiv ℝ a x v + osc N • fderiv ℝ φ x v • a x) := by
  have d := (((Complex.ofRealCLM.hasFDerivAt.comp x hp.hasFDerivAt).const_mul
    (osc N)).cexp).smul ha.hasFDerivAt
  rw [show fderiv ℝ (twist N φ a) x = _ from d.fderiv]
  change cis N (φ x) • fderiv ℝ a x v + ((cis N (φ x)) * (osc N * (fderiv ℝ φ x v : ℂ))) • a x = _
  rw [mul_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ (fderiv ℝ φ x v) (a x), smul_add]
  rfl

end

/-- Zeroth order term in WKB transport (for the phase jet `j`). -/
def potential (p : LC I ℂ) (j : Jet2 ℝ) (v : I → ℂ) : I → ℂ :=
  -((∑ i, ∑ k, p.a i k • j.2 i k • v) +
    ∑ i, p.b i *ᵥ (j.1.2 i • v))

def transport (p : Coeff I) (φ : V 4 → ℝ) (u : Field I) (x : V 4) : I → ℂ :=
  potential (p x) (j2 φ x) (u x) + fderiv ℝ u x (transVec (p x) (grad φ x))

section

variable (N : ℝ) (p : Coeff I) {φ : V 4 → ℝ} {u : Field I} {x : V 4}

private theorem pd_twist (hp : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (i : Fin 4) :
    pd i (twist N φ u) x = cis N (φ x) • (pd i u x + osc N • pd i φ x • u x) :=
  fderiv_twist N hp hu _

private theorem hess_twist (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x)
    (i j : Fin 4) :
    pd i (pd j (twist N φ u)) x =
      cis N (φ x) • (pd i (pd j u) x +
        osc N • (pd i (pd j φ) x • u x + pd j φ x • pd i u x + pd i φ x • pd j u x) -
        (N^2) • pd i φ x • pd j φ x • u x) := by
  let g := osc N • (fun y => pd j φ y • u y)
  have e : pd j (twist N φ u) =ᶠ[𝓝 x] twist N φ (pd j u + g) := by
    filter_upwards [hp.eventually (by decide), hu.eventually (by decide)] with y h1 h2
    exact pd_twist N (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide)) j
  have dp := hp.differentiableAt (by decide)
  have du := hu.differentiableAt (by decide)
  have dp' := (hp.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have du' := (hu.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ g x := (dp'.smul du).const_smul _
  have cg : pd i g x = osc N • pd i (fun y => pd j φ y • u y) x := by
    rw [pd, fderiv_const_smul_field]
    rfl
  rw [e.pd_eq, pd_twist N dp (du'.add dg), pd_add du' dg, cg,
    pd_fun_smul dp' du, Pi.add_apply]
  dsimp only [g, Pi.smul_apply]
  rw [smul_add (pd i φ x), smul_add (osc N) (_ • pd j u x),
    smul_comm (pd i φ x) (osc N), ← mul_smul (osc N) (osc N), osc_twice,
    neg_smul, Complex.coe_smul]
  simp only [smul_add (osc N), add_assoc, sub_eq_add_neg]

private theorem transVec_apply (u : Field I) (x : V 4) (a : LC I ℂ) (k : V 4) :
    fderiv ℝ u x (transVec a k) =
      -((∑ i, ∑ j, a.a i j • k j • pd i u x) + ∑ i, ∑ j, a.a i j • k i • pd j u x) := by
  rw [transVec, Matrix.add_mulVec, map_neg, map_add,
    fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm (f := fun i j => a.a j i • k j • pd i u x)]

private theorem symbol_apply (a : LC I ℂ) (k : V 4) (v : I → ℂ) :
    symbol a k • v = ∑ i, ∑ j, a.a i j • k i • k j • v := by
  simp only [symbol, bil, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

private theorem hess_mul (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x)
    (i j : Fin 4) (r : ℝ) :
    r • pd i (pd j (twist N φ u)) x =
      cis N (φ x) • (r • pd i (pd j u) x +
        osc N • (r • pd i (pd j φ) x • u x +
          r • pd j φ x • pd i u x + r • pd i φ x • pd j u x) -
        (N^2) • r • pd i φ x • pd j φ x • u x) := by
  rw [hess_twist N hp hu, smul_comm r (cis N _),
    smul_sub r, smul_add r, smul_comm r (osc N), smul_add r, smul_add r, smul_comm r (N^2)]

/-- The exact expansion also used away from characteristics, iterating
simple division by the principal symbol. -/
theorem act_twist (hp : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) :
    act p (twist N φ u) x =
      cis N (φ x) • (act p u x + osc N • transport p φ u x +
        (N^2) • symbol (p x) (grad φ x) • u x) := by
  rw [transport, transVec_apply, symbol_apply]
  have b (A : Matrix I I ℂ) (i : Fin 4) :
      A *ᵥ pd i (twist N φ u) x =
        cis N (φ x) • (A *ᵥ pd i u x + osc N • A *ᵥ (pd i φ x • u x)) := by
    rw [pd_twist N (hp.differentiableAt (by decide)) (hu.differentiableAt (by decide)),
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have c (A : Matrix I I ℂ) :
      A *ᵥ twist N φ u x = cis N (φ x) • A *ᵥ u x :=
    Matrix.mulVec_smul ..
  simp only [act, LC.resid, LC.lower, j2, j1, hess, grad, boxJet, potential,
    hess_mul N hp hu, b, c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  exact alg _ _ _ _ _ _ _ _ _ _
where
  alg (r s : ℂ) (a b c d z e f g : I → ℂ) :
      -(r • (a + s • (b+c+d) - z) + (r • (e + s • f) + r • g)) =
        r • (-(a+(e+g)) + s • (-(b+f) + -(c+d)) + z) := by
    rw [← smul_add, ← smul_add, ← smul_neg]
    congr 1
    simp only [smul_add, smul_neg]
    abel

end

/-! ## Locality -/

theorem act_off (p : Coeff I) {u : Field I} {x} (hu : u =ᶠ[𝓝 x] 0) :
    act p u x = 0 := by rw [act_congr rfl hu, act_zero]; rfl

theorem potential_zero (p : LC I ℂ) (j : Jet2 ℝ) :
    potential p j 0 = 0 := by simp [potential]

theorem transport_off (p : Coeff I) (φ : V 4 → ℝ) {u : Field I} {x}
    (hu : u =ᶠ[𝓝 x] 0) :
    transport p φ u x = 0 := by
  rw [transport, hu.eq_of_nhds, Pi.zero_apply, potential_zero, hu.fderiv_eq]
  simp

protected theorem Test.twist {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {D : Set E} {a : E → F} (ha : Test D a) (N : ℝ)
    {φ : E → ℝ} (hp : ∀ x ∈ D, ContDiffAt ℝ ∞ φ x) :
    Test D (twist N φ a) :=
  ha.smul_func fun x hx => (cis_cd N).contDiffAt.fun_comp x (hp x hx)

protected theorem Test.act {f : Field I} (hf : Test K f)
    {p : Coeff I} (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ p x) :
    Test K (act p f) :=
  (test_of_compact hf.compact
    (fun _ h => act_cd (hp _ (hf.supp h)) hf.cd.contDiffAt (by decide))
    ((subset_tsupport _).trans (tsupport_act p f))).mono hf.supp

end

@[expose] public section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ}

/-! ## Limited optical costs -/

/-- Smooth, with limited jets at the specified order. -/
structure Fee (m : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  bound : jnorm m f x ≲ 1

namespace Fee

variable {f g : Hy (E → F)} {x : Hy E}

theorem jet (h : Fee m f x) : JetAt .base m 1 f x :=
  ⟨h.cd.mono fun h => h.of_le (finite_le m), Budget.bound_base.mpr h.bound⟩

theorem of_jet (h : JetAt .base m 1 f x) (hc : Ev (ContDiffAt ℝ ∞ f x)) : Fee m f x :=
  ⟨hc, Budget.bound_base.mp h.bound⟩

theorem val (h : Fee m f x) : ‖f x‖ ≲ 1 := Budget.bound_base.mp h.jet.val

theorem mono {n} (h : Fee m f x) (hn : n ≤ m) : Fee n f x :=
  of_jet (h.jet.of_le (.of_forall hn)) h.cd

theorem congr (h : Fee m f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Fee m g x :=
  of_jet (h.jet.congr he) ((h.cd.and he).mono fun ⟨h, e⟩ => h.congr_of_eventuallyEq e)

theorem congr_point {y : Hy E} (h : Fee m f x) (he : Ev (x = y)) : Fee m f y :=
  of_jet (h.jet.congr_point he) ((h.cd.and he).mono fun ⟨h, e⟩ => e ▸ h)

theorem const {c : Hy F} (h : ‖c‖ ≲ 1) : Fee m (fun _ => c) x :=
  of_jet (.const (Budget.bound_base.mpr h)) (.of_forall contDiffAt_const)

theorem std (c : F) : Fee m (fun _ => c) x := const (.const _)

theorem of_zero (h : Ev (f =ᶠ[𝓝 x] 0)) : Fee m f x :=
  (std 0).congr h

protected theorem id (h : ‖x‖ ≲ 1) : Fee m (fun y => y) x :=
  of_jet (.id (Budget.bound_base.mpr h)) (.of_forall contDiffAt_id)

theorem add (hf : Fee m f x) (hg : Fee m g x) : Fee m (fun y => f y + g y) x :=
  of_jet (hf.jet.add hg.jet) ((hf.cd.and hg.cd).mono fun ⟨h, g⟩ => h.add g)

theorem sub (hf : Fee m f x) (hg : Fee m g x) : Fee m (fun y => f y - g y) x :=
  of_jet (hf.jet.sub hg.jet) ((hf.cd.and hg.cd).mono fun ⟨h, g⟩ => h.sub g)

theorem neg (hf : Fee m f x) : Fee m (fun y => -f y) x :=
  of_jet hf.jet.neg (hf.cd.mono fun h => h.neg)

theorem prod {g : Hy (E → G)} (hf : Fee m f x) (hg : Fee m g x) :
    Fee m (fun y => (f y, g y)) x :=
  of_jet (hf.jet.prodMk hg.jet) ((hf.cd.and hg.cd).mono fun ⟨h, g⟩ => h.prodMk g)

theorem map (L : F →L[ℝ] G) (hf : Fee m f x) : Fee m (fun y => L (f y)) x :=
  of_jet (hf.jet.map L) (hf.cd.mono fun h => L.contDiff.comp_contDiffAt _ h)

theorem fst {f : Hy (E → F × G)} (hf : Fee m f x) : Fee m (fun y => (f y).1) x :=
  hf.map (.fst ..)

theorem snd {f : Hy (E → F × G)} (hf : Fee m f x) : Fee m (fun y => (f y).2) x :=
  hf.map (.snd ..)

theorem comp {g : Hy (F → G)} (hg : Fee m g (f x)) (hf : Fee m f x) :
    Fee m (fun y => g (f y)) x :=
  of_jet (hf.jet.comp_left hg.jet (.const m))
    ((hg.cd.and hf.cd).mono fun ⟨h, g⟩ => h.comp x g)

protected theorem fderiv (hf : Fee (m+1) f x) : Fee m (fderiv ℝ f) x :=
  of_jet hf.jet.fderiv (hf.cd.mono fun h => h.fderiv_right (by simp))

theorem clm {g : Hy (E → F →L[ℝ] G)} (hg : Fee m g x) (hf : Fee m f x) :
    Fee m (fun y => g y (f y)) x := by
  refine of_jet ?_ ((hg.cd.and hf.cd).mono fun ⟨h, g⟩ => h.clm_apply g)
  simpa only [one_mul] using hg.jet.clm_apply hf.jet (.const m)

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {a : Hy (E → R)} (ha : Fee m a x) (hf : Fee m f x) :
    Fee m (fun y => a y • f y) x :=
  (ha.map (.lsmul ℝ R)).clm hf

theorem mul {a b : Hy (E → R)} (ha : Fee m a x) (hb : Fee m b x) :
    Fee m (fun y => a y * b y) x := ha.smul hb

end

theorem inv {f : Hy (E → ℝ)} (hf : Fee m f x) (ha : 1 ≲ f x) :
    Fee m (fun y => (f y)⁻¹) x := by
  have hn := ha.nz (.of_forall one_ne_zero)
  refine of_jet ?_ ((hf.cd.and hn).mono fun ⟨h, n⟩ => h.inv n)
  simpa only [inv_one] using hf.jet.inv_real (Budget.bound_base.mpr ha) hn (.const m)

section
variable {ι : Type} [Fintype ι] {p : Hy (E → ι → F)}

theorem app (hp : Fee m p x) (i : ι) : Fee m (fun y => p y i) x :=
  hp.map (.proj (φ := fun _ => F) i)

theorem pi (hp : ∀ i, Fee m (fun y => p y i) x) : Fee m p x := by
  refine of_jet (.pi fun i => (hp i).jet) ?_
  have hh : Ev (∀ i, ContDiffAt ℝ ∞ (fun y => p y i) x) :=
    eventually_all.mpr fun i => (hp i).cd
  exact hh.mono contDiffAt_pi.mpr

end

theorem sum {ι : Type} (f : Hy (ι → E → F)) (s : Finset ι)
    (hf : ∀ i ∈ s, Fee m (f i) x) :
    Fee m (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact std 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem slice {f : Hy (E × F → G)} {y : Hy F} (hf : Fee m f (x, y)) :
    Fee m (sectionAt x f) y := by
  constructor
  · exact hf.cd.mono fun h => cd_section h
  · exact (.trans (.of_le (.of_forall (jnorm_nonneg ..)) (hf.jet.cd.mono jnorm_sectionAt))
      hf.bound)

theorem pull (L : E →L[ℝ] F) {f : Hy (F → G)} (hf : Fee m f (L x)) :
    Fee m (fun y => f (L y)) x := by
  constructor
  · exact hf.cd.mono fun h => h.comp x L.contDiff.contDiffAt
  · exact .trans (.of_le (.of_forall (jnorm_nonneg ..))
      (hf.jet.cd.mono (jnorm_comp_clm L))) (hf.bound.const_mul _)

theorem left {f : Hy (E → G)} {z : Hy (E × F)} (hf : Fee m f z.1) :
    Fee m (fun y => f y.1) z := hf.pull (.fst ℝ E F)

theorem right {f : Hy (F → G)} {z : Hy (E × F)} (hf : Fee m f z.2) :
    Fee m (fun y => f y.2) z := hf.pull (.snd ℝ E F)

theorem of_compact {f : E → F} {S : Set E} (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (hx : Ev (x ∈ S)) :
    Fee m f x :=
  of_jet (.of_compact hs (fun x h => (hf x h).of_le (finite_le m)) hx)
    (hx.mono fun h => hf _ h)

theorem of_compactSupport {f : E → F} (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) (x : Hy E) : Fee m f x := by
  by_cases h : Ev (x ∈ tsupport f)
  · exact of_compact hc (fun _ _ => hd.contDiffAt) h
  · exact of_zero ((ev_not.mpr h).mono notMem_tsupport_iff_eventuallyEq.mp)

theorem of_std [FiniteDimensional ℝ E] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hx : ‖x‖ ≲ 1) : Fee m f x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  have := FiniteDimensional.proper_real E
  apply of_compact (isCompact_closedBall (0 : E) C) (fun _ _ => hf.contDiffAt)
  simpa only [mem_closedBall, dist_zero_right, abs_norm] using hC

theorem smooth [FiniteDimensional ℝ F] (g : F → G) (hg : ContDiff ℝ ∞ g)
    (hf : Fee m f x) : Fee m (fun y => g (f y)) x :=
  (of_std hg hf.val).comp hf

end Fee

theorem tame_iff {f : Hy (E → F)} {S : Hy (Set E)} :
    Tame m S f ↔ ∀ x : Hy E, Ev (x ∈ S) → Fee m f x :=
  ⟨fun h x hx => ⟨hx.mp (h.cd.mono fun h => h x), h.bound x hx⟩, fun h =>
    ⟨ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).cd, fun x hx => (h x hx).bound⟩⟩

section
variable {f : Hy (E → F)} {S : Hy (Set E)} {C : ℝ}

theorem tame_paid (h : Ev (Paid m C S f)) : Tame m S f :=
  ⟨h.mono Paid.cd, fun x hx =>
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) (hx.mp (h.mono fun h => h.bound x)))
      (.const C)⟩

theorem fee_paid (h : Ev (Paid m C S f)) {x : Hy E} (hx : Ev (x ∈ S)) :
    Fee m f x :=
  tame_iff.mp (tame_paid h) x hx

theorem Tame.paid (h : Tame m S f) :
    ∃ C : ℝ, 0 < C ∧ Ev (Paid m C S f) := by
  obtain ⟨C, hC, hb⟩ := uniformizeBound (· ∈ S) (jnorm m f) (fun _ => 1) h.bound
  simp only [abs_one, mul_one] at hb
  exact ⟨C, hC, (h.cd.and hb).mono fun ⟨hc, h⟩ => ⟨hc, fun x hx => le_of_abs_le (h x hx)⟩⟩

theorem Tame.at_fee (h : Tame m S f) {x : Hy E} (hx : Ev (x ∈ S)) : Fee m f x :=
  tame_iff.mp h x hx

theorem Tame.mono {n} (h : Tame m S f) (hn : n ≤ m) : Tame n S f :=
  tame_iff.mpr fun _ hx => (h.at_fee hx).mono hn

end

theorem norm_limited {T : Type} [NormedAddCommGroup T] {S : Set T}
    (h : IsCompact S) {x : Hy T} (hx : Ev (x ∈ S)) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (f := id) continuousOn_id
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (hx.mono fun h => hC x h)) (.const C)

/-! ## Application to tester operators -/

namespace Fee

theorem section_dir {f : Hy (E × F → G)} {v : Hy (E × F → F)} {z : Hy (E × F)}
    (hf : Fee (m+1) f z) (hv : Fee m v z) :
    Fee m (fun z => fderiv ℝ (sectionAt z.1 f) z.2 (v z)) z := by
  refine (hf.fderiv.clm ((std (0:E)).prod hv)).congr ?_
  filter_upwards [hf.cd] with _ h
  filter_upwards [(h.of_le (show 1 ≤ _ by decide)).eventually (by decide)] with y hy
  have d := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have e := ((hy.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun x => (y.1, x)) y.2 d)
  exact DFunLike.congr_fun e.fderiv (v y)

section
variable {f : Hy (E × V 4 → F)} {z : Hy (E × V 4)}

theorem section_pd (hf : Fee (m+1) f z) (i) :
    Fee m (fun z => pd i (sectionAt z.1 f) z.2) z :=
  hf.section_dir (std (Pi.single i 1))

theorem section_grad (hf : Fee (m+1) f z) :
    Fee m (fun z => grad (sectionAt z.1 f) z.2) z :=
  .pi hf.section_pd

theorem section_j2 (hf : Fee (m+2) f z) :
    Fee m (fun z => j2 (sectionAt z.1 f) z.2) z :=
  .prod (.prod (hf.mono (by omega)) (hf.section_grad.mono (by omega)))
    (.pi fun i => .pi fun j => (hf.section_pd j).section_pd i)
end

section
variable {I : Type} [Fintype I] {x : Hy E}

theorem entry [FiniteDimensional ℝ F] {f : Hy (E → Matrix I I F)} (hf : Fee m f x) (i j) :
    Fee m (fun x => f x i j) x :=
  hf.map (Matrix.entryLinearMap ℝ F i j).toContinuousLinearMap

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
  {v w : Hy (E → I → R)}

theorem dot (hv : Fee m v x) (hw : Fee m w x) :
    Fee m (fun x => v x ⬝ᵥ w x) x :=
  sum (fun i x => v x i * w x i) Finset.univ fun i _ => (hv.app i).mul (hw.app i)

theorem mulVec [FiniteDimensional ℝ R] {M : Hy (E → Matrix I I R)}
    (hM : Fee m M x) (hv : Fee m v x) :
    Fee m (fun x => M x *ᵥ v x) x :=
  .pi fun i => dot (.pi (hM.entry i)) hv

end

variable {p : Hy (E → LC I ℂ)} {k : Hy (E → V 4)}

protected theorem symbol (hp : Fee m p x) (hk : Fee m k x) :
    Fee m (fun x => symbol (p x) (k x)) x :=
  hk.dot (hp.fst.mulVec hk)

protected theorem transVec (hp : Fee m p x) (hk : Fee m k x) :
    Fee m (fun x => transVec (p x) (k x)) x :=
  .neg (.pi fun i => dot (.pi fun j => (hp.fst.entry i j).add (hp.fst.entry j i)) hk)

protected theorem slipVec (hp : Fee m p x) :
    Fee m (fun x => slipVec (p x)) x :=
  .prod (hp.fst.entry 0 0) (hp.transVec (std dt))

protected theorem potential {j : Hy (E → Jet2 ℝ)} {v : Hy (E → I → ℂ)}
    (hp : Fee m p x) (hj : Fee m j x) (hv : Fee m v x) :
    Fee m (fun x => potential (p x) (j x) (v x)) x := by
  let A : Hy (Fin 4 → Fin 4 → E → I → ℂ) := fun i l x =>
    (p x).a i l • (j x).2 i l • v x
  exact .neg (.add (sum (fun i x => ∑ l, A i l x) Finset.univ fun i _ =>
    sum (A i) Finset.univ fun l _ =>
      (hp.fst.entry i l).smul (((hj.snd.app i).app l).smul hv))
    (sum (fun i x => (p x).b i *ᵥ ((j x).1.2 i • v x)) Finset.univ fun i _ =>
      (hp.snd.fst.app i).mulVec ((hj.fst.snd.app i).smul hv)))

end

section
variable {I : Type} [Fintype I]
  {p : Hy (E × V 4 → LC I ℂ)} {u : Hy (E × V 4 → I → ℂ)} {φ : Hy (E × V 4 → ℝ)}
  {z : Hy (E × V 4)}

theorem section_act (hp : Fee m p z) (hu : Fee (m+2) u z) :
    Fee m (fun z => act (sectionAt z.1 p) (sectionAt z.1 u) z.2) z :=
  (hp.map (LC.residL I ℂ)).clm hu.section_j2

theorem section_transport (hp : Fee m p z) (hφ : Fee (m+2) φ z) (hu : Fee (m+1) u z) :
    Fee m (fun z => transport (sectionAt z.1 p) (sectionAt z.1 φ) (sectionAt z.1 u) z.2) z :=
  (hp.potential hφ.section_j2 (hu.mono (by omega))).add
    (hu.section_dir (hp.transVec (hφ.section_grad.mono (by omega))))

end

end Fee

/-! ## Oscillation cost -/

theorem norm_osc (N) : ‖osc N‖ = |N| := by simp [osc]

theorem norm_cis (N r) : ‖cis N r‖ = 1 := by
  rw [cis, osc, mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

theorem hasDeriv_cis (N r) : HasDerivAt (cis N) (cis N r * osc N) r := by
  simpa only [Complex.ofReal_one, mul_one] using!
    ((hasDerivAt_id' r).ofReal_comp.const_mul (osc N)).cexp

theorem iteratedDeriv_cis (N) (m : ℕ) :
    iteratedDeriv m (cis N) = fun r => cis N r * osc N ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    funext r
    rw [iteratedDeriv_succ, ih, ((hasDeriv_cis N r).mul_const _).deriv,
      pow_succ', mul_assoc]

theorem jnorm_cis {N : ℝ} (hN : 1 ≤ N) (m : ℕ) (r) :
    jnorm m (cis N) r ≤ N ^ m := by
  refine jnorm_le_iff.mpr fun i hi => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cis, norm_mul,
    norm_cis, one_mul, norm_pow, norm_osc, abs_of_nonneg (zero_le_one.trans hN)]
  exact pow_le_pow_right₀ hN hi

section

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {φ : Hy (E → ℝ)} {N : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

theorem twist_bound (hN : Ev (1 ≤ N)) (hφ : Fee m φ x) (hf : Fee m f x) :
    jnorm m (twist N φ f) x ≲ N^m := by
  have h : JetAt .base m (N^m) (cis N) (φ x) :=
    .of_bound .rfl (hN.mono fun h =>
      ⟨(cis_cd N).contDiffAt.of_le (finite_le m), jnorm_cis h _ _⟩)
  have hh := ((hφ.jet.comp_left h (.const m)).bilinear
    (.lsmul ℝ ℂ) hf.jet (.const m)).bound
  simp only [mul_one] at hh
  exact Budget.bound_base.mp hh

end

/-! ## Non-stationary estimates -/

variable {I : Type} [Fintype I]

section
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {φ : Hy (E → ℝ)} {f : Hy (E → F)} {N : Hy ℝ} {K : Set E}

theorem twist_decay (hN : Ev (1 ≤ N)) (hK : IsCompact K)
    (hs : Ev (Function.support f ⊆ K))
    (h : ∀ x : Hy E, Ev (x ∈ tsupport f) →
      Fee (m+1) φ x ∧ 1 ≲ ‖fderiv ℝ φ x‖ ∧ Fee m f x) :
    ‖∫ x, twist N φ f x ∂μ‖ ≲ (N^m)⁻¹ := by
  have g : ‖∫ x, twist N φ f x ∂μ‖ * |N|^m ≲ 1 := by
    refine (.trans (Budget.bound_base.mp ?_) (.const (1 * μ.real K)))
    exact nonstationary_jet μ (A := 1) (φ := φ) N (.const m)
      (S := fun [UIdx] => K) (ev_const.mpr hK) hs fun x hx =>
      let hh := h x hx
      ⟨hh.1.jet, Budget.bound_base.mpr hh.2.1, hh.2.2.jet⟩
  have hn : Ev (|N|^m = N^m ∧ 0 < N^m) := by
    filter_upwards [hN] with _ hN
    have p := lt_of_lt_of_le zero_lt_one hN
    rw [abs_of_pos p]
    exact ⟨rfl, pow_pos p _⟩
  ugrow [g, hn.left, hn.right]

end

/-- A test of limited cost to an indicated order. -/
structure Probe (m : ℕ) (D : Hy (Set (V 4))) (a : Hy (Field I)) : Prop where
  test : Ev (Test D a)
  fee_at : ∀ (x : Hy (V 4)), Ev (x ∈ D) → Fee m a x

variable {D : Hy (Set (V 4))} {K : Set (V 4)} {φ : Hy (V 4 → ℝ)}
  {a : Hy (Field I)} {N : Hy ℝ} {C : ℝ}

namespace Probe

theorem mono {n} (ha : Probe m D a) (hn : n ≤ m) : Probe n D a :=
  ⟨ha.test, fun x hx => (ha.fee_at x hx).mono hn⟩

theorem off (ha : Probe m D a) {x : Hy (V 4)} (hx : Ev (x ∉ D)) :
    Ev (a =ᶠ[𝓝 x] 0) := by
  filter_upwards [ha.test, hx] with _ ha hx
  exact ha.vanishes hx

theorem fee (ha : Probe m D a) (x : Hy (V 4)) : Fee m a x := by
  by_cases h : Ev (x ∈ D)
  · exact ha.fee_at x h
  · exact .of_zero (ha.off (ev_not.mpr h))

theorem widen {D' : Hy (Set (V 4))} (ha : Probe m D a) (h : Ev (D ⊆ D')) :
    Probe m D' a :=
  ⟨(ha.test.and h).mono fun ⟨ha, h⟩ => ha.mono h, fun x _ => ha.fee x⟩

theorem test_twist (ha : Probe m D a) (hp : Tame m D φ) :
    Ev (Test D (twist N φ a)) :=
  (ha.test.and hp.cd).mono fun ⟨ha, h⟩ => ha.twist N h

end Probe

theorem grad_le {n} (f : V n → F) (x : V n) : ‖grad f x‖ ≤ ‖fderiv ℝ f x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [Pi.norm_single, norm_one, mul_one] using!
    (fderiv ℝ f x).le_opNorm (Pi.single i 1)

variable {H : Hy (Functional I)} {k : ℕ}

/-- Rapid decay for a smooth volume source with nonstationary phase. -/
theorem volume_decay (hK : IsCompact K) (hD : Ev (D ⊆ K))
    (hH : Ev (VolumeSource m C K H))
    (hk : k ≤ m)
    (hφ : Tame (k+1) D φ)
    (hg : ∀ x : Hy (V 4), Ev (x ∈ D) → 1 ≲ ‖grad φ x‖)
    (ha : Probe k D a) (hN : Ev (1 ≤ N)) :
    ‖H (twist N φ a)‖ ≲ (N^k)⁻¹ := by
  obtain ⟨v, hv⟩ := ev_exists.mp hH
  let f : Hy (V 4 → ℂ) := fun x => v x ⬝ᵥ a x
  have hs : Ev (tsupport f ⊆ D) := by
    filter_upwards [ha.test] with _ h
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport a)).trans h.supp
    apply subset_tsupport
    intro h
    exact hx (by dsimp [f]; rw [h, dotProduct_zero])
  have he : Ev (H (twist N φ a) = ∫ x, twist N φ f x) := by
    filter_upwards [ha.test_twist (N := N) (hφ.mono k.le_succ), hD, hv] with _ ht hd hv
    rw [hv.2 _ (ht.mono hd)]
    simp only [twist, f, dotProduct_smul]
  refine .trans (.of_ev_eq (he.mono (congrArg _)))
    (twist_decay volume (f := f) (φ := φ) (m := k) hN hK ?_ ?_)
  · filter_upwards [hs, hD] with _ hs hd using (subset_tsupport _).trans (hs.trans hd)
  · intro x hx
    have hd : Ev (x ∈ D) := hx.mp (hs.mono fun h => @h x)
    have hvx := fee_paid hv.left (x := x) (hd.mp (hD.mono fun h => @h x))
    exact ⟨hφ.at_fee hd, (hg x hd).trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (grad_le ..))), (hvx.mono hk).dot (ha.fee x)⟩

/-- Rapid decay for an arc source with transverse meetings. -/
theorem arc_decay {t : Hy Trace} {Cg : ℝ} (hc : 0 < Cg)
    (hD : Ev (D ⊆ K)) (hH : Ev (ArcSource m C K H t))
    (hk : k+1 ≤ m)
    (hφ : Tame (k+1) D φ) (hg : Ev (t.Cross Cg D φ))
    (ha : Probe k D a) (hN : Ev (1 ≤ N)) :
    ‖H (twist N φ a)‖ ≲ (N^k)⁻¹ := by
  unfold ArcSource at hH
  obtain ⟨v, hv⟩ := ev_exists.mp hH.right.right.right.right
  let f : Hy (ℝ → ℂ) :=
    (Ioc t.a t.b).indicator (fun r => v r ⬝ᵥ a (t.path r))
  have he : Ev (H (twist N φ a) = ∫ x, twist N (φ ∘ t.path) f x) := by
    filter_upwards [ha.test_twist (N := N) (hφ.mono k.le_succ), hD, hv, hH]
      with _ ht hd hv hh
    rw [hv.2 _ (ht.mono hd), intervalIntegral.integral_of_le hh.2.1,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc t.a t.b
    · simp only [twist, f, indicator_of_mem hx, dotProduct_smul, Function.comp_apply]
    · simp only [twist, f, indicator_of_notMem hx, smul_zero]
  have hs : Ev (tsupport f ⊆ Icc t.a t.b ∩ t.path ⁻¹' D) := by
    filter_upwards [ha.test, hH] with _ ha hh
    have ct : ContinuousOn t.path (Icc t.a t.b) := fun x hx =>
      (hh.2.2.2.1.cd x hx).continuousAt.continuousWithinAt
    refine (closure_minimal (fun r hr => ?_)
      (ct.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_tsupport a))).trans
      (fun _ h => ⟨h.1, ha.supp h.2⟩)
    have h : r ∈ Ioc t.a t.b := by_contra fun h => hr (indicator_of_notMem h _)
    refine ⟨Ioc_subset_Icc_self h, subset_tsupport _ ?_⟩
    intro hz
    exact hr (by simp only [f, indicator_of_mem h, hz, dotProduct_zero])
  refine .trans (.of_ev_eq (he.mono (congrArg _)))
    (twist_decay volume (f := f) (φ := φ ∘ t.path) (m := k) hN
      (K := Icc (-C) C) isCompact_Icc ?_ ?_)
  · filter_upwards [hs, hH] with _ hs hh
    exact fun _ h => Icc_subset_Icc hh.1 hh.2.2.1 (hs (subset_tsupport _ h)).1
  intro r hr
  have hd : Ev (r ∈ Icc t.a t.b ∧ t.path r ∈ D) :=
    hr.mp (hs.mono fun h => @h r)
  have hp := (fee_paid hH.right.right.right.left hd.left).mono hk
  have hvr := (fee_paid hv.left hd.left).mono (Nat.le_of_succ_le hk)
  have hg' := (hg.and hd).mono fun ⟨g, h⟩ => g r h.1 h.2
  refine ⟨(hφ.at_fee hd.right).comp hp, ?_, ?_⟩
  · simp only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    ugrow [hc, hg'.right]
  refine (hvr.dot ((ha.fee (t.path r)).comp (hp.mono k.le_succ))).congr ?_
  filter_upwards [hg'.left] with _ h
  exact (isOpen_Ioo.eventually_mem h).mono fun _ h => indicator_of_mem (Ioo_subset_Ioc_self h) _

/-! ## Crude estimate at frequency `N` -/

theorem crude_bound {d : ℕ} {w : Hy (Functional I)} (hw : Ev (Crude d C K w))
    {R : Hy ℝ} (ha : Ev (Test K a))
    (h : ∀ x : Hy (V 4), jnorm d a x ≲ R) : ‖w a‖ ≲ R := by
  obtain ⟨L, _, hx⟩ := uniformizeBound (fun _ => True) (jnorm d a) (fun _ => R)
    (fun x _ => h x)
  refine .of_at (L*C) ?_
  filter_upwards [hw, ha, hx] with _ hw ha hx
  rw [abs_norm, mul_right_comm]
  exact hw.scale ha (fun x => le_of_abs_le (hx x trivial))

theorem crude_twist {d : ℕ} {w : Hy (Functional I)} (hw : Ev (Crude d C K w))
    (hD : Ev (D ⊆ K)) (hN : Ev (1 ≤ N))
    (ha : Probe d D a) (hφ : Tame d D φ) :
    ‖w (twist N φ a)‖ ≲ N^d := by
  have ht := ha.test_twist (N := N) hφ
  refine crude_bound hw
    ((ht.and hD).mono fun ⟨h, s⟩ => h.mono s) fun x => ?_
  by_cases hx : Ev (x ∈ D)
  · exact twist_bound hN (hφ.at_fee hx) (ha.fee x)
  exact (Bound.of_ev_eq ((ht.and (ev_not.mpr hx)).mono fun ⟨h, n⟩ =>
    (jnorm_congr (h.vanishes n)).trans jnorm_zero_fun)).trans .zero

end

section

variable {I : Type} [Fintype I] {K : Set (V 4)} {d : ℕ} {C : ℝ}

/-! ## Differentiating tests -/

namespace Crude

variable {w : Functional I} {f : ℝ × V 4 → I → ℂ} {s : ℝ}

-- Smooth tests on some open interval.

def CurveAt (K : Set (V 4)) (f : ℝ × V 4 → I → ℂ) (s : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 s, Test K (sectionAt t f) ∧ ∀ x, ContDiffAt ℝ ∞ f (t, x)

/-- Factor out the increment, reducing smooth test-family differentiation to
the crude estimate. A smooth divided difference stays supported in `K`. -/
theorem factor (h : Crude d C K w) (hf : CurveAt K f s) :
    ∃ g : ℝ × V 4 → I → ℂ, CurveAt K g s ∧
      sectionAt s g = sectionAt s (durDeriv f) ∧
      ∀ᶠ t in 𝓝 s, w (sectionAt t f) - w (sectionAt s f) =
        (t-s) • w (sectionAt t g) := by
  obtain ⟨U, hU, op, hs⟩ := _root_.mem_nhds_iff.mp hf
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hs)
  have hc : ContDiffOn ℝ ∞ f (U ×ˢ univ) :=
    fun z hz => ((hU hz.1).2 z.2).contDiffWithinAt
  obtain ⟨M, hM, diff, diag⟩ := PDE.exists_secant_on (n := ⊤)
    (isClosed_closedBall.prod isClosed_univ) (op.prod isOpen_univ)
    (Set.prod_mono hsub Subset.rfl) (hc.of_le (by decide))
  let g := fun z => M (z, (s, z.2)) (1, 0)
  have hg : ContDiff ℝ ∞ g :=
    (hM.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_snd))).clm_apply contDiff_const
  have sb : s ∈ closedBall s r := mem_closedBall_self hr.le
  have e (t) (ht : t ∈ closedBall s r) :
      sectionAt t f - sectionAt s f = (t-s) • sectionAt t g := by
    funext x
    have e := diff (t, x) ⟨ht, trivial⟩ (s, x) ⟨sb, trivial⟩
    rw [show (t, x)-(s, x) = (t-s) • (1, (0 : V 4)) by ext <;> simp, map_smul] at e
    exact e
  have off (x : V 4) (hx : x ∉ K) (t) (ht : t ∈ closedBall s r) (hne : t ≠ s) :
      g (t, x) = 0 := by
    have l := congrFun (e t ht) x
    rw [Pi.sub_apply, (hU (hsub ht)).1.off hx, (hU hs).1.off hx, sub_self,
      Pi.smul_apply] at l
    exact (smul_eq_zero.mp l.symm).resolve_left (sub_ne_zero.mpr hne)
  have nx := closedBall_mem_nhds s hr
  have test (t) (ht : t ∈ closedBall s r) : Test K (sectionAt t g) := by
    refine test_of_compact h.compact
      (fun _ _ => cd_section hg.contDiffAt) ?_
    intro x
    contrapose
    intro hx
    rw [Function.notMem_support]
    obtain rfl | hne := eq_or_ne t s
    · have l : Continuous (fun t => g (t, x)) :=
        hg.continuous.comp (continuous_id.prodMk continuous_const)
      refine tendsto_nhds_unique_of_eventuallyEq (l.continuousAt.continuousWithinAt
        (s := {t}ᶜ)) tendsto_const_nhds ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds nx, self_mem_nhdsWithin] with y hy hne
      exact off x hx y hy hne
    exact off x hx t ht hne
  refine ⟨g, ?_, ?_, ?_⟩
  · filter_upwards [nx] with t ht using ⟨test t ht, fun _ => hg.contDiffAt⟩
  · funext x
    exact DFunLike.congr_fun (diag (s, x) ⟨sb, trivial⟩) (1, 0)
  · filter_upwards [nx] with t ht
    rw [← h.linear.sub (hU (hsub ht)).1 (hU hs).1, e t ht, h.linear.real_smul (test t ht)]

theorem localBound (h : Crude d C K w) (hf : CurveAt K f s) :
    ∃ R, ∀ᶠ t in 𝓝 s, ‖w (sectionAt t f)‖ ≤ R := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hf
  have cd (z : ℝ × V 4) (hz : z.1 ∈ closedBall s r) : ContDiffAt ℝ d f z :=
    ((hs hz).2 _).of_le (finite_le d)
  have j : ContinuousOn (jnorm d f) (closedBall s r ×ˢ K) :=
    fun z hz => (cd z hz.1).continuousAt_jnorm.continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s r).prod h.compact).exists_bound_of_continuousOn j
  refine ⟨max B 1 * C, ?_⟩
  filter_upwards [closedBall_mem_nhds s hr] with t ht
  apply h.scale (hs ht).1
  intro x
  by_cases hx : x ∈ K
  · exact (jnorm_sectionAt (cd (t, x) ht)).trans
      ((le_abs_self _).trans ((hB (t, x) ⟨ht, hx⟩).trans (le_max_left ..)))
  rw [jnorm_congr ((hs ht).1.vanishes hx), jnorm_zero_fun]
  positivity

theorem curve_continuous (h : Crude d C K w) (hf : CurveAt K f s) :
    ContinuousAt (fun t => w (sectionAt t f)) s := by
  obtain ⟨g, hg, -, e⟩ := h.factor hf
  obtain ⟨R, hR⟩ := h.localBound hg
  have t : Tendsto (fun t => ‖t-s‖ * R) (𝓝 s) (𝓝 0) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 s)).sub_const s).norm.mul_const R
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    (fun _ => norm_nonneg _)) ?_ t)
  filter_upwards [e, hR] with t et ht
  rw [et, norm_smul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

/-- Differentiate a smooth family of tests under the functional. -/
theorem hasDerivAt (h : Crude d C K w) (hf : CurveAt K f s) :
    HasDerivAt (fun t => w (sectionAt t f)) (w (sectionAt s (durDeriv f))) s := by
  obtain ⟨g, hg, e₀, e⟩ := h.factor hf
  rw [← e₀, hasDerivAt_iff_tendsto_slope]
  refine ((h.curve_continuous hg).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds e, self_mem_nhdsWithin] with t et ht
  rw [slope_def_module, et, inv_smul_smul₀ (sub_ne_zero.mpr ht)]

end Crude

/-! ## Tube flux

Propagate amplitude `b` without change along backward rays in the tube.
The effective transport of the tested value is handled later by estimates,
so we needn't solve even an ODE of amplitudes here.

The auxiliary variable lets us use a real phase in a full ray tube even if
the desired launch phase is only *approximately* null. Applying `act` to
the oscillatory test gives a total derivative in this variable plus
lower order terms. A second-order error costs derivatives of `b` but also
gains a power of the frequency in the final estimate.
-/

namespace Tube

variable (t : Tube) (p : Coeff I) (b : ℝ × V 4 → I → ℂ)

def weighted (z : ℝ × V 4) : I → ℂ := t.L z • b z

/-- Lower order part in the flux expression. -/
def fluxCorrection (z : ℝ × V 4) : I → ℂ :=
  fderiv ℝ b z (slipVec (p z.2))

def flux (N : ℝ) : ℝ × V 4 → I → ℂ :=
  twist N t.φ (fluxCorrection p b - osc N • t.weighted b)

/-- Zeroth order along the amplitude. -/
def growth (z : ℝ × V 4) : I → ℂ :=
  potential (p z.2) (j2 (sectionAt z.1 t.φ) z.2) (b z) + durDeriv t.L z • b z

def error (z : ℝ × V 4) : I → ℂ :=
  act p (sectionAt z.1 b) z.2 - durDeriv (fluxCorrection p b) z

variable {b} {z : ℝ × V 4}

theorem drift_cancel (hb : DifferentiableAt ℝ b z)
    (h : fderiv ℝ b z (t.drift p z) = 0) :
    fderiv ℝ (sectionAt z.1 b) z.2 (transVec (p z.2) (t.k z)) =
      durDeriv t.φ z • fluxCorrection p b z - t.L z • durDeriv b z := by
  let v := transVec (p z.2) (t.k z)
  have d : fderiv ℝ (sectionAt z.1 b) z.2 v = fderiv ℝ b z (0, v) := by
    let i := ((hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2))
    exact DFunLike.congr_fun (hb.hasFDerivAt.comp z.2 i).fderiv v
  rw [drift, map_sub, map_smul, sub_eq_zero] at h
  rw [d, eq_sub_iff_add_eq, durDeriv, ← map_smul, ← map_add,
    show (0, v) + t.L z • (1, 0) = (t.L z, v) by simp]
  exact h

theorem flux_time (N : ℝ) (hf : DifferentiableAt ℝ t.φ z)
    (hl : DifferentiableAt ℝ t.L z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ (fluxCorrection p b) z) :
    durDeriv (t.flux p b N) z =
      cis N (t.φ z) •
        (durDeriv (fluxCorrection p b) z -
          osc N • (t.L z • durDeriv b z + durDeriv t.L z • b z) +
          osc N • durDeriv t.φ z •
            (fluxCorrection p b z - osc N • t.L z • b z)) := by
  have d := hc.hasFDerivAt.sub
    ((hl.hasFDerivAt.smul hb.hasFDerivAt).const_smul (osc N))
  rw [durDeriv, flux, show t.weighted b = t.L • b from rfl,
    fderiv_twist _ hf d.differentiableAt, d.fderiv]
  rfl

theorem flux_identity (N : ℝ) (hf : ContDiffAt ℝ 2 t.φ z)
    (hl : DifferentiableAt ℝ t.L z) (hb : ContDiffAt ℝ 2 b z)
    (hc : DifferentiableAt ℝ (fluxCorrection p b) z)
    (he : symbol (p z.2) (t.k z) = t.L z * durDeriv t.φ z)
    (h : fderiv ℝ b z (t.drift p z) = 0) :
    durDeriv (t.flux p b N) z =
      act p (sectionAt z.1 (twist N t.φ b)) z.2 -
        osc N • twist N t.φ (t.growth p b) z - twist N t.φ (error p b) z := by
  rw [flux_time t p N (hf.differentiableAt (by decide)) hl
    (hb.differentiableAt (by decide)) hc]
  have f : ContDiffAt ℝ 2 (sectionAt z.1 t.φ) z.2 := cd_section hf
  have g : ContDiffAt ℝ 2 (sectionAt z.1 b) z.2 := cd_section hb
  rw [show sectionAt z.1 (twist N t.φ b) =
        twist N (sectionAt z.1 t.φ) (sectionAt z.1 b) from rfl,
    act_twist N p f g, transport, ← k,
    t.drift_cancel p (hb.differentiableAt (by decide)) h, he]
  exact alg _ _ _ _ _ _ _ _ _ _
where
  alg (c : ℂ) (l r dl : ℝ) (b db q dq A V : I → ℂ) :
      c • (dq - osc N • (l • db + dl • b) + osc N • r • (q - osc N • l • b)) =
        c • (A + osc N • (V + (r • q - l • db)) + N^2 • (l*r) • b)
          - osc N • c • (V + dl • b) - c • (A - dq) := by
    rw [smul_comm (osc N) c, ← smul_sub, ← smul_sub]
    congr 1
    rw [smul_sub r, smul_sub (osc N), smul_comm r (osc N),
      ← mul_smul (osc N) (osc N), osc_twice, neg_smul, Complex.coe_smul,
      mul_comm l r, mul_smul r l]
    simp only [smul_add (osc N), smul_sub (osc N)]
    abel

end Tube

namespace Tube

variable {t : Tube} {p : Coeff I} {m : ℕ} {Cg : ℝ} {U T : Set (V 4)} {path : Trace}
  {start : V 4 → ℝ} {b : ℝ × V 4 → I → ℂ} {s : ℝ}

/-- Smooth amplitude carried in the tube, vanishing near its sides. -/
structure Profile (t : Tube) (b : ℝ × V 4 → I → ℂ) : Prop where
  cd : ∀ z ∈ t.D, ContDiffAt ℝ ∞ b z
  off : ∀ z, z.1 ∈ t.S → z ∉ t.D → b =ᶠ[𝓝 z] 0

namespace Profile

theorem cdAt (hb : t.Profile b) {z} (hs : z.1 ∈ t.S) :
    ContDiffAt ℝ ∞ b z := by
  by_cases h : z ∈ t.D
  · exact hb.cd z h
  · exact contDiffAt_const.congr_of_eventuallyEq (hb.off _ hs h)

theorem test (hb : t.Profile b) (hs : s ∈ t.S) (hK : IsCompact K) (hk : t.slice s ⊆ K) :
    Test (t.slice s) (sectionAt s b) := by
  have sub : tsupport (sectionAt s b) ⊆ t.slice s := by
    intro x
    contrapose
    intro hx
    exact notMem_tsupport_iff_eventuallyEq.mpr ((hb.off _ hs hx).comp_tendsto
      (tendsto_const_nhds.prodMk_nhds tendsto_id))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hK.of_isClosed_subset (isClosed_tsupport _)
    (sub.trans hk), sub⟩
  intro x
  exact cd_section (hb.cdAt (z := (s, x)) hs)

theorem localize (hb : t.Profile b) {c : ℝ × V 4 → I → ℂ}
    (hc : ∀ z ∈ t.D, ContDiffAt ℝ ∞ c z) (h : ∀ z, b =ᶠ[𝓝 z] 0 → c z = 0) :
    t.Profile c :=
  ⟨hc, fun z hs hz => (hb.off z hs hz).eventuallyEq_nhds.mono h⟩

protected theorem weighted (hb : t.Profile b) (ht : t.Good m Cg U K T path p start) :
    t.Profile (t.weighted b) := by
  refine hb.localize (fun z hz => (ht.weight.cd z hz).smul (hb.cd z hz)) ?_
  intro z h; rw [weighted, h.eq_of_nhds, Pi.zero_apply, smul_zero]

protected theorem growth (hb : t.Profile b)
    (hc : ∀ z ∈ t.D, ContDiffAt ℝ ∞ (t.growth p b) z) :
    t.Profile (t.growth p b) := by
  refine hb.localize hc ?_
  intro z h
  rw [growth, h.eq_of_nhds, Pi.zero_apply, potential_zero, smul_zero, add_zero]

theorem correction_off (p : Coeff I) (z) (h : b =ᶠ[𝓝 z] 0) :
    fluxCorrection p b z = 0 := by
  rw [fluxCorrection, h.fderiv_eq]
  simp

theorem correction (hb : t.Profile b)
    (hc : ∀ z ∈ t.D, ContDiffAt ℝ ∞ (fluxCorrection p b) z) :
    t.Profile (fluxCorrection p b) :=
  hb.localize hc (correction_off p)

protected theorem error (hb : t.Profile b)
    (hc : ∀ z ∈ t.D, ContDiffAt ℝ ∞ (error p b) z) :
    t.Profile (error p b) := by
  refine hb.localize hc ?_
  intro z h
  have e : fluxCorrection p b =ᶠ[𝓝 z] 0 :=
    h.eventuallyEq_nhds.mono (correction_off p)
  have e' : sectionAt z.1 b =ᶠ[𝓝 z.2] 0 :=
    h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [error, act_off p e', durDeriv, e.fderiv_eq]
  simp

protected theorem flux (hb : t.Profile b) (ht : t.Good m Cg U K T path p start)
    (hc : t.Profile (fluxCorrection p b)) (N : ℝ) :
    t.Profile (t.flux p b N) := by
  have h := hb.weighted ht
  refine ⟨fun z hz => twist_cd N (ht.phase.cd z hz) ((hc.cd z hz).sub
    ((contDiffAt_const (c := osc N)).smul (h.cd z hz))), ?_⟩
  intro z hs hz
  filter_upwards [h.off _ hs hz, hc.off _ hs hz] with x e e'
  rw [flux, twist, Pi.sub_apply, Pi.smul_apply, e, e', Pi.zero_apply, smul_zero, sub_self,
    smul_zero]

end Profile

namespace Good

omit [Fintype I] in
theorem slice_subset (ht : t.Good m Cg U K T path p start) (s) : t.slice s ⊆ K :=
  fun x hx => (ht.subset (show (s, x) ∈ _ from hx)).2

omit [Fintype I] in
theorem phase_cd (ht : t.Good m Cg U K T path p start) (s) :
    ∀ x ∈ t.slice s, ContDiffAt ℝ ∞ (sectionAt s t.φ) x :=
  fun _ hx => cd_section (ht.phase.cd _ hx)

theorem balance (ht : t.Good m Cg U K T path p start) (hb : t.Profile b)
    (h : ∀ z ∈ t.D, fderiv ℝ b z (t.drift p z) = 0)
    (hc : t.Profile (fluxCorrection p b))
    (hg : t.Profile (t.growth p b)) (he : t.Profile (error p b))
    (N : ℝ) (hs : s ∈ t.S) :
    sectionAt s (durDeriv (t.flux p b N)) =
      act p (sectionAt s (twist N t.φ b)) -
        osc N • sectionAt s (twist N t.φ (t.growth p b)) -
        sectionAt s (twist N t.φ (error p b)) := by
  funext x
  by_cases hx : (s, x) ∈ t.D
  · exact flux_identity t p N ((ht.phase.cd _ hx).of_le (by decide))
      ((ht.weight.cd _ hx).differentiableAt (by decide))
      ((hb.cd _ hx).of_le (by decide))
      ((hc.cd _ hx).differentiableAt (by decide)) (ht.eikonal _ hx) (h _ hx)
  · have off {a : ℝ × V 4 → I → ℂ} (ha : t.Profile a) :
        sectionAt s (twist N t.φ a) =ᶠ[𝓝 x] 0 := by
      have e : sectionAt s a =ᶠ[𝓝 x] 0 :=
        (ha.off _ hs hx).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
      filter_upwards [e] with y ey
      change cis N _ • sectionAt s a y = 0
      rw [ey, Pi.zero_apply, smul_zero]
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, act_off p (off hb),
      (off hg).eq_of_nhds, (off he).eq_of_nhds, sectionAt, durDeriv,
      ((hb.flux ht hc N).off _ hs hx).fderiv_eq]
    simp

end Good

/-- Test amplitude pairing in one slice. -/
def pairing (t : Tube) (w : Functional I) (N s : ℝ) (a : Field I) : ℂ :=
  w (twist N (sectionAt s t.φ) a)

theorem flux_deriv (ht : t.Good m Cg U K T path p start)
    (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ p x)
    (hb : t.Profile b) (h : ∀ z ∈ t.D, fderiv ℝ b z (t.drift p z) = 0)
    (hc : t.Profile (fluxCorrection p b))
    (hg : t.Profile (t.growth p b)) (he : t.Profile (error p b))
    {w : Functional I} (hw : Crude d C K w)
    (N : ℝ) (hs : s ∈ t.S) :
    HasDerivAt (fun s => w (sectionAt s (t.flux p b N)))
      (t.pairing (source p w) N s (sectionAt s b) -
       osc N * t.pairing w N s (sectionAt s (t.growth p b)) -
       t.pairing w N s (sectionAt s (error p b))) s := by
  have hf := hb.flux ht hc N
  have curve : Crude.CurveAt K (t.flux p b N) s := by
    filter_upwards [ht.open_S.mem_nhds hs] with y hy
    have hyk := ht.slice_subset y
    exact ⟨(hf.test hy hw.compact hyk).mono hyk, fun _ => hf.cdAt hy⟩
  have tw {a : ℝ × V 4 → I → ℂ} (ha : t.Profile a) :
      Test K (sectionAt s (twist N t.φ a)) :=
    ((ha.test hs hw.compact (ht.slice_subset s)).twist N
      (ht.phase_cd s)).mono (ht.slice_subset s)
  have deriv := hw.hasDerivAt curve
  have t₁ := (tw hb).act hp
  have t₂ := (tw hg).smul (osc N)
  rw [ht.balance hb h hc hg he N hs, hw.linear.sub (t₁.sub t₂) (tw he),
    hw.linear.sub t₁ t₂, hw.linear.smul (tw hg)] at deriv
  exact deriv

theorem flux_pair (ht : t.Good m Cg U K T path p start)
    (hb : t.Profile b) (hc : t.Profile (fluxCorrection p b))
    {w : Functional I} (hw : Crude d C K w)
    (N : ℝ) (hs : s ∈ t.S) :
    w (sectionAt s (t.flux p b N)) =
      t.pairing w N s (sectionAt s (fluxCorrection p b)) -
      osc N * t.pairing w N s (sectionAt s (t.weighted b)) := by
  have tw {a : ℝ × V 4 → I → ℂ} (ha : t.Profile a) :
      Test K (twist N (sectionAt s t.φ) (sectionAt s a)) :=
    ((ha.test hs hw.compact (ht.slice_subset s)).twist N
      (ht.phase_cd s)).mono (ht.slice_subset s)
  have tb := tw (hb.weighted ht)
  rw [pairing, pairing, ← smul_eq_mul, ← hw.linear.smul tb, ← hw.linear.sub (tw hc) (tb.smul _)]
  refine congrArg _ (funext fun x => ?_)
  simp only [sectionAt, flux, twist, Pi.sub_apply, Pi.smul_apply]
  rw [smul_sub, smul_comm _ (osc N)]

/-! ## Lifting a test along the tube -/

open Classical in
/-- Amplitude transported from a given slice. -/
def lift (t : Tube) (s : ℝ) (a : Field I) (z : ℝ × V 4) : I → ℂ :=
  if z ∈ t.D then
    let x := t.F (s, t.Y z)
    (t.L (s, x))⁻¹ • a x
  else 0

theorem lift_eq (ht : t.Good m Cg U K T path p start)
    (s : ℝ) (a : Field I) {z} (hz : z ∈ t.D) :
    t.lift s a =ᶠ[𝓝 z] fun z' =>
      (t.L (s, t.F (s, t.Y z')))⁻¹ • a (t.F (s, t.Y z')) := by
  filter_upwards [ht.open_D.mem_nhds hz] with y hy using ite_eq_left hy

variable {a : Field I}

theorem lift_off (ht : t.Good m Cg U K T path p start)
    (hs : s ∈ t.S) (ha : Test (t.slice s) a) (z : ℝ × V 4) (hS : z.1 ∈ t.S)
    (hz : z ∉ t.D) :
    t.lift s a =ᶠ[𝓝 z] 0 := by
  obtain ⟨B, hB, nz, sub⟩ := exists_compact_subset ht.open_S hS
  rw [mem_interior_iff_mem_nhds] at nz
  let f := fun v : ℝ × V 4 => (v.1, t.F (v.1, t.Y (s, v.2)))
  let Z := B ×ˢ tsupport a
  have mc (v) (hv : v ∈ Z) : (v.1, t.Y (s, v.2)) ∈ t.S ×ˢ t.O :=
    ⟨sub hv.1, (ht.to_chart _ (ha.supp hv.2)).1⟩
  have cf : ContinuousOn f Z := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have cy := (ht.Y.cd _ (ha.supp hv.2)).continuousAt
    exact continuousAt_fst.prodMk
      ((ht.F.cd _ (mc _ hv)).continuousAt.comp (x := v)
        (continuousAt_fst.prodMk (cy.comp (x := v) (continuousAt_const.prodMk continuousAt_snd))))
  have cl := ((hB.prod ha.compact).image_of_continuousOn cf).isClosed
  have outside : z ∉ f '' Z := by
    rintro ⟨v, hv, rfl⟩
    exact hz (ht.from_chart _ (mc _ hv)).1
  filter_upwards [cl.isOpen_compl.mem_nhds outside, continuousAt_fst nz] with y hy hb
  by_cases d : y ∈ t.D
  · obtain ⟨yo, fy⟩ := ht.to_chart _ d
    let x := t.F (s, t.Y y)
    have ax : a x = 0 := by
      by_contra h
      refine hy ⟨(y.1, x), ⟨hb, subset_tsupport a h⟩, ?_⟩
      have ex : t.Y (s, x) = t.Y y := (ht.from_chart (s, t.Y y) ⟨hs, yo⟩).2
      change (y.1, t.F (y.1, t.Y (s, x))) = y
      rw [ex, fy]
    rw [(lift_eq ht s a d).eq_of_nhds]
    change _ • a x = 0
    rw [ax, smul_zero]
  · exact ite_eq_right d

omit [Fintype I] in
theorem Good.weight_ne (ht : t.Good m Cg U K T path p start) (hc : 0 < Cg)
    {z} (hz : z ∈ t.D) :
    t.L z ≠ 0 :=
  abs_pos.mp ((inv_pos.mpr hc).trans_le (ht.elliptic_weight _ hz))

theorem lift_data (ht : t.Good m Cg U K T path p start) (hc : 0 < Cg)
    (hs : s ∈ t.S) (ha : Test (t.slice s) a) :
    t.Profile (t.lift s a) ∧
    (∀ z ∈ t.D, fderiv ℝ (t.lift s a) z (t.drift p z) = 0) ∧
    sectionAt s (t.weighted (t.lift s a)) = a := by
  let g := fun u => (t.L (s, t.F (s, u)))⁻¹ • a (t.F (s, u))
  have hg (z) (hz : z ∈ t.D) : ContDiffAt ℝ ∞ g (t.Y z) := by
    have pair : (s, t.Y z) ∈ t.S ×ˢ t.O := ⟨hs, (ht.to_chart z hz).1⟩
    have fromD := (ht.from_chart _ pair).1
    have F := cd_section (ht.F.cd _ pair)
    have L := (ht.weight.cd _ fromD).fun_comp (t.Y z) (contDiffAt_const.prodMk F)
    exact (L.inv (ht.weight_ne hc fromD)).smul (ha.cd.contDiffAt.comp _ F)
  have e (z) (hz : z ∈ t.D) : t.lift s a =ᶠ[𝓝 z] g ∘ t.Y := lift_eq ht s a hz
  refine ⟨⟨?_, lift_off ht hs ha⟩, ?_, ?_⟩
  · exact fun z hz => ((hg _ hz).comp z (ht.Y.cd z hz)).congr_of_eventuallyEq (e z hz)
  · intro z hz
    rw [(e z hz).fderiv_eq, fderiv_comp z ((hg _ hz).differentiableAt (by decide))
      ((ht.Y.cd z hz).differentiableAt (by decide)), ContinuousLinearMap.comp_apply,
      ht.transport z hz, map_zero]
  · funext x
    rw [sectionAt, weighted, lift]
    split
    · rename_i d
      have r : t.F (s, t.Y (s, x)) = x := (ht.to_chart _ d).2
      simp only [r, smul_inv_smul₀ (ht.weight_ne hc d)]
    · rename_i d
      rw [smul_zero, ha.off d]

end Tube

end

/-! ## Flux costs -/

namespace Fee
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
variable {I : Type} [Fintype I]
  {t : Hy Tube} {p : Hy (Coeff I)} {b : Hy (ℝ × V 4 → I → ℂ)} {z : Hy (ℝ × V 4)}

protected theorem durDeriv {f : Hy (ℝ × V 4 → F)} (hf : Fee (m+1) f z) :
    Fee m (durDeriv f) z :=
  hf.fderiv.clm (std (1, 0))

theorem correction (hp : Fee m p z.2) (hb : Fee (m+1) b z) :
    Fee m (Tube.fluxCorrection p b) z :=
  hb.fderiv.clm hp.right.slipVec

theorem error (hp : Fee (m+1) p z.2) (hb : Fee (m+2) b z) :
    Fee m (Tube.error p b) z :=
  .sub ((hp.mono (by omega : m ≤ m+1)).right.section_act hb)
    (hp.correction hb).durDeriv

theorem growth (hp : Fee m p z.2) (hφ : Fee (m+2) t.φ z) (hw : Fee (m+1) t.L z)
    (hb : Fee m b z) : Fee m (t.growth p b) z :=
  (hp.right.potential hφ.section_j2 hb).add (hw.durDeriv.smul hb)

end Fee

/-!
## Rapid decay at tube launch

We use `Tube.flux_deriv`, the differentiation identity along a good
tube, to gain decay by a bootstrap over tester amplitudes of limited
cost.

Write `J(s, a)` for the pairing of the distribution with the tester/amplitude
`a` in slice `s`, modulated along the phase at large frequency `N`. Suppose
by induction we're bounding `J` by `N R`. The improvement step goes to
`R`, at the cost of asking for two more derivatives on the amplitude. To
prove the improvement, suppose there's a counterexample, and take a
sufficiently slowly infinite rate `M`. Use a weight `W = exp(M(s-h))`.
Pick a near-maximizer: slice and amplitude with `W |J|` of size `X` (much
bigger than `R`), such that for any slice and admissible amplitude,
`W |J| ≲ X`.

We transport this near-maximizer's amplitude, **without** having to
solve matrix transport. We pair the distribution with the corrected
flux. This new pairing has size `NX/W` at the maximizing slice: the
correction term costs `O(NR)` by induction. At the terminal slice it
vanishes. The derivative is `O(NX/W)`:

* source term rapidly small by non-stationarity;
* error term `O(NR)` by induction;
* top-order growth term pairs with an amplitude still in the admissible
  class, so maximality applies.

Now we get the usual Gronwall contradiction by the fast rate of growth
of the weight.
-/

namespace Tube

variable {I : Type} [Fintype I]

/-! ### Gronwall weight -/

namespace Rate

def W (M h s : ℝ) := Real.exp (M*(s-h))

theorem pos (M h s) : 0 < W M h s := Real.exp_pos _

theorem backward {M h s X : ℝ} (hM : 0 < M) (hs : s ≤ h) (hX : 0 < X)
    {f : ℝ → ℂ} (hd : ∀ y ∈ Icc s h, DifferentiableAt ℝ f y)
    (hz : f h = 0)
    (hb : ∀ y ∈ Icc s h, W M h y * ‖deriv f y‖ ≤ X) :
    W M h s * ‖f s‖ ≤ X/M := by
  let u (y : ℝ) := Real.exp (-(M*(y-h)))
  let B (y : ℝ) := X/M * (u s - u y)
  have dB (y : ℝ) : HasDerivAt B (X*u y) y := by
    have du : HasDerivAt u (u y * (-(M * 1))) y :=
      (((hasDerivAt_id' y).sub_const h).const_mul M).neg.exp
    convert! (du.const_sub (u s)).const_mul (X/M) using 1
    field_simp
  have eu y : W M h y * u y = 1 := by
    simp only [W, u, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have H : ‖f h - f s‖ ≤ B h := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := h)
      (f := fun y => f y - f s) (f' := deriv f)
      (fun y hy => ((hd y hy).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun y hy => (((hd y (Ico_subset_Icc_self hy)).hasDerivAt).sub_const _).hasDerivWithinAt)
      (by simp [B]) dB (fun y hy => ?_) (right_mem_Icc.mpr hs)
    apply le_of_mul_le_mul_left _ (pos M h y)
    rw [mul_left_comm _ X, eu, mul_one]
    exact hb y (Ico_subset_Icc_self hy)
  rw [hz, zero_sub, norm_neg] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
    (div_pos hX hM).le)
  apply (mul_le_mul_of_nonneg_left H' (pos M h s).le).trans
  rw [mul_left_comm, eu, mul_one]

variable {M h s X : Hy ℝ}

theorem gronwall (hm : Ev (0 < M)) (hi : 1 ≺ M)
    (hs : Ev (s ∈ Icc 0 h)) (hx : Ev (0 < X))
    {f : Hy (ℝ → ℂ)} (hz : Ev (f h = 0))
    (hb : ∀ y : Hy ℝ, Ev (y ∈ Icc 0 h) →
      Ev (DifferentiableAt ℝ f y) ∧ W M h y * ‖deriv f y‖ ≲ X) :
    W M h s * ‖f s‖ ≺ X := by
  have hd : Ev (∀ y ∈ Icc 0 h, DifferentiableAt ℝ f y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (hb y hy).1
  obtain ⟨C, hC, b⟩ := uniformizeBound (· ∈ Icc 0 h)
    (fun y => W M h y * ‖deriv f y‖) (fun _ => X) fun y hy => (hb y hy).2
  have g : Ev (W M h s * ‖f s‖ ≤ (C*X)/M) := by
    filter_upwards [hm, hs, hx, hz, hd, b] with _ hm hs hx hz hd b
    have sub := Icc_subset_Icc_left (b := h) hs.1
    rw [abs_of_pos hx] at b
    exact backward hm hs.2 (mul_pos hC hx) (fun y h => hd y (sub h)) hz
      (fun y h => le_of_abs_le (b y (sub h)))
  ugrow [g, hi, hx, show Ev (0 < W M h s) from .of_forall (pos ..)]

theorem limited (hm : Ev (0 < M)) (hs : Ev (s ∈ Icc 0 h)) : W M h s ≲ 1 := by
  apply Bound.of_le (.of_forall (pos ..).le)
  filter_upwards [hm, hs] with _ hm hs
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hs.2))

theorem slow {Cg : ℝ} (hh : Ev (h ≤ Cg)) (hs : Ev (s ∈ Icc 0 h)) {R : Hy ℝ}
    (hr : R ≺ X) :
    ∃ M : Hy ℝ, Ev (0 < M) ∧ 1 ≺ M ∧ R ≺ W M h s * X := by
  have f (n : ℕ) : Ev (|(n+1 : ℝ)*R| < |W (n+1) h s * X|) := by
    have w : Ev (Real.exp ((n+1)*(-Cg)) ≤ W (n+1) h s) := by
      filter_upwards [hh, hs] with _ hh hs
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith only [hh, hs.1]) (by positivity))
    apply StrictBound.lt
    ugrow [w, hr, Real.exp_pos ((n+1)*(-Cg))]
  obtain ⟨n, hn, g⟩ := overspill (fun n => |(n+1 : ℝ)*R| < |W (n+1) h s * X|) f
  have i : 1 ≺ Nat.cast n + 1 := by
    intro hi
    obtain ⟨C, b⟩ := bound_one_iff.mp hi
    obtain ⟨k, hk⟩ := exists_nat_gt C
    obtain ⟨_, hk', b⟩ := ((hn.ev (eventually_ge_atTop k)).and b).exists_point
    linarith only [le_of_abs_le b, hk, Nat.cast_le (α := ℝ) |>.mpr hk']
  exact ⟨Nat.cast n + 1, .of_forall (by intro; positivity), i, by ugrow [g, i]⟩

end Rate

/-! ### Maximization over amplitudes -/

theorem maximal {α : Type} (P : Hy (α → Prop)) (f : Hy (α → ℝ)) (R : Hy ℝ)
    (hne : Ev (∃ x, P x)) (hb : ∀ x : Hy α, Ev (P x) → f x ≲ R) :
    ∃ x : Hy α, Ev (P x) ∧ ∀ y : Hy α, Ev (P y) → f y ≲ f x := by
  obtain ⟨C, _, b⟩ := uniformizeBound P f (fun _ => R) hb
  have e : Ev (∃ x, P x ∧ ∀ y, P y → |f y| ≤ 2 * |f x|) := by
    filter_upwards [hne, b] with i h b
    obtain ⟨a, ha⟩ := h
    let S := (fun y => |f y|) '' {y | P y}
    have ne : S.Nonempty := ⟨_, a, ha, rfl⟩
    have bd : BddAbove S := ⟨C * |R|, by rintro _ ⟨y, hy, rfl⟩; exact b y hy⟩
    have hh y (hy : P y) : |f y| ≤ sSup S := le_csSup bd ⟨y, hy, rfl⟩
    rcases le_or_gt (sSup S) 0 with h|h
    · exact ⟨a, ha, fun y hy => (hh y hy).trans (h.trans (by positivity))⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_lt_csSup ne (half_lt_self h)
    exact ⟨x, hx, fun y hy => (hh y hy).trans (by linarith only [hx'])⟩
  obtain ⟨x, hx⟩ := ev_exists.mp e
  exact ⟨x, hx.left, fun y hy => .of_at 2 (hy.mp (hx.mono fun h => h.2 y))⟩

def UnitProbe (k : ℕ) (D : Set (V 4)) (a : Field I) : Prop :=
  Test D a ∧ ∀ x, jnorm k a x ≤ 1

section

variable {k : ℕ} {a : Hy (Field I)} {D : Hy (Set (V 4))}

theorem of_unit (h : Ev (UnitProbe k D a)) : Probe k D a :=
  ⟨h.mono And.left, fun x _ =>
    ⟨h.mono fun h => h.1.cd.contDiffAt,
      .of_le (.of_forall (jnorm_nonneg ..)) (h.mono fun h => h.2 x)⟩⟩

theorem to_unit (h : Probe k D a) :
    ∃ c : ℝ, 0 < c ∧ Ev (UnitProbe k D (c • a)) := by
  obtain ⟨C, hC, b⟩ := uniformizeBound (fun _ => True) (jnorm k a) (fun _ => 1)
    fun x _ => (h.fee x).bound
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  filter_upwards [h.test, b] with _ ha b
  refine ⟨ha.smul _, fun x => ?_⟩
  rw [jnorm_const_smul _ ((ha.cd.of_le (finite_le k)).contDiffAt),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC]
  exact le_of_abs_le (by simpa only [abs_one] using (b x trivial))

end

theorem probe_max {k : ℕ} (D : Hy (ℝ → Set (V 4))) (S : Hy (Set ℝ)) (hs : Ev S.Nonempty)
    (f : Hy (ℝ → Field I → ℝ)) (R : Hy ℝ)
    (hb : ∀ (s : Hy ℝ), Ev (s ∈ S) → ∀ (a : Hy (Field I)), Probe k (D s) a → f s a ≲ R)
    (hg : Ev (∀ s ∈ S, ∀ a, Test (D s) a → ∀ c : ℝ, 0 < c → f s (c • a) = c * f s a)) :
    ∃ (s : Hy ℝ) (a : Hy (Field I)), Ev (s ∈ S) ∧ Probe k (D s) a ∧
      ∀ (r : Hy ℝ), Ev (r ∈ S) → ∀ (u : Hy (Field I)), Probe k (D r) u → f r u ≲ f s a := by
  obtain ⟨x, hx, b⟩ := maximal (α := ℝ × Field I)
    (fun x => x.1 ∈ S ∧ UnitProbe k (D x.1) x.2) (fun x => f x.1 x.2) R
    (hs.mono fun ⟨s, h⟩ => ⟨(s, 0), h, .zero,
      fun _ => jnorm_zero_fun.le.trans zero_le_one⟩)
    (fun x hx => hb _ hx.left _ (of_unit hx.right))
  refine ⟨_, _, hx.left, of_unit hx.right, fun r hr u hu => ?_⟩
  obtain ⟨c, hc, h⟩ := to_unit hu
  have g : Ev (f r (c • u) = c * f r u) := by
    filter_upwards [hg, hr, hu.test] with _ hg hr hu using hg r hr u hu c hc
  ugrow [g, hc, b (r, c • u) (hr.and h)]

/-! ### Tube argument -/

structure Run (I : Type) [Fintype I] where
  m : ℕ
  d : ℕ
  C : ℝ
  Cg : ℝ
  U : Set (V 4)
  K : Set (V 4)
  T : Set (V 4)
  t : Hy Tube
  path : Hy Trace
  p : Hy (Coeff I)
  w : Hy (Functional I)
  start : Hy (V 4 → ℝ)
  N : Hy ℝ
  cost : 0 < Cg
  good : Ev (t.Good m Cg U K T path p start)
  coef : Tame m K p
  crude : Ev (Crude d C K w)
  terminal : Ev (∀ a, Test (K ∩ T) a → w a = 0)
  eqn : Ev (VolumeSource m C K (source p w) ∨ ArcSource m C K (source p w) path)
  freq : Ev (1 ≤ N)

namespace Run

variable (r : Run I) {s : Hy ℝ} {a : Hy (Field I)} {k : ℕ}

abbrev time : Hy (Set ℝ) := Icc 0 r.t.h
abbrev D : Hy (ℝ → Set (V 4)) := r.t.slice
abbrev J : Hy (ℝ → Field I → ℂ) := r.t.pairing r.w r.N

/-- Estimate for all amplitudes in a probe class. -/
def Cost (k : ℕ) (X : Hy ℝ) : Prop :=
  ∀ (s : Hy ℝ), Ev (s ∈ r.time) → ∀ (a : Hy (Field I)), Probe k (r.D s) a → ‖r.J s a‖ ≲ X

theorem compact : IsCompact r.K := ev_const.mp (r.crude.mono Crude.compact)

theorem pos : Ev (0 < r.N) := r.freq.mono (lt_of_lt_of_le zero_lt_one)

theorem initial : Ev (0 ∈ r.time) :=
  r.good.mono fun h => left_mem_Icc.mpr h.pos.le

theorem bound_time : Ev (r.t.h ≤ r.Cg) := r.good.mono Good.duration

theorem time_mem (hs : Ev (s ∈ r.time)) : Ev (s ∈ r.t.S) :=
  (r.good.and hs).mono fun ⟨h, x⟩ => h.interval x

theorem work (s : Hy ℝ) : Ev (r.D s ⊆ r.K) := r.good.mono fun h => h.slice_subset s

theorem phase (s : Hy ℝ) : Tame r.m (r.D s) (sectionAt s r.t.φ) :=
  tame_iff.mpr fun _ hx => (fee_paid (r.good.mono Good.phase) hx).slice

theorem crude_cost (hd : r.d ≤ k) (hk : r.d ≤ r.m) : r.Cost k (r.N ^ r.d) :=
  fun s _ _ ha => crude_twist r.crude (r.work s) r.freq (ha.mono hd) ((r.phase s).mono hk)

theorem source_bound (hk : k+1 ≤ r.m) (hs : Ev (s ∈ r.time)) (ha : Probe k (r.D s) a) :
    ‖r.t.pairing (source r.p r.w) r.N s a‖ ≲ (r.N^k)⁻¹ := by
  unfold pairing
  rcases ev_or.mp r.eqn with h|h
  · refine volume_decay r.compact (r.work s) h (Nat.le_of_succ_le hk)
      ((r.phase s).mono hk) (fun x hx => ?_) ha r.freq
    have g : Ev (r.Cg⁻¹ ≤ ‖grad (sectionAt s r.t.φ) x‖) :=
      (r.good.and hx).mono fun ⟨h, hx⟩ => h.nonstationary (s, x) hx
    ugrow [g, r.cost]
  · exact arc_decay r.cost (r.work s) h hk ((r.phase s).mono hk)
      ((r.good.and (r.time_mem hs)).mono fun ⟨h, x⟩ => h.transverse s x) ha r.freq

/-! ### Transport of limited costs -/

structure Pack (k : ℕ) (b : Hy (ℝ × V 4 → I → ℂ)) : Prop where
  profile : Ev (r.t.Profile b)
  tame : Tame k r.t.D b

variable {b : Hy (ℝ × V 4 → I → ℂ)}

theorem slice (hs : Ev (s ∈ r.time)) (hb : r.Pack k b) : Probe k (r.D s) (sectionAt s b) := by
  refine ⟨?_, fun _ hx => (hb.tame.at_fee hx).slice⟩
  filter_upwards [r.time_mem hs, r.work s, hb.profile] with _ hs h hb
  exact hb.test hs r.compact h

theorem coef_fee {z : Hy (ℝ × V 4)} (hk : k ≤ r.m) (hz : Ev (z ∈ r.t.D)) :
    Fee k r.p z.2 :=
  (r.coef.mono hk).at_fee ((r.good.and hz).mono fun ⟨h, z⟩ => (h.subset z).2)

theorem correction (hk : k ≤ r.m) (hb : r.Pack (k+1) b) :
    r.Pack k (fluxCorrection r.p b) := by
  have h : Tame k r.t.D (fluxCorrection r.p b) :=
    tame_iff.mpr fun _ hz => (r.coef_fee hk hz).correction (hb.tame.at_fee hz)
  exact ⟨(hb.profile.and h.cd).mono fun ⟨p, c⟩ => p.correction c, h⟩

theorem err (hk : k+1 ≤ r.m) (hb : r.Pack (k+2) b) :
    r.Pack k (error r.p b) := by
  have h : Tame k r.t.D (error r.p b) :=
    tame_iff.mpr fun _ hz => (r.coef_fee hk hz).error (hb.tame.at_fee hz)
  exact ⟨(hb.profile.and h.cd).mono fun ⟨p, c⟩ => p.error c, h⟩

theorem grow (hk : k+2 ≤ r.m) (hb : r.Pack k b) :
    r.Pack k (r.t.growth r.p b) := by
  have h : Tame k r.t.D (r.t.growth r.p b) := by
    refine tame_iff.mpr fun z hz => ?_
    exact (r.coef_fee (by omega : k ≤ r.m) hz).growth
      ((fee_paid (r.good.mono Good.phase) hz).mono hk)
      ((fee_paid (r.good.mono Good.weight) hz).mono (by omega)) (hb.tame.at_fee hz)
  exact ⟨(hb.profile.and h.cd).mono fun ⟨p, c⟩ => p.growth c, h⟩

theorem lift_tame (hk : k ≤ r.m) (hs : Ev (s ∈ r.time)) (ha : Probe k (r.D s) a) :
    Tame k r.t.D (r.t.lift s a) := by
  refine tame_iff.mpr fun z hz => ?_
  have y := (fee_paid (r.good.mono Good.Y) hz).mono hk
  have sy : Ev ((s, r.t.Y z) ∈ r.t.S ×ˢ r.t.O) := by
    filter_upwards [r.good, r.time_mem hs, hz] with _ h hs hz
    exact ⟨hs, (h.to_chart _ hz).1⟩
  let x : Hy (ℝ × V 4 → V 4) := fun z => r.t.F (s, r.t.Y z)
  have hx : Fee k x z := ((fee_paid (r.good.mono Good.F) sy).mono hk).slice.comp y
  have sx : Ev ((s, x z) ∈ r.t.D) :=
    (r.good.and sy).mono fun ⟨h, j⟩ => (h.from_chart _ j).1
  have w : Fee k (fun z => r.t.L (s, x z)) z :=
    ((fee_paid (r.good.mono Good.weight) sx).mono hk).slice.comp hx
  have nw : Ev (r.Cg⁻¹ ≤ |r.t.L (s, x z)|) :=
    (r.good.and sx).mono fun ⟨h, j⟩ => h.elliptic_weight _ j
  exact ((w.inv (by ugrow [nw, r.cost])).smul ((ha.fee (x z)).comp hx)).congr
    ((r.good.and hz).mono fun ⟨h, hz⟩ => lift_eq h s a hz)

/-- Flux and derivative decompositions; note that the growth probe can still
use order `k+2`, the same order as for the input probe. -/
theorem evolve (hk : k+4 ≤ r.m) (hs : Ev (s ∈ r.time)) (ha : Probe (k+2) (r.D s) a) :
    ∃ f : Hy (ℝ → ℂ),
      Ev (f r.t.h = 0) ∧
      (∃ c : Hy (Field I), Probe k (r.D s) c ∧ Ev (f s = r.J s c - osc r.N * r.J s a)) ∧
      ∀ y : Hy ℝ, Ev (y ∈ r.time) →
        ∃ b g e : Hy (Field I), Probe (k+2) (r.D y) b ∧ Probe (k+2) (r.D y) g ∧
          Probe k (r.D y) e ∧
          Ev (HasDerivAt f
            (r.t.pairing (source r.p r.w) r.N y b - osc r.N * r.J y g - r.J y e) y) := by
  let b : Hy (ℝ × V 4 → I → ℂ) := r.t.lift s a
  have ld : Ev (r.t.Profile b ∧
      (∀ z ∈ r.t.D, fderiv ℝ b z (r.t.drift r.p z) = 0) ∧
      sectionAt s (r.t.weighted b) = a) := by
    filter_upwards [r.good, r.time_mem hs, ha.test] with _ h hs ha
    exact lift_data h r.cost hs ha
  have pb : r.Pack (k+2) b := ⟨ld.left, r.lift_tame (by omega) hs ha⟩
  have pc := r.correction (by omega : k+1 ≤ r.m) pb
  have pe := r.err (by omega) pb
  have pg := r.grow hk pb
  refine ⟨fun y => r.w (sectionAt y (r.t.flux r.p b r.N)), ?_,
    ⟨_, (r.slice hs pc).mono k.le_succ, ?_⟩,
    fun y hy => ⟨_, _, _, r.slice hy pb, r.slice hy pg, r.slice hy pe, ?_⟩⟩
  · filter_upwards [r.good, r.terminal, pb.profile, pc.profile] with _ h ht hb hc
    apply ht
    have sub := h.slice_subset r.t.h
    exact ((hb.flux h hc r.N).test (h.interval (right_mem_Icc.mpr h.pos.le))
      r.compact sub).mono (subset_inter sub h.terminal)
  · filter_upwards [r.good, r.crude, r.time_mem hs, ld, pc.profile] with _ h hw hs hb hc
    rw [flux_pair h hb.1 hc hw _ hs, hb.2.2]
  · filter_upwards [r.good, r.crude, r.coef.cd, r.time_mem hy,
      ld, pc.profile, pe.profile, pg.profile]
      with _ h hw hp hy hb hc he hg
    exact flux_deriv h hp hb.1 hb.2.1 hc hg he hw _ hy

/-! ### Improvement step -/

open Rate

theorem weight_homogeneous (L : Hy (ℝ → ℝ)) :
    Ev (∀ s ∈ r.time, ∀ a, Test (r.D s) a → ∀ c : ℝ, 0 < c →
      L s * ‖r.J s (c • a)‖ = c * (L s * ‖r.J s a‖)) := by
  filter_upwards [r.good, r.crude] with _ h hw
  intro s _ a ha c hc
  have t := (ha.twist r.N (h.phase_cd s)).mono (h.slice_subset s)
  have e : twist r.N (sectionAt s r.t.φ) (c • a) = c • twist r.N (sectionAt s r.t.φ) a :=
    funext fun x => smul_comm (cis r.N (r.t.φ (s, x))) c (a x)
  rw [J, pairing, e, hw.linear.real_smul t, norm_smul, Real.norm_of_nonneg hc.le, mul_left_comm]
  rfl

theorem sub_bound {L S : Hy ℝ} {x y : Hy ℂ}
    (hL : Ev (0 < L)) (hx : L * ‖x‖ ≲ S) (hy : L * ‖y‖ ≲ S) : L * ‖x - y‖ ≲ S :=
  .trans (.of_le
    (hL.mono fun h => mul_nonneg h.le (norm_nonneg _))
    (hL.mono fun h => (mul_le_mul_of_nonneg_left (norm_sub_le x y) h.le).trans_eq
      (mul_add ..))) (hx.add hy)

theorem weighted_bound (hk : k+4 ≤ r.m)
    {M R X : Hy ℝ} (hm : Ev (0 < M)) (hi : 1 ≺ M) (hX : Ev (0 < X)) (hr : R ≺ X)
    (h : r.Cost k (r.N * R))
    (hsr : (r.N^k)⁻¹ ≲ r.N * R)
    (maximality : ∀ (y : Hy ℝ), Ev (y ∈ r.time) → ∀ a : Hy (Field I),
      Probe (k+2) (r.D y) a → W M r.t.h y * ‖r.J y a‖ ≲ X)
    (hs : Ev (s ∈ r.time)) (ha : Probe (k+2) (r.D s) a) :
    W M r.t.h s * ‖r.J s a‖ ≺ X := by
  obtain ⟨f, hz, ⟨c, hc, hf⟩, hd⟩ := r.evolve hk hs ha
  -- The flux and its derivative have natural weighted scale NX.
  have gr : W M r.t.h s * ‖f s‖ ≺ r.N * X := by
    apply gronwall hm hi hs ((r.pos.and hX).mono fun h => mul_pos h.1 h.2) hz
    intro y hy
    obtain ⟨b, g, e, hb, hg, he, d⟩ := hd y hy
    have p : Ev (0 < W M r.t.h y) := .of_forall (Rate.pos ..)
    have lower {z : Hy ℂ} (hz : ‖z‖ ≲ r.N * R) : W M r.t.h y * ‖z‖ ≲ r.N * X := by
      ugrow [hz, hr, Rate.limited hm hy]
    refine ⟨d.mono HasDerivAt.differentiableAt, ?_⟩
    have ineq : W M r.t.h y * ‖osc r.N * r.J y g‖ ≲ r.N * X := by
      simp only [norm_mul, norm_osc]
      ugrow [maximality y hy g hg]
    have src := (r.source_bound (by omega) hy (hb.mono (show k ≤ _ by omega))).trans hsr
    exact .trans (.of_ev_eq (d.mono fun d =>
      congrArg (fun z => W M r.t.h y * ‖z‖) d.deriv))
      (sub_bound p (sub_bound p (lower src) ineq) (lower (h y hy e he)))
  have err : W M r.t.h s * ‖r.J s c‖ ≺ r.N * X := by
    ugrow [h s hs c hc, hr, Rate.limited hm hs, r.pos]
  have v : Ev (r.N * (W M r.t.h s * ‖r.J s a‖) ≤
      W M r.t.h s * ‖r.J s c‖ + W M r.t.h s * ‖f s‖) := by
    filter_upwards [hf, r.pos] with _ hf hN
    have h₁ := norm_sub_le (r.J s c) (f s)
    rw [show r.J s c - f s = osc r.N * r.J s a by rw [hf, sub_sub_cancel],
      norm_mul, norm_osc, abs_of_pos hN] at h₁
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ (Rate.pos ..).le
  ugrow [v, err.add gr, r.pos, show Ev (0 < W M r.t.h s) from .of_forall (Rate.pos ..)]

theorem improve (hk : k+4 ≤ r.m)
    {R : Hy ℝ} (h : r.Cost k (r.N * R)) (hsr : (r.N^k)⁻¹ ≲ r.N * R) :
    r.Cost (k+2) R := by
  intro y hy b hb
  by_contra hr
  obtain ⟨M, hm, hi, slow⟩ := Rate.slow r.bound_time hy hr
  obtain ⟨s, a, hs, ha, mx⟩ := probe_max (k := k+2) r.D r.time
    (r.initial.mono fun h => ⟨_, h⟩)
    (fun s a => W M r.t.h s * ‖r.J s a‖) (r.N * R)
    (by
      intro s hs a ha
      simpa only [one_mul] using
        (Rate.limited hm hs).mul (h s hs a (ha.mono (by omega))))
    (r.weight_homogeneous (W M r.t.h))
  have gap := slow.trans_bound (mx y hy b hb)
  have pos : Ev (0 < W M r.t.h s * ‖r.J s a‖) :=
    gap.nz.mono fun h => lt_of_le_of_ne (mul_nonneg (Rate.pos ..).le (norm_nonneg _)) (Ne.symm h)
  exact r.weighted_bound hk hm hi pos gap h hsr mx hs ha .rfl

/-! ### Iteration -/

theorem iterate (j : ℕ) (hj : r.d + 2*j + 2 ≤ r.m) :
    r.Cost (r.d + 2*j) (r.N^r.d / r.N^j) := by
  induction j with
  | zero =>
    simp only [pow_zero, div_one, mul_zero, add_zero]
    exact r.crude_cost le_rfl (by omega)
  | succ j ih =>
    have e : Ev (r.N^r.d / r.N^j = r.N * (r.N^r.d / r.N^(j+1))) := by
      filter_upwards [r.pos] with _ hn
      rw [pow_succ]
      field_simp
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine r.improve (by omega)
      (fun s hs a ha => (ih (by omega) s hs a ha).trans (.of_ev_eq e))
      (.trans (.of_le ?_ ?_) (.of_ev_eq e))
    · filter_upwards [r.pos] with _ hn; positivity
    · filter_upwards [r.freq, r.pos] with _ hf hn
      rw [← one_div]
      exact one_div_le_one_div_of_le (pow_pos hn j)
        (pow_le_pow_right₀ hf (by omega)) |>.trans
          (div_le_div_of_nonneg_right (one_le_pow₀ hf) (pow_pos hn j).le)

theorem launch (k : ℕ) (hk : r.d + 2*(r.d+k) + 2 ≤ r.m)
    (ha : Probe (r.d + 2*(r.d+k)) r.U a) :
    ‖r.w (twist r.N r.start a)‖ ≲ (r.N^k)⁻¹ := by
  have j := r.iterate (r.d+k) hk 0 r.initial a (ha.widen (r.good.mono Good.entry))
  apply j.congr
  · filter_upwards [r.good, ha.test] with _ h ha
    unfold J pairing
    refine congrArg (fun f => ‖r.w f‖) (funext fun x => ?_)
    unfold twist
    by_cases hx : x ∈ r.U
    · rw [h.launch hx]
    · rw [ha.off hx, smul_zero, smul_zero]
  · filter_upwards [r.pos] with _ hn
    rw [pow_add]
    field_simp

end Run

/-- Rapid decay of the localized pairing in a direction admitting an
optical tube, if there are sufficiently many derivatives in reserve. -/
public theorem rapid
    {k m d : ℕ} {C Cg : ℝ} {U K T : Set (V 4)}
    {path : Hy Trace} {p : Hy (Coeff I)} {w : Hy (Functional I)}
    {start : Hy (V 4 → ℝ)} {a : Hy (Field I)} {N : Hy ℝ}
    (hk : d + 2*(d+k) + 2 ≤ m)
    (hc : 0 < Cg)
    (ht : Ev (∃ t : Tube, t.Good m Cg U K T path p start))
    (hp : Tame m K p)
    (hw : Ev (Crude d C K w))
    (hz : Ev (∀ a, Test (K ∩ T) a → w a = 0))
    (src : Ev (VolumeSource m C K (source p w) ∨ ArcSource m C K (source p w) path))
    (hN : Ev (1 ≤ N))
    (ha : Probe (d + 2*(d+k)) U a) :
    ‖w (twist N start a)‖ ≲ (N^k)⁻¹ := by
  obtain ⟨t, h⟩ := ev_exists.mp ht
  exact Run.launch ⟨m, d, C, Cg, U, K, T, t, path, p, w, start, N, hc, h, hp, hw, hz, src, hN⟩
    k hk ha

end Tube

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
