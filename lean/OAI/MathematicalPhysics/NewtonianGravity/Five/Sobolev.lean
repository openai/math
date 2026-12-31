module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Wave
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Lp.SmoothApprox

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-!
## Exponentiating via a bounded resolvent

Construct the unitary group with generator `-i B⁻¹`, given an injective bounded selfadjoint
`B`, using only the continuous functional calculus. We apply this with `B` the resolvent
at a point below the spectrum of a Hamiltonian. We also prove stability (norm convergence
of resolvents ⇒ strong convergence of groups). Then we construct resolvents directly
by inverting the shifted Hamiltonian quadratic form on the form domain.

### Main results

* `formGraph_isResolvent`: representation theorem for form sums
* `IsResolvent.selfAdjointGraph`, `IsResolvent.isEvolution`: selfadjointness,
  existence of the Schrödinger evolution
* `IsEvolution.unique`: uniqueness of the evolution
* `tendsto_propagator_formGraph`: strong convergence from norm convergence on the form side

### Method

Write `B = (A + L)⁻¹`, where `L` is a real shift. We construct `W(t) = B exp(-itB⁻¹)` first,
by *continuous* functional calculus. On the dense range of `B`, the map
`B v ↦ W(t) v` is isometric; we extend it by continuity to the desired unitary.
This suffices for the evolution existence, differentiability on the operator domain,
and strong convergence, without needing measurable functional calculus or general
unbounded-operator theory.
-/

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A densely defined selfadjoint operator (specified by its graph). The iff says that
the graph is its own adjoint graph. In particular, it is linear and closed; and thanks to
density, single-valued. -/
structure SelfAdjointGraph (A : H → H → Prop) : Prop where
  dense : Dense {x | ∃ y, A x y}
  iff_adjoint (x y : H) : A x y ↔ (∀ u v, A u v → ⟪v, x⟫_ℂ = ⟪u, y⟫_ℂ)

/-- Schrödinger evolution `U(t) = exp(-itA/h)`. -/
structure IsEvolution (A : H → H → Prop) (h : ℝ) (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop where
  zero (x : H) : U 0 x = x
  add (s t : ℝ) (x : H) : U (s + t) x = U s (U t x)
  continuous (x : H) : Continuous (fun t => U t x)
  comm {x y : H} : A x y → ∀ t, A (U t x) (U t y)
  equation {x y : H} : A x y → ∀ t, HasDerivAt (fun s => U s x) ((-Complex.I / h) • U t y) t

/-- Candidate for the evolution with `IsEvolution A h` (classical choice). -/
@[expose] def propagator (A : H → H → Prop) (h : ℝ) : ℝ → H ≃ₗᵢ[ℂ] H :=
  Classical.epsilon (IsEvolution A h)

end

namespace InverseGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def wave (t : ℝ) (z : ℂ) : ℂ :=
  z.re * Complex.exp ((t * -z.re⁻¹ : ℝ) * Complex.I)

private lemma continuous_wave : Continuous (fun p : ℝ × ℂ => wave p.1 p.2) := by
  unfold wave
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2.re = 0
  · dsimp only [ContinuousAt]
    rw [hp, Complex.ofReal_zero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa only [Function.comp_apply, hp, norm_zero] using
      ((Complex.continuous_re.comp continuous_snd).norm.tendsto p)
  · fun_prop (disch := exact hp)

private lemma wave_zero (z : ℂ) : wave 0 z = z.re := by
  rw [wave, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

private lemma wave_neg (t : ℝ) (z : ℂ) : conj (wave t z) = wave (-t) z := by
  rw [wave, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, wave, neg_mul, Complex.ofReal_neg, neg_mul]

private lemma wave_mul (s t : ℝ) (z : ℂ) : wave s z * wave t z = z.re * wave (s + t) z := by
  unfold wave
  rw [mul_mul_mul_comm, ← Complex.exp_add, add_mul, Complex.ofReal_add, add_mul, mul_assoc]

private lemma deriv_wave (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => z.re * wave s z) (-Complex.I * wave t z) t := by
  have h := (((((hasDerivAt_id' t).mul_const (-z.re⁻¹)).ofReal_comp.mul_const Complex.I).cexp
    ).const_mul (z.re : ℂ)).const_mul (z.re : ℂ)
  refine h.congr_deriv ?_
  rw [wave, one_mul, Complex.ofReal_neg, Complex.ofReal_inv]
  generalize Complex.exp _ = w
  linear_combination -Complex.I * w * mul_inv_mul_cancel (z.re : ℂ)

-- Lift a derivative through a separating family of bounded operators. The proposed derivative
-- has to be continuous, and known to be the derivative after composing with the operators.
private lemma deriv_of_separating {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : ι → E →L[ℝ] F) (sep : ∀ u v, (∀ i, g i u = g i v) → u = v)
    (f f' : ℝ → E) (hf' : Continuous f')
    (h : ∀ i s, HasDerivAt (fun t => g i (f t)) (g i (f' s)) s) (t : ℝ) :
    HasDerivAt f (f' t) t := by
  have hInt (s : ℝ) : (∫ r in (0:ℝ)..s, f' r) = f s - f 0 := by
    refine sep _ _ fun i => ?_
    rw [map_sub, ← (g i).intervalIntegral_comp_comm (hf'.intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h i r)
      (((g i).continuous.comp hf').intervalIntegrable _ _)
  have d := intervalIntegral.integral_hasDerivAt_right (hf'.intervalIntegrable 0 t)
    (hf'.stronglyMeasurableAtFilter _ _) (hf'.continuousAt)
  simpa only [hInt, sub_add_cancel] using d.add_const (f 0)

/-- Differentiate in C(K) if the predicted derivative is continuous and the
derivative can be checked pointwise. -/
public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Five.hasDerivAt_of_eval {K : Type*}
    [TopologicalSpace K] [CompactSpace K]
    {g g' : ℝ → C(K, ℂ)} (hg : Continuous g')
    (h : ∀ t k, HasDerivAt (fun t => g t k) (g' t k) t) (t : ℝ) :
    HasDerivAt g (g' t) t :=
  deriv_of_separating (ContinuousMap.evalCLM ℝ) (fun _ _ => ContinuousMap.ext)
    _ _ hg (fun k t => h t k) t

section CFC
variable {A : Type*} [CStarAlgebra A]

private def W (b : A) (t : ℝ) : A := cfc (wave t) b

private lemma continuous_wave_right (t : ℝ) : Continuous (wave t) :=
  continuous_wave.comp (continuous_const.prodMk continuous_id)

private lemma star_W (b : A) (t : ℝ) : star (W b t) = W b (-t) := by
  rw [W, ← cfc_star]
  exact cfc_congr fun z _ => wave_neg t z

variable {b : A} (hb : IsSelfAdjoint b)
include hb

private lemma W_zero : W b 0 = b :=
  (cfc_congr (g := id) fun z hz =>
    (wave_zero z).trans (hb.mem_spectrum_eq_re hz).symm).trans
      (cfc_id ℂ b hb.isStarNormal)

private lemma W_mul (s t : ℝ) : W b s * W b t = b * W b (s + t) := by
  nth_rw 3 [← W_zero hb]
  unfold W
  rw [← cfc_mul _ _ _ (continuous_wave_right _).continuousOn
        (continuous_wave_right _).continuousOn,
      ← cfc_mul _ _ _ (continuous_wave_right _).continuousOn
        (continuous_wave_right _).continuousOn]
  refine cfc_congr fun z _ => ?_
  rw [wave_zero, wave_mul]

private lemma W_regular :
    Continuous (W b) ∧
    ∀ t, HasDerivAt (fun s => b * W b s) ((-Complex.I) • W b t) t := by
  let f (s : ℝ) : C(spectrum ℂ b, ℂ) :=
    ⟨_, (continuous_wave_right s).comp continuous_subtype_val⟩
  have fc : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_wave.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have fd : ∀ t, HasDerivAt (fun s => f 0 * f s) ((-Complex.I) • f t) t := by
    refine hasDerivAt_of_eval (fc.const_smul (-Complex.I)) ?_
    intro t z
    change HasDerivAt (fun s => wave 0 z * wave s z) (-Complex.I * wave t z) t
    rw [wave_zero]
    exact deriv_wave z t
  let L := cfcL (R := ℂ) hb.isStarNormal
  have LW (s : ℝ) : L (f s) = W b s :=
    (cfc_apply _ _ hb.isStarNormal (continuous_wave_right s).continuousOn).symm
  refine ⟨(L.continuous.comp fc).congr LW, fun t => ?_⟩
  have LW' (s : ℝ) : L (f 0 * f s) = b * W b s := by
    rw [show L (f 0 * f s) = L (f 0) * L (f s) from
      map_mul (cfcHom hb.isStarNormal) _ _, LW, LW, W_zero hb]
  have d := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (fd t)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    LW', map_smul, LW] using d

omit hb in
private lemma continuousOn_W (t : ℝ) :
    ContinuousOn (fun a : A => W a t) {a | IsSelfAdjoint a} :=
  continuousOn_id.cfc_of_mem_nhdsSet (wave t) univ_mem (fun _ ha => ha.isStarNormal)
    (continuous_wave_right t).continuousOn
end CFC

open ContinuousLinearMap

/-- Unitary group for `B⁻¹` (assuming `B` is selfadjoint and injective). -/
private def group (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (W B t).toLinearMap.extendOfNorm B.toLinearMap

variable {B : H →L[ℂ] H} (hB : IsSelfAdjoint B)
include hB

private lemma norm_W (t : ℝ) (v : H) : ‖W B t v‖ = ‖B v‖ := by
  rw [apply_norm_eq_sqrt_inner_adjoint_right, apply_norm_eq_sqrt_inner_adjoint_right B,
    ← mul_def, ← star_eq_adjoint, star_W, W_mul hB, neg_add_cancel, W_zero hB, ← mul_def,
    ← star_eq_adjoint, hB.star_eq]

variable (hI : Function.Injective B)
include hI

private lemma denseRange : DenseRange B := by
  have h : B.range.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr <|
      (IsStarNormal.orthogonal_range hB.isStarNormal).trans (LinearMap.ker_eq_bot.mpr hI)
  intro v
  show v ∈ B.range.topologicalClosure
  rw [h]; exact Submodule.mem_top

private lemma group_B (t : ℝ) (v : H) : group B t (B v) = W B t v :=
  LinearMap.extendOfNorm_eq (denseRange hB hI) ⟨1, fun x =>
    le_of_eq ((norm_W hB t x).trans (one_mul _).symm)⟩ _

private lemma B_group (t : ℝ) (v : H) : B (group B t v) = W B t v := by
  refine (denseRange hB hI).induction_on v
    (isClosed_eq (B.continuous.comp (group B t).continuous) (W B t).continuous) fun x => ?_
  rw [group_B hB hI]
  have h := W_mul hB t 0
  rw [W_zero hB, add_zero] at h
  exact DFunLike.congr_fun h.symm x

private lemma comm (t : ℝ) (v : H) : group B t (B v) = B (group B t v) :=
  (group_B hB hI t v).trans (B_group hB hI t v).symm

private lemma norm_group (t : ℝ) (v : H) : ‖group B t v‖ = ‖v‖ :=
  (denseRange hB hI).induction_on v (isClosed_eq (group B t).continuous.norm continuous_norm)
    fun x => (congrArg _ (group_B hB hI t x)).trans (norm_W hB t x)

private lemma group_zero (v : H) : group B 0 v = v := by
  apply hI
  rw [B_group hB hI, W_zero hB]

private lemma group_add (s t : ℝ) (v : H) :
    group B (s + t) v = group B s (group B t v) := by
  apply hI
  apply hI
  rw [B_group hB hI, ← comm hB hI s, B_group hB hI t, B_group hB hI]
  exact DFunLike.congr_fun (W_mul hB s t).symm v

private lemma dist_group (t : ℝ) (v w : H) : dist (group B t v) (group B t w) = dist v w := by
  rw [dist_eq_norm, ← map_sub, norm_group hB hI, dist_eq_norm]

variable {ι : Type*} {l : Filter ι} {R : ι → H →L[ℂ] H} {t : ℝ} {s : ι → ℝ}

private lemma tendsto_group_aux
    (good : ∀ᶠ i in l, IsSelfAdjoint (R i) ∧ Function.Injective (R i))
    (hR : Tendsto R l (𝓝 B)) (hW : Tendsto (fun i => W (R i) (s i)) l (𝓝 (W B t))) (v : H) :
    Tendsto (fun i => group (R i) (s i) v) l (𝓝 (group B t v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x, hx⟩ := (denseRange hB hI).exists_dist_lt v (half_pos hε)
  have d1 : Tendsto (fun i => dist v (R i x)) l (𝓝 (dist v (B x))) :=
    tendsto_const_nhds.dist (((apply ℂ H x).continuous.tendsto _).comp hR)
  have d2 : Tendsto (fun i => dist (W (R i) (s i) x) (W B t x)) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (((apply ℂ H x).continuous.tendsto _).comp hW)
  have small : dist v (B x) + 0 + dist (B x) v < ε := by
    rw [add_zero, dist_comm (B x), ← add_halves ε]
    exact add_lt_add hx hx
  filter_upwards [good, ((d1.add d2).add_const (dist (B x) v)).eventually
    (gt_mem_nhds small)] with i hi hd
  refine lt_of_le_of_lt (dist_triangle4 _ (group (R i) (s i) (R i x))
    (group B t (B x)) _) ?_
  rw [dist_group hi.1 hi.2, dist_group hB hI, group_B hi.1 hi.2, group_B hB hI]
  exact hd

private lemma continuous_group (v : H) : Continuous (fun t => group B t v) :=
  continuous_iff_continuousAt.mpr fun t =>
    tendsto_group_aux hB hI (.of_forall fun _ => ⟨hB, hI⟩)
      tendsto_const_nhds (s := id) ((W_regular hB).1.tendsto t) v

private lemma tendsto_group
    (good : ∀ᶠ i in l, IsSelfAdjoint (R i) ∧ Function.Injective (R i))
    (hR : Tendsto R l (𝓝 B)) (t : ℝ) (v : H) :
    Tendsto (fun i => group (R i) t v) l (𝓝 (group B t v)) :=
  tendsto_group_aux hB hI good hR ((continuousOn_W t B hB).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hR, good.mono fun _ h => h.1⟩)) v

private lemma hasDerivAt_group (v : H) :
    ∀ t, HasDerivAt (fun s => group B s (B v)) (-Complex.I • group B t v) t := by
  refine deriv_of_separating (fun _ : Unit => B.restrictScalars ℝ)
    (fun _ _ h => hI (h ())) _ (fun s => -Complex.I • group B s v)
    ((continuous_group hB hI v).const_smul _) ?_
  intro _ t
  have h := ((apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    ((W_regular hB).2 t)
  simp_rw [group_B hB hI]
  rw [coe_restrictScalars', map_smul, B_group hB hI]
  exact h

end InverseGroup

public section

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H → H → Prop} {h : ℝ} {U V : ℝ → H ≃ₗᵢ[ℂ] H}

/-- Testing the evolution against an operator-domain vector. -/
lemma IsEvolution.deriv_inner (hU : IsEvolution A h U) {x y : H} (hxy : A x y)
    (v : H) (t : ℝ) :
    HasDerivAt (fun s => ⟪x, U s v⟫_ℂ) ((-Complex.I / h) * ⟪y, U t v⟫_ℂ) t := by
  have hi (s : ℝ) (w : H) : ⟪U (-s) w, v⟫_ℂ = ⟪w, U s v⟫_ℂ := by
    rw [← (U s).inner_map_map, ← hU.add, add_neg_cancel, hU.zero]
  have d := ((hU.equation hxy (-t)).scomp t (hasDerivAt_id' t).neg).inner ℂ (hasDerivAt_const t v)
  simpa only [Function.comp_def, hi, neg_smul, one_smul, inner_neg_left, inner_smul_left,
    map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, inner_zero_right,
    zero_add, neg_div, neg_mul] using d

/-- A graph symmetry intertwines any two evolutions. For domain vectors, differentiate
the pairing to see it's constant. Extend by density. -/
lemma IsEvolution.intertwine (hU : IsEvolution A h U) (hV : IsEvolution A h V)
    (hA : SelfAdjointGraph A) (P : H →L[ℂ] H) (hP : ∀ {x y}, A x y → A (P x) (P y))
    (t : ℝ) (x : H) : U t (P x) = P (V t x) := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨z, rfl⟩ := (U t).surjective v
  rw [LinearIsometryEquiv.inner_map_map]
  have hc : IsClosed {p : H × H | ⟪p.1, P p.2⟫_ℂ = ⟪U t p.1, P (V t p.2)⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine (closure_minimal ?_ hc (hA.dense.prod hA.dense (z, x)) :)
  rintro ⟨a, b⟩ ⟨⟨a', ha⟩, ⟨b', hb⟩⟩
  have d (s : ℝ) : HasDerivAt (fun r => ⟪U r a, P (V r b)⟫_ℂ) 0 s := by
    have he := (hA.iff_adjoint _ _).mp (hP (hV.comm hb s)) _ _ (hU.comm ha s)
    have db := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hV.equation hb s)
    rw [ContinuousLinearMap.coe_restrictScalars', map_smul] at db
    refine ((hU.equation ha s).inner ℂ db).congr_deriv ?_
    rw [Function.comp_apply, inner_smul_left, inner_smul_right, he, map_div₀, map_neg,
      Complex.conj_I, neg_neg, Complex.conj_ofReal, neg_div, neg_mul, neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) 0 t
  rw [hU.zero, hV.zero] at he
  exact he

lemma IsEvolution.unique (hU : IsEvolution A h U) (hV : IsEvolution A h V)
    (hA : SelfAdjointGraph A) : U = V := by
  funext t
  exact LinearIsometryEquiv.ext (hU.intertwine hV hA (.id ..) (fun h => h) t)

variable [CompleteSpace H]

/-- Resolvent at a real point `-L`. -/
structure IsResolvent (A : H → H → Prop) (L : ℝ) (B : H →L[ℂ] H) : Prop where
  selfadj : IsSelfAdjoint B
  inj : Function.Injective B
  graph (x y : H) : A x y ↔ x = B (y + (L : ℂ) • x)

namespace IsResolvent
open InverseGroup

variable {L : ℝ} {B : H →L[ℂ] H} (hB : IsResolvent A L B)
include hB

private lemma app (x : H) : A (B x) (x - (L : ℂ) • B x) := by
  rw [hB.graph, sub_add_cancel]

lemma selfAdjointGraph : SelfAdjointGraph A := by
  refine ⟨(denseRange hB.selfadj hB.inj).mono ?_, fun x y => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, hB.app u⟩
  have symm (v w : H) : ⟪B v, w⟫_ℂ = ⟪v, B w⟫_ℂ := hB.selfadj.isSymmetric v w
  rw [hB.graph]
  refine ⟨fun hxy u v huv => ?_, fun h => ext_inner_left ℂ fun u => ?_⟩
  · have h := symm (v + (L : ℂ) • u) (y + (L : ℂ) • x)
    rw [← (hB.graph _ _).mp huv, ← hxy, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    exact add_right_cancel h.symm
  · rw [← symm, inner_add_right, ← h _ _ (hB.app u), inner_sub_left, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, sub_add_cancel]

private def phase (L h t : ℝ) : ℂ := Complex.exp ((t / h * L : ℝ) * Complex.I)

private lemma propagation (h : ℝ) :
    IsEvolution A h (propagator A h) ∧
    ∀ t x, propagator A h t x = phase L h t • group B (t / h) x := by
  have hs := hB.selfadj
  have hi := hB.inj
  let f (t : ℝ) := phase L h t • group B (t / h)
  have app (t : ℝ) (x : H) : f t x = phase L h t • group B (t / h) x := rfl
  have zero (x : H) : f 0 x = x := by
    rw [app, phase, zero_div, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, group_zero hs hi]
  have add (s t : ℝ) (x : H) : f (s + t) x = f s (f t x) := by
    rw [app, app s, app t, map_smul, smul_smul, phase, add_div, add_mul, Complex.ofReal_add,
      add_mul, Complex.exp_add, group_add hs hi]
    rfl
  let V (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
    { (f t).toLinearMap with
      invFun := f (-t)
      left_inv := fun x => (add ..).symm.trans (by rw [neg_add_cancel, zero])
      right_inv := fun x => (add ..).symm.trans (by rw [add_neg_cancel, zero])
      norm_map' := fun x => by
        show ‖f t x‖ = ‖x‖
        rw [app, phase, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_group hs hi] }
  suffices hv : IsEvolution A h V by
    have hp : IsEvolution A h (propagator A h) := Classical.epsilon_spec ⟨_, hv⟩
    rw [hp.unique hv hB.selfAdjointGraph]
    exact ⟨hv, app⟩
  refine ⟨zero, add, fun x => ?_, fun {x y} hxy t => ?_, fun {x y} hxy t => ?_⟩
  · have : Continuous (phase L h) := by unfold phase; fun_prop
    exact this.smul ((continuous_group hs hi x).comp (continuous_id'.div_const h))
  · change A (f t x) (f t y)
    rw [hB.graph, ← map_smul, ← map_add, app t (y + _), map_smul, ← comm hs hi,
      ← (hB.graph _ _).mp hxy]
    rfl
  · have dp := (((hasDerivAt_id' t).div_const h).mul_const L).ofReal_comp
    have dg := (hasDerivAt_group hs hi (y + (L : ℂ) • x) (t / h)).scomp t
      ((hasDerivAt_id' t).div_const h)
    rw [← (hB.graph _ _).mp hxy] at dg
    change HasDerivAt _ ((-Complex.I / h) • f t y) _
    refine (((dp.mul_const Complex.I).cexp).smul dg).congr_deriv ?_
    rw [map_add, map_smul, ← Complex.coe_smul, app, phase]
    rw [Function.comp_apply]
    push_cast
    module

lemma isEvolution (h : ℝ) : IsEvolution A h (propagator A h) :=
  (hB.propagation h).1

lemma tendsto_propagator {ι : Type*} {l : Filter ι}
    {a : ι → H → H → Prop} {b : ι → H →L[ℂ] H}
    (ha : ∀ᶠ i in l, IsResolvent (a i) L (b i)) (hb : Tendsto b l (𝓝 B))
    (h t : ℝ) (v : H) :
    Tendsto (fun i => propagator (a i) h t v) l (𝓝 (propagator A h t v)) := by
  rw [(hB.propagation h).2 t v]
  have ht := tendsto_group hB.selfadj hB.inj
    (ha.mono (fun _ hr => ⟨hr.selfadj, hr.inj⟩)) hb (t / h) v
  exact (ht.const_smul _).congr' (ha.mono fun _ hr => ((hr.propagation h).2 t v).symm)

end IsResolvent

/-! ## Quadratic forms -/

open ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Graph of (possibly unbounded) operator defined by a form.
Here `J` models the embedding of the form domain into `H`. -/
@[expose] def formGraph (J : G →L[ℂ] H) (T : G →L[ℂ] G) (x y : H) : Prop :=
  ∃ v, J v = x ∧ T v = dag J y

/-- Form shifted by adding a multiple of the ambient inner product. -/
@[expose] def shift (J : G →L[ℂ] H) (L : ℝ) (T : G →L[ℂ] G) : G →L[ℂ] G :=
  T + (L : ℂ) • (dag J ∘L J)

variable {J : G →L[ℂ] H} {T : G →L[ℂ] G} {L : ℝ}

/-- After adding `L` times the ambient squared norm the form dominates a positive
multiple of the domain squared norm. -/
@[expose] def CoerciveShift (J : G →L[ℂ] H) (L : ℝ) (T : G →L[ℂ] G) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u, ‖u‖ ^ 2 * c ≤ (⟪u, T u⟫_ℂ).re + L * ‖J u‖ ^ 2

lemma CoerciveShift.isUnit (h : CoerciveShift J L T) : IsUnit (shift J L T) := by
  obtain ⟨c, hc, he⟩ := h
  refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨_, hc.le⟩) hc (fun u => ?_)
  rw [norm_inner_symm]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [shift, add_apply, smul_apply, comp_apply, inner_add_right, inner_smul_right,
    adjoint_inner_right, Complex.add_re, Complex.re_ofReal_mul,
    show (⟪J u, J u⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  exact he u

/-- If some shift of the form gives a boundedly invertible operator
on the form domain, we have an explicit resolvent on the ambient Hilbert space. -/
lemma formGraph_isResolvent (hi : Function.Injective J) (hd : DenseRange J)
    (hs : IsSelfAdjoint T) (hu : IsUnit (shift J L T)) :
    IsResolvent (formGraph J T) L
      (J ∘L Ring.inverse (shift J L T) ∘L dag J) := by
  let R := Ring.inverse (shift J L T)
  have h₁ (v : G) : shift J L T (R v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
  have h₂ (v : G) : R (shift J L T v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) v
  constructor
  · have sa : IsSelfAdjoint (shift J L T) := by
      refine hs.add (.smul (Complex.conj_ofReal L) ?_)
      rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
      sa.ringInverse.adjoint_eq]
    rfl
  · intro x y h
    have e : dag J x = dag J y := (Function.LeftInverse.injective h₁) (hi h)
    refine ext_inner_left ℂ fun z => hd.induction_on z ?_ fun v => ?_
    · exact isClosed_eq (continuous_id'.inner continuous_const)
        (continuous_id'.inner continuous_const)
    · rw [← adjoint_inner_right, e, adjoint_inner_right]
  · intro x y
    let v := R (dag J (y + (L : ℂ) • x))
    change _ ↔ x = J v
    have key (u : G) (h : J u = x) :
        T u = dag J y ↔ shift J L T u = dag J (y + (L : ℂ) • x) := by
      rw [shift, add_apply, smul_apply, comp_apply, h, map_add, map_smul, add_left_inj]
    constructor
    · rintro ⟨u, hx, he⟩
      have huv : v = u := (congrArg R ((key u hx).mp he).symm).trans (h₂ _)
      rw [huv, hx]
    · intro hx
      exact ⟨v, hx.symm, (key v hx.symm).mpr (h₁ _)⟩

/-- Norm convergence on the form side gives strong convergence of propagators. -/
lemma tendsto_propagator_formGraph (hi : Function.Injective J) (hd : DenseRange J)
    (hs : IsSelfAdjoint T) (hu : IsUnit (shift J L T))
    {ι : Type*} {l : Filter ι} {S : ι → G →L[ℂ] G}
    (hS : ∀ᶠ i in l, IsSelfAdjoint (S i)) (ht : Tendsto S l (𝓝 T))
    (h t : ℝ) (v : H) :
    Tendsto (fun i => propagator (formGraph J (S i)) h t v) l
      (𝓝 (propagator (formGraph J T) h t v)) := by
  have ts : Tendsto (fun i => shift J L (S i)) l (𝓝 (shift J L T)) := ht.add_const _
  let C (R : G →L[ℂ] G) := J ∘L R ∘L dag J
  have hc : Continuous C :=
    continuous_const.clm_comp (continuous_id'.clm_comp continuous_const)
  refine (formGraph_isResolvent hi hd hs hu).tendsto_propagator ?_
    ((hc.tendsto _).comp ((NormedRing.inverse_continuousAt hu.unit).tendsto.comp ts)) h t v
  filter_upwards [hS, ts.eventually (Units.isOpen.mem_nhds hu)] with i hsi hui
  exact formGraph_isResolvent hi hd hsi hui

end

open MeasureTheory
open scoped ENNReal SchwartzMap LineDeriv Laplacian FastWave

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

section Graph
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Hilbert space model of a graph (domain with graph norm). -/
structure Model (R : X → Y → Prop) (J : G →L[ℂ] X) (d : G →L[ℂ] Y) : Prop where
  inner_eq (u v : G) : ⟪u, v⟫_ℂ = ⟪J u, J v⟫_ℂ + ⟪d u, d v⟫_ℂ
  graph (x y) : R x y ↔ ∃ u, J u = x ∧ d u = y

variable {R : X → Y → Prop} {J : G →L[ℂ] X} {d : G →L[ℂ] Y}

lemma Model.rel (m : Model R J d) (u : G) : R (J u) (d u) :=
  (m.graph _ _).mpr ⟨u, rfl, rfl⟩

lemma Model.norm_eq (m : Model R J d) (u : G) :
    ‖u‖ ^ 2 = ‖J u‖ ^ 2 + ‖d u‖ ^ 2 := by
  simpa only [inner_self_eq_norm_sq, map_add] using congrArg RCLike.re (m.inner_eq u u)

private lemma Model.inj (m : Model R J d) (h : ∀ y, R 0 y → y = 0) :
    Function.Injective J := by
  refine (injective_iff_map_eq_zero J).mpr fun v hv => ?_
  have hr := m.rel v
  rw [hv] at hr
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [m.inner_eq, hv, h _ hr, inner_zero_left, inner_zero_left, add_zero]

/-- Existence of a graph model on a Hilbert space. -/
@[expose] def Modelable (R : X → Y → Prop) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (J : G →L[ℂ] X) (d : G →L[ℂ] Y), Model R J d

private lemma modelClosure [CompleteSpace X] [CompleteSpace Y]
    (W : Submodule ℂ (X × Y)) :
    Modelable (fun x y => (x, y) ∈ closure (W : Set (X × Y))) := by
  let K := W.topologicalClosure.comap (WithLp.linearEquiv 2 ℂ (X × Y)).toLinearMap
  have hc : IsClosed (K : Set (WithLp 2 (X × Y))) :=
    isClosed_closure.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).continuous
  refine ⟨K, inferInstance, inferInstance, hc.isComplete.completeSpace_coe,
    WithLp.fstL 2 ℂ X Y ∘L K.subtypeL, WithLp.sndL 2 ℂ X Y ∘L K.subtypeL,
    fun _ _ => rfl, fun x y => ?_⟩
  refine ⟨fun h => ⟨⟨WithLp.toLp 2 (x, y), h⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨u, rfl, rfl⟩
  exact u.2

end Graph

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[expose] section

variable (E) in
/-- Gradient fields, in an orthonormal frame. -/
abbrev Grad := PiLp 2 (fun _ : Fin (Module.finrank ℝ E) => Wave E)

/-- Gradient of a test function. -/
def grad (f : 𝓢(E, ℂ)) : Grad E :=
  WithLp.toLp 2 (fun i => (∂_{(stdOrthonormalBasis ℝ E) i} f).toLp 2 volume)

/-- Sobolev form domain: `x` belongs to `H¹`, with gradient `dx`. -/
def HasGrad (x : Wave E) (dx : Grad E) : Prop :=
  (x, dx) ∈ closure ((fun f : 𝓢(E, ℂ) => (f.toLp 2 volume, grad f)) '' {f | HasCompactSupport f})

/-- Value of the Hamiltonian form on form-domain vectors. -/
def form (V : E → ℝ) (h : ℝ) (x : Wave E) (dx : Grad E) (y : Wave E) (dy : Grad E) : ℂ :=
  (h ^ 2 / 2 : ℝ) * ⟪dx, dy⟫_ℂ - ∫ z, V z * ⟪x z, y z⟫_ℂ

/-- Graph of the operator defined by form sum. -/
def graph (V : E → ℝ) (h : ℝ) (x y : Wave E) : Prop :=
  ∃ dx, HasGrad x dx ∧ ∀ z dz, HasGrad z dz → form V h z dz x dx = ⟪z, y⟫_ℂ

/-- Schrödinger evolution (see `WellPosed` for the specification). -/
def evolution (V : E → ℝ) (h : ℝ) : ℝ → Wave E ≃ₗᵢ[ℂ] Wave E :=
  propagator (graph V h) h

/-- The Hamiltonian form is closed and bounded below. More precisely: in H¹ model
coordinates (see also `Model.injective_sobolev` and `Model.denseRange_sobolev`), the form is
represented by a bounded selfadjoint operator; some shift by a multiple of the ambient
squared norm controls the H¹ norm. (The reverse control is automatic by boundedness.) -/
def ClosedForm (V : E → ℝ) (h : ℝ) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (J : G →L[ℂ] Wave E) (d : G →L[ℂ] Grad E) (T : G →L[ℂ] G) (L : ℝ),
    Model HasGrad J d ∧ IsSelfAdjoint T ∧ CoerciveShift J L T ∧
    ∀ u v, ⟪u, T v⟫_ℂ = form V h (J u) (d u) (J v) (d v)

/-- The form sum and propagator are well-defined, with the graph and dynamics specified
above. -/
structure WellPosed (V : E → ℝ) (h : ℝ) : Prop where
  integrable {x y : Wave E} {dx dy : Grad E} : HasGrad x dx → HasGrad y dy →
    Integrable (fun z => V z * ⟪x z, y z⟫_ℂ)
  closed : ClosedForm V h
  selfAdjoint : SelfAdjointGraph (graph V h)
  isEvolution : IsEvolution (graph V h) h (evolution V h)
  unique (U : ℝ → Wave E ≃ₗᵢ[ℂ] Wave E) : IsEvolution (graph V h) h U → U = evolution V h

/-- A weak solution of Schrödinger's equation with bounded potential operator `B`. -/
structure WeakPDE (B : Wave E →L[ℂ] Wave E) (h : ℝ) (u : ℝ → Wave E) : Prop where
  continuous : Continuous u
  deriv (t : ℝ) (φ : 𝓢(E, ℂ)) : HasCompactSupport φ →
    HasDerivAt (fun s => ⟪φ.toLp 2 volume, u s⟫_ℂ)
      (Complex.I * h / 2 * ⟪(Δ φ).toLp 2 volume, u t⟫_ℂ +
        Complex.I / h * ⟪φ.toLp 2 volume, B (u t)⟫_ℂ) t

end

private def toWave : 𝓢(E, ℂ) →ₗ[ℂ] Wave E :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

variable (E) in
/-- The Sobolev form domain, modeled as the closed gradient graph. -/
lemma sobolev : Modelable (HasGrad (E := E)) :=
  let test : Submodule ℂ 𝓢(E, ℂ) :=
    { carrier := {f | HasCompactSupport f}
      zero_mem' := HasCompactSupport.zero
      add_mem' := fun hf hg => HasCompactSupport.add hf hg
      smul_mem' := fun _ _ hf => HasCompactSupport.smul_left hf }
  let G : 𝓢(E, ℂ) →ₗ[ℂ] Grad E :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp <| LinearMap.pi fun i =>
      toWave.comp (LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ)
        ((stdOrthonormalBasis ℝ E) i)).toLinearMap
  modelClosure (test.map (toWave.prod G))

lemma hasGrad_test (f : 𝓢(E, ℂ)) (hf : HasCompactSupport f) :
    HasGrad (f.toLp 2 volume) (grad f) :=
  subset_closure ⟨f, hf, rfl⟩

section
variable {J : G →L[ℂ] Wave E} {d : G →L[ℂ] Grad E}

lemma Model.denseRange_sobolev (m : Model HasGrad J d) : DenseRange J := by
  refine (Lp.dense_hasCompactSupport_contDiff (by norm_num)).mono ?_
  rintro u ⟨f, h, hc, hd⟩
  let g := hc.toSchwartzMap hd
  have hu : u = g.toLp 2 volume := Lp.ext (h.trans (g.coeFn_toLp 2 volume).symm)
  obtain ⟨v, hv, -⟩ := (m.graph _ _).mp (hasGrad_test g hc)
  exact ⟨v, hv.trans hu.symm⟩

private lemma ibp_test (f g : 𝓢(E, ℂ)) (v : E) :
    ⟪toWave f, toWave (∂_{v} g)⟫_ℂ = -⟪toWave (∂_{v} f), toWave g⟫_ℂ := by
  have h (a b : 𝓢(E, ℂ)) : ⟪toWave a, toWave b⟫_ℂ = ∫ x, conj (a x) * b x := by
    rw [Wave.inner_eq]
    apply integral_congr_ae
    filter_upwards [a.coeFn_toLp 2 volume, b.coeFn_toLp 2 volume] with x hx hy
    exact congrArg₂ _ (congrArg _ hx) hy
  rw [h, h]
  exact f.integral_bilinear_lineDerivOp_right_eq_neg_left g
    (ContinuousLinearMap.mul ℝ ℂ ∘L Complex.conjCLE.toContinuousLinearMap) v

lemma HasGrad.inner_laplacian {x : Wave E} {dx : Grad E}
    (h : HasGrad x dx) (f : 𝓢(E, ℂ)) :
    ⟪x, (Δ f).toLp 2 volume⟫_ℂ = -⟪dx, grad f⟫_ℂ := by
  refine closure_minimal ?_ (isClosed_eq
    (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const).neg) h
  rintro _ ⟨g, -, rfl⟩
  change ⟪toWave g, toWave (Δ f)⟫_ℂ = -⟪grad g, grad f⟫_ℂ
  let e := stdOrthonormalBasis ℝ E
  rw [f.laplacian_eq_sum e, map_sum, inner_sum, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp_test g (∂_{e i} f) (e i)

lemma Model.injective_sobolev (m : Model HasGrad J d) : Function.Injective J := by
  apply m.inj
  intro dx h
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  refine closure_minimal ?_ (isClosed_eq
    (continuous_const.inner continuous_snd) continuous_const) h
  rintro _ ⟨f, -, rfl⟩
  exact neg_eq_zero.mp ((h.inner_laplacian f).symm.trans (inner_zero_left _))

end

lemma HasGrad.unique {x : Wave E} {dx dy : Grad E}
    (hx : HasGrad x dx) (hy : HasGrad x dy) : dx = dy := by
  obtain ⟨H, _, _, _, J, d, m⟩ := sobolev E
  obtain ⟨u, hu, rfl⟩ := (m.graph _ _).mp hx
  obtain ⟨v, hv, rfl⟩ := (m.graph _ _).mp hy
  rw [m.injective_sobolev (hu.trans hv.symm)]

/-! ## Infinitesimal form boundedness -/

open ContinuousLinearMap

section FormSmall

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Infinitesimal form bound (we only need the upper bound). -/
@[expose] def FormSmall (J : G →L[ℂ] X) (A : G →L[ℂ] G) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ u, (⟪u, A u⟫_ℂ).re ≤ η * ‖u‖ ^ 2 + M * ‖J u‖ ^ 2

variable {J : G →L[ℂ] X} {A : G →L[ℂ] G}

private lemma re_le (T : G →L[ℂ] G) (x : G) :
    (⟪x, T x⟫_ℂ).re ≤ ‖T‖ * ‖x‖ ^ 2 := by
  rw [sq, mul_left_comm]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)))

private lemma small_of_bounded (B : X →L[ℂ] X) (h : ∀ u, ⟪u, A u⟫_ℂ = ⟪J u, B (J u)⟫_ℂ) :
    FormSmall J A := by
  refine fun _ hη => ⟨‖B‖, fun u => ?_⟩
  rw [h]
  exact (re_le ..).trans (le_add_of_nonneg_left (mul_nonneg hη.le (sq_nonneg _)))

lemma formSmall_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → G →L[ℂ] G}
    (ht : Tendsto T l (𝓝 A)) (hs : ∀ᶠ i in l, FormSmall J (T i)) : FormSmall J A := by
  intro η hη
  obtain ⟨i, hi, hd⟩ := (hs.and (Metric.tendsto_nhds.mp ht _ (half_pos hη))).exists
  rw [dist_comm, dist_eq_norm] at hd
  obtain ⟨M, hM⟩ := hi _ (half_pos hη)
  refine ⟨M, fun u => ?_⟩
  have hu := (re_le (A - T i) u).trans (mul_le_mul_of_nonneg_right hd.le (sq_nonneg _))
  rw [sub_apply, inner_sub_right, Complex.sub_re, sub_le_iff_le_add] at hu
  apply hu.trans
  apply (add_le_add le_rfl (hM u)).trans
  rw [← add_assoc, ← add_mul, add_halves]

variable [CompleteSpace G] [CompleteSpace X]

-- Total form: kinetic minus potential.
private def total (J : G →L[ℂ] X) (k : ℝ) (A : G →L[ℂ] G) : G →L[ℂ] G :=
  (k : ℂ) • (1 - dag J ∘L J) - A

private lemma inner_total (k : ℝ) (u v : G) :
    ⟪u, total J k A v⟫_ℂ = k * (⟪u, v⟫_ℂ - ⟪J u, J v⟫_ℂ) - ⟪u, A v⟫_ℂ := by
  change ⟪u, (k : ℂ) • (v - dag J (J v)) - A v⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, inner_sub_right, adjoint_inner_right]

private lemma total_selfadj (k : ℝ) (hs : IsSelfAdjoint A) :
    IsSelfAdjoint (total J k A) := by
  refine ((show IsSelfAdjoint (k : ℂ) from Complex.conj_ofReal k).smul
    ((IsSelfAdjoint.one _).sub ?_)).sub hs
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

private lemma total_coercive {k : ℝ} (hk : 0 < k) (h : FormSmall J A) :
    ∃ L, CoerciveShift J L (total J k A) := by
  have hk' := half_pos hk
  obtain ⟨M, hM⟩ := h _ hk'
  refine ⟨k + M, _, hk', fun u => ?_⟩
  rw [inner_total, Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re]
  rw [show (⟪u, u⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    show (⟪J u, J u⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  linear_combination hM u

end FormSmall

/-! ## Potential forms -/

section Represents

variable {X : Type} [MeasureSpace X]

/-- `A` represents the form of multiplication by `V`, pulled back by `J`. -/
structure Represents (J : G →L[ℂ] Wave X) (V : X → ℝ) (A : G →L[ℂ] G) : Prop where
  integrable (u v : G) : Integrable (fun x => V x * ⟪J u x, J v x⟫_ℂ)
  integral (u v : G) : ∫ x, V x * ⟪J u x, J v x⟫_ℂ = ⟪u, A v⟫_ℂ

variable {J : G →L[ℂ] Wave X} {V : X → ℝ} {A : G →L[ℂ] G}

lemma represents_sum {ι : Type*} [Fintype ι] {f : ι → X → ℝ} {T : ι → G →L[ℂ] G}
    (h : ∀ i, Represents J (f i) (T i)) :
    Represents J (fun x => ∑ i, f i x) (∑ i, T i) := by
  constructor
  · intro u v
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => (h i).integrable u v
  · intro u v
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => (h i).integrable u v), sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).integral u v

private lemma integral_eq_inner_mult (hV : MemLp V ∞ volume) (u v : Wave X) :
    ∫ x, V x * ⟪u x, v x⟫_ℂ = ⟪u, mult (fun x => V x) v⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae hV.ofReal v] with x hx
  rw [← inner_smul_right]
  exact congrArg _ hx.symm

lemma Represents.formSmall_of_memLp (h : Represents J V A) (hV : MemLp V ∞ volume) :
    FormSmall J A :=
  small_of_bounded _ fun u => (h.integral u u).symm.trans (integral_eq_inner_mult hV _ _)

private lemma Represents.selfadj [CompleteSpace G] (h : Represents J V A) :
    IsSelfAdjoint A := by
  refine isSelfAdjoint_iff_isSymmetric.mpr (fun u v => ?_)
  change ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ
  rw [← inner_conj_symm, ← h.integral, ← h.integral, ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]

end Represents

/-! ## Hamiltonian well-posedness and stability -/

variable {V : E → ℝ} {A : G →L[ℂ] G} {h : ℝ}

section
variable [CompleteSpace G] {J : G →L[ℂ] Wave E} {d : G →L[ℂ] Grad E} (m : Model HasGrad J d)
include m

private lemma Represents.form_eq (hA : Represents J V A) (u v : G) :
    ⟪u, total J (h ^ 2 / 2) A v⟫_ℂ = form V h (J u) (d u) (J v) (d v) := by
  rw [form, inner_total, hA.integral, m.inner_eq u v, add_sub_cancel_left]

private lemma Represents.graph_eq (hA : Represents J V A) :
    graph V h = formGraph J (total J (h ^ 2 / 2) A) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨dx, hd, he⟩
    obtain ⟨v, rfl, rfl⟩ := (m.graph _ _).mp hd
    refine ⟨v, rfl, ext_inner_left ℂ fun u => ?_⟩
    rw [hA.form_eq m, adjoint_inner_right]
    exact he _ _ (m.rel u)
  · rintro ⟨v, rfl, he⟩
    refine ⟨_, m.rel v, fun z dz hz => ?_⟩
    obtain ⟨u, rfl, rfl⟩ := (m.graph _ _).mp hz
    rw [← hA.form_eq m, he, adjoint_inner_right]

lemma Represents.wellPosed (hA : Represents J V A) (hs : FormSmall J A)
    (hh : 0 < h) : WellPosed V h := by
  obtain ⟨L, hL⟩ := total_coercive (half_pos (pow_pos hh 2)) hs
  have hT := total_selfadj (J := J) (h ^ 2 / 2) hA.selfadj
  have hr := formGraph_isResolvent m.injective_sobolev m.denseRange_sobolev hT hL.isUnit
  have closed : ClosedForm V h := ⟨_, _, _, inferInstance, _, _, _, _, m, hT, hL, hA.form_eq m⟩
  rw [← hA.graph_eq m] at hr
  refine ⟨?_, closed, hr.selfAdjointGraph, hr.isEvolution h, fun _ hu =>
    hu.unique (hr.isEvolution h) hr.selfAdjointGraph⟩
  intro x y dx dy hx hy
  obtain ⟨u, rfl, -⟩ := (m.graph _ _).mp hx
  obtain ⟨v, rfl, -⟩ := (m.graph _ _).mp hy
  exact hA.integrable u v

lemma Represents.tendsto_evolution (hA : Represents J V A) (hs : FormSmall J A)
    {ι : Type*} {l : Filter ι} {W : ι → E → ℝ} {B : ι → G →L[ℂ] G}
    (hB : ∀ᶠ i in l, Represents J (W i) (B i)) (ht : Tendsto B l (𝓝 A))
    (hh : 0 < h) (t : ℝ) (v : Wave E) :
    Tendsto (fun i => evolution (W i) h t v) l (𝓝 (evolution V h t v)) := by
  obtain ⟨L, hL⟩ := total_coercive (half_pos (pow_pos hh 2)) hs
  unfold evolution
  rw [hA.graph_eq m]
  let S i := total J (h ^ 2 / 2) (B i)
  have ha : ∀ᶠ i in l, IsSelfAdjoint (S i) :=
    hB.mono fun _ hi => total_selfadj _ hi.selfadj
  refine (tendsto_propagator_formGraph m.injective_sobolev m.denseRange_sobolev
    (total_selfadj _ hA.selfadj) hL.isUnit ha (tendsto_const_nhds.sub ht) h t v).congr' ?_
  filter_upwards [hB] with i hi
  rw [hi.graph_eq m]

end

/-- Action on a smooth compact test where the potential agrees with a bounded one. -/
lemma graph_test {W : E → ℝ} (hW : MemLp W ∞ volume) (f : 𝓢(E, ℂ)) (hf : HasCompactSupport f)
    (he : ∀ x, f x ≠ 0 → V x = W x) :
    graph V h (f.toLp 2 volume)
      ((-(h ^ 2 / 2 : ℝ) : ℂ) • (Δ f).toLp 2 volume - mult (fun x => W x) (f.toLp 2 volume)) := by
  refine ⟨_, hasGrad_test f hf, fun u du hu => ?_⟩
  rw [form, inner_sub_right, inner_smul_right, hu.inner_laplacian, neg_mul_neg,
    ← integral_eq_inner_mult hW]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  by_cases hn : f x = 0
  · rw [hx, hn, inner_zero_right, mul_zero, mul_zero]
  · rw [he x hn]

lemma WellPosed.weakPDE (p : WellPosed V h) (hV : MemLp V ∞ volume)
    (v : Wave E) :
    WeakPDE (mult (fun x => V x)) h (fun t => evolution V h t v) := by
  let B := mult (fun x => V x)
  let k : ℂ := ((h ^ 2 / 2 : ℝ) : ℂ)
  have sym (x y : Wave E) : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := by
    simpa only [Complex.conj_ofReal] using mult_inner (f := fun x => V x) hV.ofReal x y
  refine ⟨p.isEvolution.continuous v, fun t f hf => ?_⟩
  let x := f.toLp 2 volume
  let z := (Δ f).toLp 2 volume
  have g : graph V h x (-(k • z) - B x) := by
    rw [← neg_smul]
    exact graph_test hV f hf (fun _ _ => rfl)
  refine (p.isEvolution.deriv_inner g v t).congr_deriv ?_
  rw [inner_sub_left, inner_neg_left, inner_smul_left, sym, mul_sub, mul_neg, ← mul_assoc]
  have eq : -(-Complex.I / h * conj k) = Complex.I * h / 2 := by
    unfold k
    rw [Complex.conj_ofReal]
    push_cast
    field_simp
  rw [← neg_mul, eq, sub_eq_add_neg, ← neg_mul, ← neg_div, neg_neg]

end
end OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
