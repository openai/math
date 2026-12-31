module

public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.VectorCalculus.Complex

/-!
# Lie differentiation API

The three operators `lieBracket`, `lieOne`, `lieTwo` all have a common
form: advection plus multiplication by some linear function of the Jacobian,
as do many variants one needs (e.g., bare advection). This file defines
`contDiffAt_trAdv`, the common construction, and `IsTrAdv` certifying a given
operator has this form, with API similar to `IsDiffOp`. Thus, e.g.,
`lieTwo_op.add_right` is an additivity lemma; see the `IsTrAdv` namespace.
We also provide standard identities such as commutation with the exterior
derivative (`curl_lieOne` etc.).
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus

open Filter Topology
open scoped FastVector FastNormed

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Advection with a matrix-action term as in tensor transport. -/
def trAdv (Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E) (u : V d → V d 𝕜) (f : V d → E) (x : V d) : E :=
  advect u f x + Z (jacobian u x) (f x)

structure IsTrAdv (L : (V d → V d 𝕜) → (V d → E) → V d → E)
    (Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E) : Prop where
  eq : L = trAdv Z

theorem trAdv_op (Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E) : IsTrAdv (trAdv Z) Z :=
  ⟨rfl⟩

theorem advect_op : IsTrAdv (advect (d := d) (𝕜 := 𝕜) (E := E)) 0 where
  eq := by funext; simp [trAdv]

theorem lieOne_op : IsTrAdv (lieOne (d := d) (𝕜 := 𝕜)) (transpCLM 𝕜) :=
  ⟨rfl⟩

theorem lieBracket_op : IsTrAdv (lieBracket (d := d) (𝕜 := 𝕜)) (-ContinuousLinearMap.id 𝕜 _) where
  eq := by
    funext u v x
    change advect u v x - advect v u x = advect u v x + -jacobian u x (v x)
    rw [sub_eq_add_neg, advect_eq_jacobian v]

theorem lieTwo_op : IsTrAdv (lieTwo (d := d) (𝕜 := 𝕜)) (lieTwoCoeff d 𝕜) where
  eq := by
    funext u v x
    change advect u v x - advect v u x + coordDivergence u x • v x =
      advect u v x + (mtrace (jacobian u x) • v x - jacobian u x (v x))
    rw [advect_eq_jacobian v, mtrace_jacobian]
    abel

namespace IsTrAdv

variable {L : (V d → V d 𝕜) → (V d → E) → V d → E}
  {Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E} {x : V d}
  {u v : V d → V d 𝕜} {f g : V d → E} (h : IsTrAdv L Z)
include h

theorem apply (u : V d → V d 𝕜) (f : V d → E) (x : V d) :
    L u f x = advect u f x + Z (jacobian u x) (f x) := by rw [h.eq]; rfl

theorem const_left (c : V d 𝕜) (f : V d → E) :
    L (fun _ => c) f = advect (fun _ => c) f := by
  funext; simp [h.apply, jacobian_op.const]

theorem zero_left (f : V d → E) : L 0 f = 0 :=
  (h.const_left 0 f).trans (advect_zero_left f)

theorem zero_right (u : V d → V d 𝕜) : L u 0 = 0 := by funext; simp [h.apply]

theorem congr (hu : u =ᶠ[𝓝 x] v) (hf : f =ᶠ[𝓝 x] g) :
    L u f x = L v g x := by
  rw [h.apply, h.apply, advect_congr hu.eq_of_nhds hf, jacobian_op.congr hu, hf.eq_of_nhds]

theorem _root_.OAI.Analysis.VectorCalculus.eventuallyEq_trAdv (hu : u =ᶠ[𝓝 x] v) (hf : f =ᶠ[𝓝 x] g) :
    L u f =ᶠ[𝓝 x] L v g :=
  (hu.eventuallyEq_nhds.and hf.eventuallyEq_nhds).mono fun _ hz => h.congr hz.1 hz.2

theorem tsupport_left : tsupport (L u f) ⊆ tsupport u :=
  tsupport_of_local fun x hx => by rw [h.congr hx (EventuallyEq.refl _ f), h.zero_left]; rfl

theorem tsupport_right : tsupport (L u f) ⊆ tsupport f :=
  tsupport_of_local fun x hx => by rw [h.congr (EventuallyEq.refl _ u) hx, h.zero_right]; rfl

theorem _root_.OAI.Analysis.VectorCalculus.hasCompactSupport_trAdv_left (hu : HasCompactSupport u) :
    HasCompactSupport (L u f) :=
  hu.of_isClosed_subset (isClosed_tsupport _) h.tsupport_left

theorem _root_.OAI.Analysis.VectorCalculus.hasCompactSupport_trAdv_right (hf : HasCompactSupport f) :
    HasCompactSupport (L u f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) h.tsupport_right

theorem add_left (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (f : V d → E) :
    L (fun y => u y + v y) f x = L u f x + L v f x := by
  simp only [h.apply, advect_add_left, jacobian_op.add hu hv, map_add, add_apply]
  exact add_add_add_comm ..

theorem add_right (u : V d → V d 𝕜) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    L u (fun y => f y + g y) x = L u f x + L u g x := by
  simp only [h.apply, advect_add_right _ hf hg, map_add]
  exact add_add_add_comm ..

theorem add_left_pi (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (f : V d → E) :
    L (u + v) f x = L u f x + L v f x :=
  h.add_left hu hv f

theorem add_right_pi (u : V d → V d 𝕜) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : L u (f + g) x = L u f x + L u g x :=
  h.add_right u hf hg

theorem const_smul_left (c : 𝕜) (u : V d → V d 𝕜) (f : V d → E) (x : V d) :
    L (fun y => c • u y) f x = c • L u f x := by
  simp only [h.apply, advect_smul_left _ _ (fun _ => c), jacobian_op.const_smul,
    map_smul, smul_apply, smul_add]

theorem const_smul_right (c : 𝕜) (u : V d → V d 𝕜) (f : V d → E) (x : V d) :
    L u (fun y => c • f y) x = c • L u f x := by
  simp only [h.apply, advect_const_smul_right, map_smul, smul_add]

theorem const_smul_left_pi (c : 𝕜) (u : V d → V d 𝕜) (f : V d → E) :
    L (c • u) f = c • L u f := funext (h.const_smul_left c u f)

theorem const_smul_right_pi (c : 𝕜) (u : V d → V d 𝕜) (f : V d → E) :
    L u (c • f) = c • L u f := funext (h.const_smul_right c u f)

theorem neg_left (u : V d → V d 𝕜) (f : V d → E) (x : V d) :
    L (fun y => -u y) f x = -L u f x := by
  simpa using h.const_smul_left (-1) u f x

theorem neg_right (u : V d → V d 𝕜) (f : V d → E) (x : V d) :
    L u (fun y => -f y) x = -L u f x := by
  simpa using h.const_smul_right (-1) u f x

theorem neg_left_pi (u : V d → V d 𝕜) (f : V d → E) :
    L (-u) f = -L u f := funext (h.neg_left u f)

theorem neg_right_pi (u : V d → V d 𝕜) (f : V d → E) :
    L u (-f) = -L u f := funext (h.neg_right u f)

theorem sub_left (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (f : V d → E) :
    L (fun y => u y - v y) f x = L u f x - L v f x := by
  simp only [sub_eq_add_neg, h.add_left hu hv.fun_neg, h.neg_left]

theorem sub_right (u : V d → V d 𝕜) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    L u (fun y => f y - g y) x = L u f x - L u g x := by
  simp only [sub_eq_add_neg, h.add_right _ hf hg.fun_neg, h.neg_right]

theorem sub_left_pi (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (f : V d → E) :
    L (u - v) f x = L u f x - L v f x :=
  h.sub_left hu hv f

theorem sub_right_pi (u : V d → V d 𝕜) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : L u (f - g) x = L u f x - L u g x :=
  h.sub_right u hf hg

theorem smul_left {c : V d → 𝕜} (hc : DifferentiableAt ℝ c x)
    (hu : DifferentiableAt ℝ u x) (f : V d → E) :
    L (fun y => c y • u y) f x =
      Z (outer (u x) (grad c x)) (f x) + c x • L u f x := by
  simp only [h.apply, advect_smul_left, jacobian_op.smul hc hu, jacSym, map_add, map_smul,
    add_apply, smul_apply, smul_add]
  exact add_left_comm ..

theorem smul_right (u : V d → V d 𝕜) {c : V d → 𝕜} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    L u (fun y => c y • f y) x = advect u c x • f x + c x • L u f x := by
  simp only [h.apply, advect_smul _ hc hf, map_smul, smul_add, add_assoc]

variable {ι : Type*} {s : Finset ι}

theorem sum_right (u : V d → V d 𝕜) {f : ι → V d → E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    L u (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, L u (f i) x := by
  simp only [h.apply, advect, partialDeriv_sum _ hf, map_sum, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem sum_left {u : ι → V d → V d 𝕜} (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x)
    (f : V d → E) :
    L (fun y => ∑ i ∈ s, u i y) f x = ∑ i ∈ s, L (u i) f x := by
  simp only [h.apply, advect, WithLp.ofLp_sum, Finset.sum_apply, jacobian_op.sum hu, map_sum,
    Finset.sum_smul, sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem comp_add_left (u : V d → V d 𝕜) (f : V d → E) (b x : V d) :
    L (fun y => u (b + y)) (fun y => f (b + y)) x = L u f (b + x) := by
  simp only [h.apply, advect_comp_add_left, jacobian_op.comp_add_left]

theorem comp_add_right (u : V d → V d 𝕜) (f : V d → E) (b x : V d) :
    L (fun y => u (y + b)) (fun y => f (y + b)) x = L u f (x + b) := by
  simp only [h.apply, advect_comp_add_right, jacobian_op.comp_add_right]

theorem comp_smul (u : V d → V d 𝕜) (f : V d → E) (r : ℝ) (x : V d) :
    L (fun y => u (r • y)) (fun y => f (r • y)) x = r • L u f (r • x) := by
  simp only [h.apply, advect_comp_smul, jacobian_op.comp_smul,
    Z.map_smul_of_tower r, smul_apply, smul_add]

variable {k n : WithTop ℕ∞}

theorem _root_.OAI.Analysis.VectorCalculus.contDiffAt_trAdv
    (hu : ContDiffAt ℝ n u x) (hf : ContDiffAt ℝ n f x)
    (hkn : k + 1 ≤ n) : ContDiffAt ℝ k (L u f) x := by
  have hk : k ≤ n := (le_self_add ..).trans hkn
  rw [h.eq]
  exact (contDiffAt_advect (hu.of_le hk) hf hkn).add
    (contDiffAt_bil_apply (hf := (contDiffAt_jacobian hu hkn)) Z (hf.of_le hk))

theorem _root_.OAI.Analysis.VectorCalculus.contDiff_trAdv (hu : ContDiff ℝ n u)
    (hf : ContDiff ℝ n f) (hkn : k + 1 ≤ n) :
    ContDiff ℝ k (L u f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_trAdv (hu := hu.contDiffAt) h hf.contDiffAt hkn

theorem iteratedPartialDeriv (is : List (Fin d)) (hu : ContDiffAt ℝ (is.length + 1) u x)
    (hf : ContDiffAt ℝ (is.length + 1) f x) :
    iteratedPartialDeriv is (L u f) x = ∑ b, L (iteratedPartialDeriv (pdLeft is b) u)
      (iteratedPartialDeriv (pdRight is b) f) x := by
  have hu' := hu.of_le (le_self_add ..)
  have hf' := hf.of_le (le_self_add ..)
  rw [h.eq]
  unfold trAdv
  rw [iteratedPartialDeriv_add is (contDiffAt_advect hu' hf le_rfl)
    (contDiffAt_bil_apply (hf := (contDiffAt_jacobian hu le_rfl)) Z hf'),
    iteratedPartialDeriv_advect is hu' hf, iteratedPartialDeriv_bil is Z
      (contDiffAt_jacobian hu le_rfl) hf', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by
    rw [jacobian_op.iteratedPartialDeriv_comm _ (hu.of_le
      (add_le_add_left (Nat.cast_le.mpr (pdLeft_sublist is b).length_le) _))]

theorem partialDeriv (i : Fin d) (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (L u f) x = L (partialDeriv i u) f x + L u (partialDeriv i f) x := by
  refine (h.iteratedPartialDeriv [i] (by norm_num; exact hu) (by norm_num; exact hf)).trans ?_
  refine (sum_pdSplit_cons (fun a b => L (VectorCalculus.iteratedPartialDeriv a u)
    (VectorCalculus.iteratedPartialDeriv b f) x) i []).trans ?_
  simp [pdLeft, pdRight, iteratedPartialDeriv_cons]

end IsTrAdv

/-! ## Smooth families -/

section

open Function
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {u : P → V d → V d 𝕜} {f : P → V d → E}
  {p : P} {x : V d} {k n : WithTop ℕ∞}

variable {L : (V d → V d 𝕜) → (V d → E) → V d → E}
  {Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E}

theorem contDiffAt_uncurry_trAdv (h : IsTrAdv L Z)
    (hu : ContDiffAt ℝ n (uncurry u) (p, x)) (hf : ContDiffAt ℝ n (uncurry f) (p, x))
    (hkn : k + 1 ≤ n) :
    ContDiffAt ℝ k (uncurry (fun q => L (u q) (f q))) (p, x) := by
  have hk : k ≤ n := (le_self_add ..).trans hkn
  have ha : ContDiffAt ℝ k (uncurry (fun q => advect (u q) (f q))) (p, x) :=
    ContDiffAt.sum (s := Finset.univ) fun i _ =>
      (contDiffAt_vec_coord (hu.of_le hk) i).smul (contDiffAt_uncurry_partialDeriv hf i hkn)
  rw [h.eq]
  exact ha.add (contDiffAt_bil_apply (hf := (jacobian_op.uncurry hu hkn)) Z (hf.of_le hk))

theorem contDiff_uncurry_trAdv (h : IsTrAdv L Z)
    (hu : ContDiff ℝ n (uncurry u)) (hf : ContDiff ℝ n (uncurry f))
    (hkn : k + 1 ≤ n) :
    ContDiff ℝ k (uncurry (fun q => L (u q) (f q))) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_uncurry_trAdv
    (hu := hu.contDiffAt) h hf.contDiffAt hkn

end

/-! ## Lie identities -/

section
variable {u v : V d → V d 𝕜} {x : V d}

theorem lieBracket_skew (u v : V d → V d 𝕜) : lieBracket u v = -lieBracket v u :=
  funext fun _ => (neg_sub ..).symm

@[simp] theorem lieBracket_self (u : V d → V d 𝕜) : lieBracket u u = 0 :=
  funext fun _ => sub_self _

theorem lieOne_grad (hu : DifferentiableAt ℝ u x) {f : V d → 𝕜} (hf : ContDiffAt ℝ 2 f x) :
    lieOne u (grad f) x = grad (advect u f) x := by rw [lieOne, grad_advect hu hf, add_comm]

theorem coordDivergence_lieBracket (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    coordDivergence (lieBracket u v) x = advect u
      (coordDivergence v) x - advect v (coordDivergence u) x := by
  have du := hu.differentiableAt (by norm_num)
  have dv := hv.differentiableAt (by norm_num)
  unfold lieBracket
  rw [coordDivergence_op.sub (differentiableAt_advect du hv) (differentiableAt_advect dv hu),
    coordDivergence_advect du hv, coordDivergence_advect dv hu, mtrace_mul]
  abel

theorem lieTwo_of_coordDivergence_zero (hu : coordDivergence u x = 0) (v : V d → V d 𝕜) :
    lieTwo u v x = lieBracket u v x := by rw [lieTwo, hu, zero_smul, add_zero]

theorem coordDivergence_lieTwo (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    coordDivergence (lieTwo u v) x = advect u (coordDivergence v) x +
      coordDivergence u x * coordDivergence v x := by
  have dd := (contDiffAt_coordDivergence hu (k := 1) (by norm_num)).differentiableAt one_ne_zero
  have dv := hv.differentiableAt (by norm_num)
  have db := (contDiffAt_trAdv (hu := hu) lieBracket_op hv (k := 1)
    (by norm_num)).differentiableAt one_ne_zero
  unfold lieTwo
  rw [coordDivergence_op.add db (dd.fun_smul dv),
    coordDivergence_lieBracket hu hv, coordDivergence_smul dd dv]
  abel

/-- Naturality of pairing a covector with a vector. -/
theorem lie_pair (w : V d → V d 𝕜) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dot (lieOne w u x) (v x) + dot (u x) (lieBracket w v x) =
      advect w (fun y => dot (u y) (v y)) x := by
  rw [lieOne, lieBracket, dot_add_left, dot_transp, dot_sub_right, ← advect_eq_jacobian]
  refine Eq.trans ?_ (advect_bil w (dotCLM 𝕜) hu hv).symm
  simp only [dotCLM_apply]
  abel

end

/-! ## Complexification -/

section

variable (𝕜)

theorem ofRealVec_advect (u v : V d → V d) (x : V d) :
    ofRealVec 𝕜 (advect u v x) =
      advect (fun y => ofRealVec 𝕜 (u y)) (fun y => ofRealVec 𝕜 (v y)) x := by
  rw [advect_eq_jacobian, advect_eq_jacobian, jacobian_ofRealVec, ofRealMat_ofRealVec]

theorem lieBracket_ofRealVec (u v : V d → V d) (x : V d) :
    lieBracket (fun y => ofRealVec 𝕜 (u y)) (fun y => ofRealVec 𝕜 (v y)) x =
      ofRealVec 𝕜 (lieBracket u v x) := by
  simp only [lieBracket, map_sub, ofRealVec_advect]

theorem lieOne_ofRealVec (u v : V d → V d) (x : V d) :
    lieOne (fun y => ofRealVec 𝕜 (u y)) (fun y => ofRealVec 𝕜 (v y)) x =
      ofRealVec 𝕜 (lieOne u v x) := by
  rw [lieOne, lieOne, jacobian_ofRealVec, ← ofRealMat_transp, ofRealMat_ofRealVec,
    map_add, ofRealVec_advect]

theorem lieTwo_ofRealVec (u v : V d → V d) (x : V d) :
    lieTwo (fun y => ofRealVec 𝕜 (u y)) (fun y => ofRealVec 𝕜 (v y)) x =
      ofRealVec 𝕜 (lieTwo u v x) := by
  simp [lieTwo, lieBracket_ofRealVec, coordDivergence_ofRealVec]

end

/-! ## Curl -/

variable {x : R3} {u v : R3 → V 3 𝕜}

theorem lieOne_eq (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    lieOne u v x = cross (curl v x) (u x) + grad (fun y => dot (u y) (v y)) x := by
  rw [lieOne, cross_curl, grad_dot hu hv, advect_eq_jacobian]
  abel

theorem lieTwo_eq (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    lieTwo u v x = curl (fun y => cross (v y) (u y)) x + coordDivergence v x • u x := by
  rw [lieTwo, lieBracket, curl_cross hv hu, sub_add_cancel]

theorem neg_lieTwo_of_coordDivergence_zero (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (h : coordDivergence v x = 0) :
    -lieTwo u v x = curl (fun y => cross (u y) (v y)) x := by
  rw [lieTwo, lieBracket, curl_cross hu hv, h, zero_smul]
  abel

theorem curl_lieOne (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    curl (lieOne u v) x = lieTwo u (curl v) x := by
  apply curl_of_cross_grad (hu.differentiableAt (by norm_num)) hv (contDiffAt_dot hu hv)
  filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with y hy hz
  exact lieOne_eq (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))

end VectorCalculus

end

end OAI.Analysis
