module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import OAI.NumberTheory.Langlands.Arch.Boundary.Algebra
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.Langlands.SchwartzAffine
import OAI.Analysis.Langlands.SchwartzCurve
import OAI.Analysis.Langlands.ZeroCutoff
import OAI.NumberTheory.Langlands.AddCharacter.AddCharacterLog
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Vanishing on the boundary

Main result `Whittaker.vanish`: a distribution on rectangular matrices with
local Whittaker equivariance for tests supported in a compact set, and vanishing
there when the leading columns are independent, must vanish there. This is a key
ingredient for Whittaker uniqueness on archimedean GL(n) principal series.

-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands

/-!
## Differential covariance under shears
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped SchwartzMap ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma alg_extension (T : 𝓢(E, ℂ) →L[ℂ] ℂ) :
    ∃ S : (E → ℂ) →ₗ[ℂ] ℂ, ∀ f : 𝓢(E, ℂ), S f = T f := by
  let L : 𝓢(E, ℂ) →ₗ[ℂ] (E → ℂ) := ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hinj : Function.Injective L := DFunLike.coe_injective
  obtain ⟨R,hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨T.toLinearMap.comp R, fun f => congrArg T (DFunLike.congr_fun hR f)⟩

variable {s : Set E}

/-- Schwartz test of a smooth function supported in a compact set. -/
def Test.toSchwartz {f : E → ℂ} (hf : Test s f) (hs : IsCompact s) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (hs.of_isClosed_subset (isClosed_tsupport _) hf.2) hf.1

variable (L : E →L[ℝ] E) (hL : ∀ x, L (L x) = 0)

private lemma Test.velocity {f : E → ℂ} (hf : Test s f) :
    Test s (fun x => fderiv ℝ f x (L x)) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply L.contDiff,
    Set.Subset.trans ?_ ((tsupport_fderiv_subset ℝ).trans hf.2)⟩
  refine closure_mono fun x hx h => hx ?_
  simp [h]

include hL

private def sh (t : ℝ) : E ≃L[ℝ] E where
  toFun x := x + t • L x
  invFun x := x - t • L x
  left_inv x := by simp [hL]
  right_inv x := by simp [hL]
  map_add' _ _ := by simp [smul_add]; abel
  map_smul' r x := by simp [smul_add, smul_comm t r]

private def push (f : 𝓢(E, ℂ)) (t : ℝ) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (sh L hL t) f

private lemma push_zero (f : 𝓢(E, ℂ)) : push L hL f 0 = f := by
  ext x
  change f (x + (0:ℝ) • L x) = f x
  simp

variable [FiniteDimensional ℝ E]

private lemma continuous_push (f : 𝓢(E, ℂ)) : Continuous (push L hL f) := by
  have hc : Continuous (fun t => (sh L hL t : E →L[ℝ] E)) := by
    change Continuous fun t : ℝ => ContinuousLinearMap.id ℝ E + t • L
    fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    tendsto_schwartz_comp_equiv (hc.tendsto t) tendsto_const_nhds

/-- Differentiate local distributional equivariance under an affine shear. -/
lemma deriv_shear (hs : IsCompact s) {T : 𝓢(E, ℂ) →L[ℂ] ℂ} {ψ : ℝ → ℂ} {l : ℂ}
    (hd : HasDerivAt ψ l 0)
    (ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ f g : 𝓢(E, ℂ), tsupport f ⊆ s →
      (∀ x, g x = f (x + t • L x)) → T g = ψ t * T f)
    {S : (E → ℂ) →ₗ[ℂ] ℂ} (he : ∀ f : 𝓢(E, ℂ), S f = T f)
    {f : E → ℂ} (hf : Test s f) :
    S (fun x => fderiv ℝ f x (L x)) = l * S f := by
  let g := hf.toSchwartz hs
  let v := (hf.velocity L).toSchwartz hs
  change S v = l * S g
  rw [he, he]
  have hpt (t : ℝ) (x : E) :
      HasDerivAt (fun b => push L hL g b x) (push L hL v t x) t := by
    change HasDerivAt (fun b => f (x + b • L x)) (fderiv ℝ f _ (L (x + t • L x))) t
    rw [map_add, map_smul, hL, smul_zero, add_zero]
    have ha : HasDerivAt (fun b => x + b • L x) (L x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (L x)).const_add x
    exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ha
  have h : HasDerivAt (fun b => T (push L hL g b)) (T (push L hL v 0)) 0 :=
    hasDerivAt_schwartz_clm (fun x t => hpt t x) (continuous_push L hL v)
      (T.restrictScalars ℝ) 0
  rw [push_zero] at h
  apply h.unique
  exact (hd.mul_const (T g)).congr_of_eventuallyEq
    (ht.mono fun t ht' => ht' g (push L hL g t) hf.2 (fun _ => rfl))

end OAI.NumberTheory.Langlands.Arch.Boundary

/-!
## Deriving covariance from Whittaker-equivariance
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open MGL
open scoped SchwartzMap ContDiff Topology Matrix.Norms.Elementwise

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]
  {m n : ℕ} (s : Set (M m n K)) (ψ : AddCharacter K)
  (T : 𝓢(M m n K, ℂ) →L[ℂ] ℂ)

/-- Local Whittaker equivariance near the identity, for tests supported inside `s`. -/
def Whittaker : Prop :=
  ∀ᶠ u in 𝓝 (1 : unip n K), ∀ f g : 𝓢(M m n K, ℂ), tsupport f ⊆ s →
    (∀ x, g x = f (x * u.1.val)) → T g = ψ.whit u * T f


variable {s ψ T} [FiniteDimensional ℝ K]
  {l : K →ₗ[ℝ] ℝ}
  (hl : ∀ a, HasDerivAt (fun t : ℝ => (ψ (t • a) : ℂ)) (Complex.I * l a) 0)
  (ht : Whittaker s ψ T) (hs : IsCompact s)
  {S : (M m n K → ℂ) →ₗ[ℂ] ℂ} (he : ∀ f : 𝓢(M m n K, ℂ), S f = T f)

include hl ht hs he

private lemma root_deriv {i j : Fin n} (h : i < j) (a : K)
    {f : M m n K → ℂ} (hf : Test s f) :
    S (fun x => fderiv ℝ f x (x * Matrix.single i j a)) =
      Complex.I * l (if i.val+1 = j.val then a else 0) * S f := by
  let L : M m n K →ₗ[ℝ] M m n K :=
    { toFun := fun x => x * Matrix.single i j a
      map_add' := fun _ _ => Matrix.add_mul ..
      map_smul' := fun _ _ => Matrix.smul_mul .. }
  have hL (x) : L (L x) = 0 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h.ne', Matrix.mul_zero]
  refine deriv_shear L.toContinuousLinearMap hL hs (hl _) ?_ he hf
  let v (t : ℝ) : unip n K := ⟨_, root_mem_unip h (t • a)⟩
  have hv : Filter.Tendsto v (𝓝 0) (𝓝 1) := by
    have h0 : v 0 = 1 := Subtype.ext (by simp [v])
    rw [← h0]
    have hc : Continuous v := ((continuous_root h.ne).comp
      (continuous_id'.smul continuous_const)).subtype_mk _
    exact hc.tendsto 0
  filter_upwards [hv.eventually ht] with t ht'
  intro g g' hg hh
  rw [ht' g g' hg, ψ.whit_apply, simpleSum_root]
  · split <;> simp
  intro x
  rw [hh, val_root, Matrix.transvection, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.smul_single, Matrix.mul_smul]
  rfl

/-- Differential covariance via elementary roots. -/
lemma Whittaker.rectCovariant : RectCovariant s S l := by
  intro j h u f hf
  let k : Fin n := ⟨j+1, h⟩
  let A i : Matrix (Fin n) (Fin n) K :=
    Matrix.single (Fin.castLE h.le i) k (u i)
  have hm (x : M m n K) : colEmb k (mix h.le x u) = ∑ i, x * A i := by
    ext r b
    rw [colEmb_apply, Matrix.sum_apply]
    split
    · subst b
      simp_rw [A, Matrix.mul_single_apply_same]
      rfl
    · next hb =>
      simp_rw [A, Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
      simp
  have hsum : (fun x : M m n K => fderiv ℝ f x (colEmb k (mix h.le x u))) =
      ∑ i, fun x => fderiv ℝ f x (x * A i) := by
    ext
    rw [hm, map_sum, Finset.sum_apply]
  have hi (i : Fin (j+1)) : Fin.castLE h.le i < k := i.isLt
  refine (congrArg S hsum).trans ?_
  unfold A
  rw [map_sum, Finset.sum_eq_single (Fin.last j)]
  · rw [root_deriv hl ht hs he (hi _) _ hf]; simp [k]
  · intro i _ hne
    have hne' : (Fin.castLE h.le i).val + 1 ≠ k.val := by
      change i.val + 1 ≠ j + 1
      exact fun he => hne (Fin.ext (Nat.succ.inj he))
    rw [root_deriv hl ht hs he (hi _) _ hf, ite_eq_right hne']
    simp
  · simp

end OAI.NumberTheory.Langlands.Arch.Boundary

/-!
## Starting the descent

A smooth scalar multiplier whose nonvanishing locus supports no detection
acts nilpotently. Indeed test functions divisible by a sufficiently high
power are approximable off the zero set to sufficiently high order.
-/

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped SchwartzMap ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E}

private lemma nil_of_vanish (hs : IsCompact s)
    {T : 𝓢(E, ℂ) →L[ℂ] ℂ} {S : (E → ℂ) →ₗ[ℂ] ℂ} (he : ∀ f : 𝓢(E, ℂ), S f = T f)
    {p : E → ℂ} (hp : ContDiff ℝ ∞ p)
    (hv : ∀ f : 𝓢(E, ℂ), tsupport f ⊆ s ∩ {x | p x ≠ 0} → T f = 0) :
    Nil s S p := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨n,hn⟩ := exists_nat_gt C
  let q x := schwartzCutoff n x • p x
  have hq : Function.HasTemperateGrowth q :=
    (schwartzCutoff_hasCompactSupport n).smul_right.hasTemperateGrowth
      ((schwartzCutoff_contDiff n).smul hp)
  have eq x (hx : x ∈ s) : q x = p x := by
    have : ‖x‖ ≤ (n:ℝ) := (hC x hx).trans hn.le
    simp [q, schwartzCutoff_eq_one n x (by linarith)]
  obtain ⟨d,B,hB,h⟩ := clm_norm_le_schwartzBound (T.restrictScalars ℝ)
  refine ⟨d+1, fun f hf => ?_⟩
  let f' := hf.toSchwartz hs
  have hh : Test s (p^(d+1) * f) := hf.mul (hp.pow _)
  let g := hh.toSchwartz hs
  have hg x : g x = q x ^ (d+1) • f' x := by
    change p x ^ (d+1) * f x = _ * f x
    by_cases hx : f x = 0
    · simp [hx]
    rw [eq x (hf.2 (subset_closure hx))]
  refine (he g).trans ?_
  by_contra hz
  obtain ⟨v, -, hsupp, hd⟩ :=
    schwartz_approx_off_zero hq hg (Nat.lt_succ_self d) (div_pos (norm_pos_iff.mpr hz) hB)
  have hzv : T v = 0 := hv v fun x hx => by
    have hx' := hh.2 (hsupp hx).1
    exact ⟨hx', fun he => (hsupp hx).2 ((eq x hx').trans he)⟩
  have : ‖T (g-v)‖ < ‖T g‖ := (h _).trans_lt ((lt_div_iff₀' hB).mp hd)
  simp [hzv] at this


end OAI.NumberTheory.Langlands.Arch.Boundary

namespace OAI.NumberTheory.Langlands.Arch.Boundary

open scoped SchwartzMap Matrix.Norms.Elementwise

variable {K : Type} [NormedField K] {m n : ℕ}

private lemma minor_zero (h : m ≤ n) (x : M m n K) (hx : minor h id x = 0)
    (r : Fin m → Fin m) : minor h r x = 0 := by
  rw [minor, ← Matrix.one_mul x, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.det_mul]
  exact mul_eq_zero_of_right _ hx

variable [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

/-- A distribution with local Whittaker equivariance cannot live on the boundary. -/
theorem Whittaker.vanish (h : m < n) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {s : Set (M m n K)} {T : 𝓢(M m n K, ℂ) →L[ℂ] ℂ}
    (ht : Whittaker s ψ T) (hs : IsCompact s)
    (hv : ∀ f : 𝓢(M m n K, ℂ),
      tsupport f ⊆ s ∩ {x | minor h.le id x ≠ 0} → T f = 0)
    {f : 𝓢(M m n K, ℂ)} (hf : tsupport f ⊆ s) : T f = 0 := by
  obtain ⟨S,he⟩ := alg_extension T
  have hl : ψ.logLinear.toLinearMap ≠ 0 := by
    intro hz
    have h' := DFunLike.congr_fun hz
    exact hψ (ψ.logLinear_zero.mp (ContinuousLinearMap.ext h'))
  rw [← he]
  refine MinorNil.vanish hl (Whittaker.rectCovariant ψ.hasDerivAt_smul ht hs he) h ?_
    ⟨f.smooth _,hf⟩
  intro r L
  apply nil_of_vanish hs he
  · exact Complex.ofRealCLM.contDiff.comp
      (L.toContinuousLinearMap.contDiff.comp (contDiff_minor _ _))
  intro g hg
  refine hv g fun x hx => ⟨(hg hx).1, fun hz => (hg hx).2 ?_⟩
  rw [minor_zero _ x hz, map_zero, Complex.ofReal_zero]

end OAI.NumberTheory.Langlands.Arch.Boundary
