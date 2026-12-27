module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Fourier

/-! A Fredholm alternative on an inner-product (possibly incomplete) space.

Application: the pre-Hilbert space of smooth forms with L² inner product,
on a compact manifold; a Dirac operator reduced to regularity and sequential
compactness statements.

This proof uses no Sobolev norms, and asks for regularity and compactness only
with bounds for all formal D-derivatives.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Filter
open scoped Topology InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]

/-- Bounded distributions with all formal D derivatives bounded
are represented; weak-null sequences of them, with uniform bounds in
each order, in fact converge in norm. -/
public structure RegCompact (D : Module.End ℂ T) : Prop where
  sym : D.IsSymmetric
  rep (U : T →ₗ[ℂ] ℂ)
    (bd : ∀ k : ℕ, ∃ C, ∀ v, ‖U ((D^k) v)‖ ≤ C * ‖v‖) :
    ∃ u, ∀ v, U v = ⟪u,v⟫_ℂ
  compact (U : ℕ → T →ₗ[ℂ] ℂ)
    (bd : ∀ k : ℕ, ∃ C, ∀ n v, ‖U n ((D^k) v)‖ ≤ C * ‖v‖)
    (lim : ∀ v, Tendsto (fun n ↦ U n v) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v, ‖U n v‖ ≤ ε * ‖v‖

namespace RegCompact

variable {D : Module.End ℂ T} (h : RegCompact D)

private lemma seq (h : ¬ FiniteDimensional ℂ T) : ∃ u : ℕ → T, Orthonormal ℂ u := by
  let b := Module.Free.chooseBasis ℂ T
  let : Infinite (Module.Free.ChooseBasisIndex ℂ T) :=
    not_finite_iff_infinite.mp (fun _ ↦ h (Module.Finite.of_basis b))
  exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal <|
    b.linearIndependent.comp _ (Infinite.natEmbedding _).injective⟩

include h in
public lemma ker_fin : FiniteDimensional ℂ (LinearMap.ker D) := by
  by_contra hn
  obtain ⟨y,hy⟩ := seq hn
  let u := fun n ↦ (y n).val
  have hu : Orthonormal ℂ u := hy
  let U := fun n ↦ innerₛₗ ℂ (u n)
  have hlim v : Tendsto (fun n ↦ U n v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [U] using (hu.inner_products_summable v).tendsto_atTop_zero.sqrt
  have hbd (k : ℕ) : ∃ C, ∀ n v, ‖U n ((D^k) v)‖ ≤ C * ‖v‖ := by
    cases k with
    | zero =>
      refine ⟨1,fun n v ↦ ?_⟩
      rw [pow_zero,Module.End.one_apply,← hu.1 n]
      exact norm_inner_le_norm _ _
    | succ k =>
      refine ⟨0,fun n v ↦ ?_⟩
      change ‖⟪u n, _⟫_ℂ‖ ≤ _
      rw [pow_succ',Module.End.mul_apply,← h.sym _ _, (show D (u n)=0 from (y n).property)]
      simp
  obtain ⟨n,hn⟩ := (h.compact U hbd hlim (1/2) (by norm_num)).exists
  specialize hn (u n)
  rw [hu.1,show U n (u n) = 1 from ?_] at hn
  · norm_num at hn
  change ⟪u n,u n⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,hu.1]; simp

include h in
/-- Weak solutions to the resolvent equation. We immediately projectivize:
solve for a pair `(a,U)` of norm 1. -/
private lemma resolvent (f : T) (t : ℂ) (ht : 0 < t.im) :
    ∃ (a : ℂ) (U : T →L[ℂ] ℂ), ‖a‖ + ‖U‖ = 1 ∧
      ∀ v, U (D v) + t * U v = a * ⟪f,v⟫_ℂ := by
  let A := D + t • 1
  have mono (v) : t.im * ‖v‖ ≤ ‖A v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
    have i : (⟪v,D v⟫_ℂ).im = 0 := h.sym.im_inner_self_apply _
    calc
      _ = (⟪v,A v⟫_ℂ).im := by
        simp only [A,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
          inner_add_right,inner_smul_right,Complex.add_im,i,inner_self_eq_norm_sq_to_K]
        simp [sq]
        ring
      _ ≤ _ := (Complex.im_le_norm _).trans (norm_inner_le_norm _ _)
  have bd (v) : ‖⟪f,v⟫_ℂ‖ ≤ ‖f‖ * t.im⁻¹ * ‖A v‖ := by
    rw [mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ ht).mpr (mono v)) (norm_nonneg _))
  obtain ⟨U,hU,-⟩ := factor_bound (innerₛₗ ℂ f) A (by positivity) bd
  let a : ℂ := ↑((1+‖U‖)⁻¹:ℝ)
  refine ⟨a,a • U,?_,fun v ↦ ?_⟩
  · rw [norm_smul,show ‖a‖=(1+‖U‖)⁻¹ by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    field_simp
  · change _ + _ = _ * innerₛₗ ℂ f v
    rw [← hU v]
    simp [A]
    ring

private lemma ultra_num (L : Ultrafilter ℕ) (z : ℕ → ℂ) (B : ℝ) (hb : ∀ n, ‖z n‖ ≤ B) :
    ∃ w, Tendsto z (L:Filter ℕ) (𝓝 w) := by
  have he := (isCompact_closedBall (0:ℂ) B).ultrafilter_le_nhds (L.map z)
  have h : Metric.closedBall 0 B ∈ ((L.map z : Ultrafilter ℂ) : Filter ℂ) :=
    show ∀ᶠ n in (L:Filter ℕ), z n ∈ Metric.closedBall 0 B from
      Eventually.of_forall fun n ↦ by simpa [Metric.mem_closedBall] using hb n
  obtain ⟨w,-,hw⟩ := he (le_principal_iff.mpr h)
  exact ⟨w,hw⟩

include h in
private lemma ultra_vec (L : Ultrafilter ℕ) (U : ℕ → T →ₗ[ℂ] ℂ)
    (bd : ∀ k : ℕ, ∃ C, ∀ n v, ‖U n ((D^k) v)‖ ≤ C * ‖v‖) :
    ∃ u, ∀ v, Tendsto (fun n ↦ U n v) (L:Filter ℕ) (𝓝 ⟪u,v⟫_ℂ) := by
  obtain ⟨C,hC⟩ := bd 0
  simp only [pow_zero,Module.End.one_apply] at hC
  choose w hw using fun v ↦ ultra_num L (fun n ↦ U n v) _ (fun n ↦ hC n v)
  let W : T →ₗ[ℂ] ℂ :=
    { toFun := w
      map_add' := fun a b ↦ tendsto_nhds_unique (hw _) (by
        simpa only [map_add] using (hw a).add (hw b))
      map_smul' := fun c a ↦ tendsto_nhds_unique (hw _) (by
        simpa only [map_smul,RingHom.id_apply] using (hw a).const_smul c) }
  obtain ⟨u,hu⟩ := h.rep W (fun k ↦ (bd k).imp fun _ hb v ↦
    le_of_tendsto' (hw _).norm (fun n ↦ hb n v))
  exact ⟨u, fun v ↦ by rw [← hu]; exact hw v⟩

private lemma slopes : ∃ t : ℕ → ℂ, (∀ n, 0 < (t n).im) ∧ (∀ n, ‖t n‖ ≤ 1) ∧
    Tendsto t atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n ↦ 1/((n:ℝ)+1)
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun n ↦ (f n:ℂ) * Complex.I,fun n ↦ ?_,fun n ↦ ?_,?_⟩
  · simpa using (show 0 < f n from by unfold f; positivity)
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    unfold f
    rw [Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    simp
  · simpa [f] using (Complex.continuous_ofReal.tendsto' _ _ rfl |>.comp h).mul_const Complex.I

include h in
public theorem range_eq : LinearMap.range D = (LinearMap.ker D)ᗮ := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩ x (hx : D x = 0)
    rw [← h.sym x v,hx,inner_zero_left]
  intro f hf
  by_contra bad
  obtain ⟨t,pos,bnd,lim⟩ := slopes
  choose a U h1 eqn using fun n ↦ h.resolvent f (t n) (pos n)
  have ab n : ‖a n‖ ≤ 1 := by rw [← h1 n]; exact le_add_of_nonneg_right (norm_nonneg _)
  have Ub n : ‖U n‖ ≤ 1 := by rw [← h1 n]; exact le_add_of_nonneg_left (norm_nonneg _)
  have orth n v (hv : D v = 0) : U n v = 0 := by
    have et : t n ≠ 0 := by intro e; simpa [e] using pos n
    have hx := (Submodule.mem_orthogonal' _ _).mp hf v hv
    simpa [hv,hx,et] using eqn n v
  have bd (k : ℕ) : ∃ C, ∀ n v, ‖U n ((D^k) v)‖ ≤ C * ‖v‖ := by
    induction k with
    | zero =>
      refine ⟨1,fun n v ↦ ?_⟩
      rw [pow_zero,Module.End.one_apply]
      exact ((U n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (Ub n) (norm_nonneg _))
    | succ k ih =>
      obtain ⟨C,hC⟩ := ih
      refine ⟨‖(D^k) f‖ + C,fun n v ↦ ?_⟩
      rw [pow_succ',Module.End.mul_apply, eq_sub_of_add_eq (eqn _ _), ← h.sym.pow k _ _]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,add_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (ab n)).trans (norm_inner_le_norm _ _))
        ((mul_le_of_le_one_left (norm_nonneg _) (bnd n)).trans (hC n v))
  -- Any weak cluster point gives a scalar multiple of f in range, hence vanishes.
  have weak (L : Ultrafilter ℕ) (hL : (L:Filter ℕ) ≤ atTop) :
      Tendsto a (L:Filter ℕ) (𝓝 0) ∧
      ∀ v, Tendsto (fun n ↦ U n v) (L:Filter ℕ) (𝓝 0) := by
    obtain ⟨b,hb⟩ := ultra_num L a 1 ab
    obtain ⟨u,hu⟩ := h.ultra_vec L (fun n ↦ (U n).toLinearMap) bd
    change ∀ v, Tendsto (fun n ↦ U n v) _ _ at hu
    have e : D u = starRingEnd ℂ b • f := by
      apply ext_inner_right ℂ
      intro v
      rw [h.sym u v,inner_smul_left,starRingEnd_self_apply]
      have he := (hu (D v)).add ((lim.mono_left hL).mul (hu v))
      simp only [eqn,zero_mul,add_zero] at he
      exact tendsto_nhds_unique he (hb.mul_const _)
    have z : b = 0 := by
      by_contra nb
      have nz : starRingEnd ℂ b ≠ 0 := by simpa
      exact bad ⟨(starRingEnd ℂ b)⁻¹ • u, by rw [map_smul,e,inv_smul_smul₀ nz]⟩
    subst b
    simp only [map_zero,zero_smul] at e
    have z : u = 0 :=
      inner_self_eq_zero (𝕜 := ℂ) |>.mp <|
        tendsto_nhds_unique (hu u) (by simp_rw [fun n ↦ orth n u e]; exact tendsto_const_nhds)
    subst u
    exact ⟨hb,fun v ↦ by simpa using hu v⟩
  have la : Tendsto a atTop (𝓝 0) := (tendsto_iff_ultrafilter ..).mpr fun L hL ↦ (weak L hL).1
  have lU := h.compact (fun n ↦ (U n).toLinearMap) bd
    (fun v ↦ (tendsto_iff_ultrafilter ..).mpr fun L hL ↦ (weak L hL).2 v)
    (1/2) (by norm_num)
  have ea : ∀ᶠ n in atTop, ‖a n‖ < 1/2 :=
    la.norm.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n,an,un⟩ := (ea.and lU).exists
  have un' : ‖U n‖ ≤ 1/2 := (U n).opNorm_le_bound (by norm_num) un
  linarith [h1 n]

end RegCompact

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Abbreviating: finite-dimensional kernel and module splits as kernel plus range. -/
public structure Split (d : Module.End ℂ M) : Prop where
  ker_fin : FiniteDimensional ℂ (LinearMap.ker d)
  short {x} : d (d x) = 0 → d x = 0
  divide (x) : ∃ y, d (d y) = d x

public lemma RegCompact.split {D : Module.End ℂ T} (h : RegCompact D) : Split D where
  ker_fin := h.ker_fin
  short {x} hx := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [h.sym x (D x),hx,inner_zero_right]
  divide x := by
    have := h.ker_fin
    have hx : x ∈ LinearMap.ker D ⊔ LinearMap.range D := by
      rw [h.range_eq, (LinearMap.ker D).isCompl_orthogonal.sup_eq_top]
      trivial
    obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨z, by rw [map_add,LinearMap.mem_ker.mp hy,zero_add]⟩

namespace Split

variable {d : Module.End ℂ M} (h : Split d)
include h

public lemma square : Split (d*d) where
  ker_fin := by
    have : LinearMap.ker (d*d) = LinearMap.ker d := by
      ext x; change d (d x) = 0 ↔ d x = 0
      exact ⟨h.short,fun a ↦ by rw [a,map_zero]⟩
    rw [this]
    exact h.ker_fin
  short hx := h.short (h.short hx)
  divide x := by
    obtain ⟨y,hy⟩ := h.divide x
    obtain ⟨z,hz⟩ := h.divide y
    exact ⟨z, by simp only [Module.End.mul_apply]; rw [hz,hy]⟩

public lemma transfer {N : Type*} [AddCommGroup N] [Module ℂ N]
    (d' : Module.End ℂ N) (e : N ≃ₗ[ℂ] M)
    (he : ∀ x, e (d' x) = d (e x)) : Split d' where
  ker_fin := by
    have := h.ker_fin
    let f : LinearMap.ker d' →ₗ[ℂ] LinearMap.ker d := e.toLinearMap.restrict (by
      intro x hx; change d (e x) = 0; rw [← he,LinearMap.mem_ker.mp hx,map_zero])
    exact FiniteDimensional.of_injective f (fun _ _ eq ↦ Subtype.ext
      (e.injective (congrArg Subtype.val eq)))
  short hx := by
    apply e.injective
    rw [he,map_zero]
    exact h.short (by rw [← he,← he,hx,map_zero])
  divide x := by
    obtain ⟨y,hy⟩ := h.divide (e x)
    exact ⟨e.symm y, e.injective (by rw [he,he,he, e.apply_symm_apply y, hy])⟩

private lemma unique (x) :
    ∃! y, d (d y) = d x ∧ y ∈ LinearMap.range d := by
  obtain ⟨y,hy⟩ := h.divide x
  obtain ⟨z,hz⟩ := h.divide y
  have he : d (d (d z)) = d x := by rw [hz,hy]
  refine ⟨d z,⟨he,z,rfl⟩,?_⟩
  rintro _ ⟨hh,t,rfl⟩
  rw [← sub_eq_zero, ← map_sub]
  exact h.short (h.short (by rw [map_sub,map_sub,map_sub,hh,he,sub_self]))

private def g (h : Split d) (x) := (h.unique x).exists.choose

private lemma g_spec (x) :
    d (d (g h x)) = d x ∧ g h x ∈ LinearMap.range d :=
  (h.unique x).exists.choose_spec

private lemma g_eq {x y} (he : d (d y) = d x) (hm : y ∈ LinearMap.range d) :
    g h x = y :=
  (h.unique x).unique (h.g_spec x) ⟨he,hm⟩

/-- Partial inverse. -/
public def green (h : Split d) : Module.End ℂ M where
  toFun := g h
  map_add' x y := h.g_eq
    (by rw [map_add,map_add,(h.g_spec _).1,(h.g_spec _).1,map_add])
    (add_mem (h.g_spec _).2 (h.g_spec _).2)
  map_smul' a x := h.g_eq
    (by rw [map_smul,map_smul,(h.g_spec _).1,map_smul]; rfl)
    (Submodule.smul_mem _ _ (h.g_spec _).2)

/-- Kernel projection along range. -/
public def proj (h : Split d) : Module.End ℂ M :=
  1 - d * h.green

public lemma proj_def (x) : h.proj x = x - d (h.green x) := by rfl

public lemma map_green (f : M → M) (hf : ∀ x, f (d x) = d (f x)) (x) :
    f (h.green x) = h.green (f x) := by
  symm
  change g h (f x) = f (g h x)
  refine h.g_eq (by rw [← hf, ← hf, (h.g_spec _).1, hf]) ?_
  obtain ⟨v,hv⟩ := (h.g_spec x).2
  exact ⟨_, (hf v).symm.trans (congrArg f hv)⟩

public lemma map_proj {F : Type*} [FunLike F M M] [AddMonoidHomClass F M M]
    (f : F) (hf : ∀ x, f (d x) = d (f x)) (x) :
    f (h.proj x) = h.proj (f x) := by
  rw [proj_def, proj_def, map_sub, hf, h.map_green f hf]

public lemma d_proj (x) : d (h.proj x) = 0 := by
  rw [proj_def, map_sub]
  exact sub_eq_zero.mpr (h.g_spec x).1.symm

public lemma proj_d (x) : h.proj (d x) = 0 := by
  rw [← h.map_proj d (fun _ ↦ rfl), d_proj]

public lemma proj_ker {x} (hx : d x = 0) : h.proj x = x := by
  rw [proj_def, h.map_green d (fun _ ↦ rfl), hx, map_zero,sub_zero]

end Split

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
