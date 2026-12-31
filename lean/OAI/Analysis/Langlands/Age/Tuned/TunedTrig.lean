module

public import OAI.Analysis.Langlands.Age.Tuned
public import OAI.GroupTheory.Langlands.FourierTrig

/-! # Tuned scalar functions as trigonometric polynomials -/

public section
noncomputable section

open MeasureTheory Filter Module Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age.Tuned

open GroupTheory.Langlands NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (f : C(G, ℂ))


private def trans (x : G) : C(G,ℂ) :=
  ⟨fun y => f (x*y), by fun_prop⟩

private lemma trans_span (hf : Tuned f) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (trans f))) := by
  obtain ⟨ι, _, a, b, h⟩ := hf.shifts
  let s (g : G) := {x | ∀ y, f (x*y) = ∑ i, a (x*g⁻¹) i • b i (g*y)}
  have hs (g : G) : s g ∈ 𝓝 g := by
    have tg : Tendsto (fun x => x * g⁻¹) (𝓝 g) (𝓝 1) := by
      simpa using tendsto_id.mul_const g⁻¹ (a := g)
    filter_upwards [tg.eventually h] with x hx y
    simpa [mul_assoc] using hx (g*y)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_nhds_subcover s (fun g _ => hs g)
  let d (i : t × ι) (y : G) := b i.2 (i.1 * y)
  let U := Submodule.span ℂ (range d)
  let c : C(G,ℂ) →ₗ[ℂ] G → ℂ := { toFun := fun g => ⇑g, map_add' := by intros; rfl,
                                     map_smul' := by intros; rfl }
  have inc : Submodule.span ℂ (range (trans f)) ≤ U.comap c := by
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,he⟩ := mem_iUnion₂.mp (ht.2 (mem_univ x))

    change c (trans f x) ∈ U
    have eq : c (trans f x) = ∑ i, (a (x*g⁻¹) i : ℂ) • d (⟨g,hg⟩,i) := by
      funext y
      simpa [d, c, trans, Complex.real_smul] using he y
    rw [eq]
    exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (finite_range d)
  exact FiniteDimensional.of_injective (c.restrict (q := U) inc)
    fun _ _ h => Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val h)))

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]


open scoped Frobenius in
omit [T2Space G] in
lemma fourier_finite (hf : Tuned f) : {X : UDual G | X.fourier f ≠ 0}.Finite := by
  classical
  let S := Submodule.span ℂ (range (trans f))
  have : FiniteDimensional ℂ S := trans_span f hf
  let v (X : {X : UDual G | X.fourier f ≠ 0}) : Dual ℂ S :=
    ((ContinuousMap.evalCLM ℂ 1).comp (X.val.polyCLM.comp X.val.fourierCLM)).toLinearMap.comp
      S.subtype
  suffices LinearIndependent ℂ v from this.finite
  rw [linearIndependent_iff']
  intro s w hw X hX
  have hh : ∑ i ∈ s, w i • i.val.proj f = 0 := by
    ext x : 1
    have he := LinearMap.congr_fun hw ⟨trans f x, Submodule.subset_span ⟨_,rfl⟩⟩
    rw [LinearMap.sum_apply] at he
    change ∑ i ∈ s, w i • i.val.proj (fun y => f (x*y)) 1 = 0 at he
    simp_rw [UDual.proj_mul_left _ (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      mul_one] at he
    simpa using he
  apply_fun X.val.fourierCLM at hh
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem X hX] at hh
  · rw [map_smul, UDual.fourierCLM_apply, UDual.fourier_proj] at hh
    exact (smul_eq_zero.mp hh).resolve_right X.prop
  · intro i _ hi
    rw [map_smul, UDual.fourierCLM_apply,
      UDual.fourier_proj_ne _ (Ne.symm <| mt Subtype.ext hi), smul_zero]


lemma mem_trig (hf : Tuned f) : f ∈ trig G :=
  mem_trig_iff_finite_fourier_support.mpr (fourier_finite f hf)

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma poly (X : UDual G) (A : X.Mat) : Tuned (X.poly A) := by
  refine of_complex_shifts (X.poly A).continuous
    (fun x i => X.dim * (A * X.ρ x) i.1 i.2)
    (fun i : Fin X.dim × Fin X.dim => fun y => X.ρ y i.2 i.1)
    (Eventually.of_forall fun x y => ?_)
  rw [UDual.poly_apply, map_mul, ← mul_assoc, Matrix.trace, Fintype.sum_prod_type,
    Finset.mul_sum]
  generalize A * X.ρ x = B

  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma of_trig (hf : f ∈ trig G) : Tuned f :=
  trig_induction (p := fun f => Tuned f) poly (const _) (fun _ _ _ _ => add) hf

end OAI.Analysis.Langlands.Age.Tuned
