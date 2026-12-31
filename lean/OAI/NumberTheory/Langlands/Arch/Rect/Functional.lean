module

public import OAI.NumberTheory.Langlands.Arch.Rect.Insert
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
import OAI.Analysis.Langlands.ClosedGraph
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.LieTheory.Langlands.Ops
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Constructing a functional

Start with a Whittaker functional on the smaller representation whose
coefficients obey the crude decay bound. We construct a continuous linear
functional on the smooth induced representation. Identification and
equivariance will be done on generators.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands LieTheory.Langlands

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped Matrix.Norms.Elementwise SchwartzMap BoundedContinuousFunction

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}
  (σ : HilbRep (MGL m K)) (χ : LocalChar K)

/-- Auxiliary smoothness property. -/
@[expose] public def Plots : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : σ.Smooth →L[ℂ] E) (v : σ.Smooth), Smooth (fun g => T (σ.sρ g v))


section
variable [HasArchRecur]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma pull_descent (p : Plots (lift σ χ)) {β : Test m K} (b : Valid β)
    (T : σ.Smooth →L[ℂ] E) :
    ∃ B : (lift σ χ).Smooth →L[ℂ] 𝓢(Mat m K,E),
      ∀ f X, B f X = β X • T (descent σ χ X f) := by
  let L := ContinuousLinearMap.pi (fun X => β X • T.comp (descent σ χ X))
  let j : 𝓢(Mat m K,E) →L[ℂ] (Mat m K → E) :=
    ContinuousLinearMap.pi (fun X =>
      ⟨⟨⟨fun a => a X, fun _ _ => rfl⟩, fun _ _ => rfl⟩, (schwartzEval X).continuous⟩)
  have e : ∀ f, ∃ y, j y = L f := by
    intro f
    have s : tsupport (L f) ⊆ tsupport β :=
      tsupport_smul_subset_left (g:=fun X => T (descent σ χ X f)) (f:=β)
    have c := b.compact.of_isClosed_subset (isClosed_tsupport _) s
    refine ⟨HasCompactSupport.toSchwartzMap c (smooth_descend _ (s.trans b.sub) ?_),rfl⟩
    change Smooth (fun g => β (rows g) • T (descent σ χ (rows g) f))
    simp only [descent_rows,testAt,smul_apply,map_smul,ContinuousLinearMap.comp_apply]
    exact (smooth_rows.postcomp β.smooth').smul ((smooth_twist χ (m/2)).comp_inv.smul
      (p _ (T.comp (evaluate σ χ)) f))

  obtain ⟨B,h⟩ := closedGraph_factor j (fun _ _ h => DFunLike.coe_injective h) L e
  exact ⟨B,fun f X => congrFun (h f) X⟩

end

variable {σ} [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} {b : ℝ}
  {T : σ.Smooth →L[ℂ] ℂ}

abbrev Buffer (m : ℕ) (K : Type) [NontriviallyNormedField K] := MGL m K →ᵇ ℂ

omit [MeasurableSpace K] [BorelSpace K] in
lemma buffer (w : ∀ v, Input m ψ b (coeff T v)) :
    ∃ (d : ℕ) (L : σ.Smooth →L[ℂ] Buffer m K),
      ∀ v h, (H h : ℂ)^d * L v h = T (carry σ χ h v) := by
  obtain ⟨d,t⟩ := twist_decay_bound m χ b
  let j := ContinuousLinearMap.pi
    (fun h : MGL m K => (H h : ℂ)^d • (BoundedContinuousFunction.evalCLM ℂ h :
      Buffer m K →L[ℂ] ℂ))
  let P := ContinuousLinearMap.pi (fun h => T.comp (carry σ χ h))
  have n (h : MGL m K) : (H h : ℂ)^d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (H_pos _).ne')
  have e : ∀ v, ∃ y, j y = P v := by
    intro v
    obtain ⟨C,-,hw⟩ := t _ (w v).decay
    let f h := (coeff T v h * cost m χ h) / (H h : ℂ)^d
    have c : Continuous f :=
      ((w v).continuous.mul (continuous_twist ..)).div (by fun_prop) n
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f c C ?_,?_⟩
    · intro h
      have hp := H_pos h
      rw [show f h = _ / _ from rfl, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hp.le]
      exact (div_le_iff₀ (pow_pos hp _)).mpr (hw h)

    · funext h
      change (H h : ℂ)^d * (_ / _) = T (cost m χ h • σ.sρ h v)
      rw [mul_div_cancel₀ _ (n h),map_smul,smul_eq_mul,mul_comm]
      rfl
  have hi : Function.Injective j := by
    intro x y he
    ext h
    exact mul_left_cancel₀ (n h) (congrFun he h)
  obtain ⟨L,h⟩ := closedGraph_factor j hi P e
  exact ⟨d,L,fun v h' => congrFun (h v) h'⟩

abbrev Buffered (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :=
  𝓢(Mat m K,Buffer m K)

def cutAt (d : ℕ) (h : MGL m K) : Buffered m K →L[ℂ] Test m K :=
  SchwartzMap.postcompCLM ((H h : ℂ)^d • BoundedContinuousFunction.evalCLM ℂ h)

omit [MeasurableSpace K] [BorelSpace K] in
lemma cut_apply (d) (h : MGL m K) (f : Buffered m K) (X) :
    cutAt d h f X = (H h : ℂ)^d * f X h := rfl

omit [MeasurableSpace K] [BorelSpace K] in
lemma cut_bound (d) (h : MGL m K) (f : Buffered m K) (N) :
    schwartzBound N (cutAt d h f) ≤ H h ^ d * schwartzBound N f := by
  have p := H_pos h
  refine schwartzBound_le_of_bound (mul_nonneg (pow_nonneg p.le _) (apply_nonneg ..))
    (fun k hk i hi X => ?_)
  let e : Buffer m K →L[ℝ] ℂ := (((H h : ℂ)^d • BoundedContinuousFunction.evalCLM ℂ h) :
    Buffer m K →L[ℂ] ℂ).restrictScalars ℝ
  refine (jet_post e f hk hi X).trans (mul_le_mul_of_nonneg_right
    (e.opNorm_le_bound (pow_nonneg p.le _) ?_) (apply_nonneg ..))
  intro f
  change ‖(H h : ℂ)^d * f h‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le]
  gcongr
  exact f.norm_coe_le_norm h

lemma cut_meas (d) (f : Buffered m K) :
    StronglyMeasurable (fun h => A ψ (cutAt d h f) h 1) := by
  unfold A
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  change Continuous (fun p : MGL m K × unip (m+1) K => aFn ψ (cutAt d p.1 f) p.1 1 p.2)
  simp only [aFn,cut_apply]
  fun_prop

variable [IwasawaWeightIntegrable]

lemma functional (he : Estimates m ψ) (q : Quant m ψ) (d) :
    ∃ F : Buffered m K →L[ℂ] ℂ, ∀ f, F f =
      ∫ h, A ψ (cutAt d h f) h 1 ∂(unipLocalQ m K) := by
  let ν := unipLocalQ m K
  let w : MGL m K → ℝ := iwasawaWeight 1
  have i : Integrable w ν := integrable_iwasawaWeight zero_lt_one
  obtain ⟨N,C,c,b⟩ := q.rapid_A d
  have s f h : ‖A ψ (cutAt d h f) h 1‖ ≤ C * schwartzBound N f * w h := by
    refine (mul_le_mul_iff_left₀ (pow_pos (H_pos h) d)).mp ((b _ _).trans ?_)
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cut_bound d h f N) c) (iwasawaWeight_pos 1 h).le
    refine e.trans_eq ?_
    unfold w
    ring

  have t f : Integrable (fun h => A ψ (cutAt d h f) h 1) ν :=
    (i.const_mul _).mono' (cut_meas d f).aestronglyMeasurable (.of_forall (s f))
  let L : Buffered m K →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ h, A ψ (cutAt d h f) h 1 ∂ν
      map_add' := by
        intro f g
        simp only [map_add,he.A_add]
        exact integral_add (t f) (t g)
      map_smul' := by
        intro r f
        simp only [map_smul,A_smul,integral_const_mul]; rfl }
  refine ⟨⟨L,?_⟩, fun _ => rfl⟩
  refine continuous_of_domination L
    (p:=fun f => C * schwartzBound N f * ∫ h, w h ∂ν) (by fun_prop)
    (by simp) (fun f => ?_)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (i.const_mul _) (.of_forall (s f))

/-- Integral lift of the smaller functional, defined with a cutoff. -/
public lemma functional_lift [HasArchRecur]
    (he : Estimates m ψ) (q : Quant m ψ)
    (p : Plots (lift σ χ)) (w : ∀ v, Input m ψ b (coeff T v))
    {β : Test m K} (hb : Valid β) :
    ∃ F : (lift σ χ).Smooth →L[ℂ] ℂ, ∀ f,
      ∃ Ψ : MGL m K → Test m K,
        (∀ h X, Ψ h X = β X * T (carry σ χ h (descent σ χ X f))) ∧
        F f = ∫ h, A ψ (Ψ h) h 1 ∂(unipLocalQ m K) := by
  obtain ⟨d,L,e⟩ := buffer χ w
  obtain ⟨B,hB⟩ := pull_descent σ χ p hb L
  obtain ⟨F,hF⟩ := functional he q d
  refine ⟨F.comp B, fun f => ⟨fun h => cutAt d h (B f), ?_, hF _⟩⟩
  intro h X
  rw [cut_apply,hB, ← e]
  change _ * (β X * _) = _
  rw [mul_left_comm]
  rfl

end OAI.NumberTheory.Langlands.Arch.Rect
