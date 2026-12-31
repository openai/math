module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
import OAI.NumberTheory.Langlands.Arch.Subrep.Matrix
import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Integration to Borel action
-/

noncomputable section

/-!
## Averaging into an eigenfunctional
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open _root_.MeasureTheory
open scoped ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G]

def Mult (f : C(G, ℂ)) : Prop := ∀ g h, f (g * h) = f g * f h

def Separating (G : Type) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ x y : G, x ≠ y → ∃ f : C(G, ℂ), Mult f ∧ f x ≠ f y

private def span : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ {f | Mult f}

private def starSpan : StarSubalgebra ℂ C(G, ℂ) where
  __ := span
  mul_mem' := by
    intro f g hf hg
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      exact Submodule.subset_span (show Mult (f*g) from
        fun x y ↦ by simp [hf x y, hg x y]; ring)
    | zero_left => simp
    | zero_right => simp
    | add_left => rw [add_mul]; exact span.add_mem ‹_› ‹_›
    | add_right => rw [mul_add]; exact span.add_mem ‹_› ‹_›
    | smul_left => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
    | smul_right => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact span.smul_mem z (Submodule.subset_span (show Mult (1 : C(G,ℂ)) from fun _ _ ↦ by simp))
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      exact Submodule.subset_span
        (show Mult (star f) from fun x y ↦ by simp [hf x y])
    | zero => simp

    | add => rw [star_add]; exact span.add_mem ‹_› ‹_›
    | smul => rw [star_smul]; exact span.smul_mem _ ‹_›

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] in
private lemma dense (hs : Separating G) : Dense (span (G := G) : Set C(G,ℂ)) := by
  have h : (starSpan (G := G)).SeparatesPoints := by
    intro x y hn
    obtain ⟨f,hf,he⟩ := hs x y hn
    exact ⟨f,⟨f,Submodule.subset_span hf,rfl⟩,he⟩
  intro f
  change f ∈ (starSpan (G := G)).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ h]
  trivial

section
variable [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private lemma integrable {f : G → ℂ} (hf : Continuous f) : Integrable f Measure.haar :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [T2Space G] in
private lemma param {X : Type} [TopologicalSpace X] {f : X → G → ℂ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous fun x ↦ ∫ g, f x g ∂Measure.haar :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support isCompact_univ
    hf.continuousOn (by simp))

private lemma detect (hs : Separating G) (F : C(G,ℂ)) (hne : F 1 ≠ 0) :
    ∃ f : C(G,ℂ), Mult f ∧ (∫ g, f g * F g ∂Measure.haar) ≠ 0 := by
  by_contra! h
  let T : C(G,ℂ) →L[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ g, f g * F g ∂Measure.haar
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, add_mul]
        rw [integral_add (integrable (by fun_prop)) (integrable (by fun_prop))]
      map_smul' := by
        intro c f; simp [smul_eq_mul, mul_assoc, integral_const_mul]
      cont := param (by unfold Function.uncurry; fun_prop) }
  have hker : span ≤ T.ker := Submodule.span_le.mpr (fun f hf ↦ h f hf)
  have hz : star F ∈ T.ker :=
    closure_minimal (s := (span (G := G) : Set C(G,ℂ))) hker T.isClosed_ker (dense hs _)
  change (∫ g, conj (F g) * F g ∂Measure.haar) = 0 at hz
  have hz' : (∫ g, ‖F g‖^2 ∂Measure.haar) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    rw [← hz]
    apply integral_congr_ae; filter_upwards with g
    rw [Complex.ofReal_pow, RCLike.conj_mul]; rfl
  exact (integral_pos_of_integrable_nonneg_nonzero (f := fun g ↦ ‖F g‖^2) (x := 1)
    (by fun_prop)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (fun _ ↦ sq_nonneg _) (by simp [hne])).ne' hz'

end

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

lemma average (hs : Separating G) (ρ : G → V →L[ℂ] V)
    (h1 : ∀ v, ρ 1 v = v)
    (hm : ∀ g k v, ρ (g*k) v = ρ g (ρ k v))
    (hc : Continuous fun p : G × V ↦ ρ p.1 p.2)
    (T : V →L[ℂ] ℂ) (hne : T ≠ 0) :
    ∃ S : V →L[ℂ] ℂ, S ≠ 0 ∧
      (∀ g, ∃ z, ∀ v, S (ρ g v) = z * S v) ∧
      ∀ v, (∀ g, T (ρ g v) = 0) → S v = 0 := by
  borelize G
  obtain ⟨w,hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra! he; exact hne (ContinuousLinearMap.ext he)
  have ct (v) : Continuous fun g ↦ T (ρ g v) :=
    T.continuous.comp (hc.comp (continuous_id.prodMk continuous_const))
  obtain ⟨f,hf,h⟩ := detect hs ⟨_,ct w⟩ (by simpa [h1])
  have hint (v) : Integrable (fun g ↦ f g * T (ρ g v)) Measure.haar :=
    integrable (f.continuous.mul (ct v))
  let S : V →L[ℂ] ℂ :=
    { toFun := fun v ↦ ∫ g, f g * T (ρ g v) ∂Measure.haar
      map_add' := by
        intro x y
        simp only [map_add,mul_add]
        rw [integral_add (hint x) (hint y)]
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply, mul_smul_comm]
        rw [integral_smul]
      cont := param ((f.continuous.comp continuous_snd).mul
        (T.continuous.comp (hc.comp continuous_swap))) }
  refine ⟨S, fun he ↦ h (show S w = 0 by rw [he]; rfl), fun k ↦ ⟨f (k⁻¹), fun v ↦ ?_⟩,
    fun v hv ↦ ?_⟩
  · change (∫ g, f g * T (ρ g (ρ k v)) ∂Measure.haar) =
      f (k⁻¹) * ∫ g, f g * T (ρ g v) ∂Measure.haar
    rw [← integral_mul_left_eq_self _ k⁻¹, ← integral_const_mul]
    simp_rw [hf k⁻¹, ← hm, mul_right_comm k⁻¹ _ k, inv_mul_cancel, one_mul, mul_assoc]
  · change (∫ g, f g * T (ρ g v) ∂Measure.haar) = 0
    simp [hv]

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Integration to a triangular eigenfunctional
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

@[expose] public def BorelEigen : Prop :=
  ∃ T : π.Smooth →L[ℂ] ℂ, T ≠ 0 ∧
    (∀ i j (hji : j < i) (x : K) v, T (π.sρ (MGL.root hji.ne' x) v) = T v) ∧
    ∀ d : Fin n → Kˣ, ∃ z, ∀ v, T (π.sρ (MGL.diag d) v) = z * T v

variable {π} (T : π.Smooth →L[ℂ] ℂ)

lemma eigen_exp (X) (z : ℂ) (hz : ∀ v, T (D π X v) = z * T v) (v) :
    T (π.sρ (LieAlg.exp (lie X)) v) = Complex.exp z * T v := by
  let f (t : ℝ) := T (π.sρ (LieAlg.exp (t • lie X)) v)
  have hd (t) : HasDerivAt f (z * f t) t := by
    have := π.hasDerivAt_orbit_clm T (π.sρ (LieAlg.exp (t • lie X)) v) (lie X)
    rw [← D_def, hz, hasDerivAt_iff_tendsto_slope_zero] at this
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, zero_smul, LieAlg.exp_zero, map_one, one_apply_eq_self] at this
    simpa only [f, add_comm t _, LieAlg.exp_add_smul, map_mul] using! this
  have h (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-z*s) * f s) 0 t := by
    convert! (((hasDerivAt_id' t).ofReal_comp.const_mul (-z)).cexp.mul (hd t)) using 1
    push_cast; ring
  have he := is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt)
    (fun t ↦ (h t).deriv) 0 1
  simpa [f, ← mul_assoc, ← Complex.exp_add] using
    congrArg (Complex.exp z * ·) he.symm

attribute [local instance 100] LieRing.ofAssociativeRing

section
omit [LocalFld K] [IsArch K]
lemma val_exp (X : Mat n K) : (LieAlg.exp (lie X)).val = NormedSpace.exp X := by
  simp [LieAlg.exp_units, lie]

lemma exp_root {i j : Fin n} (hij : i ≠ j) (x : K) :
    LieAlg.exp (lie (single i j x)) = MGL.root hij x := by
  apply Units.ext
  rw [val_exp, MGL.val_root, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, transvection]
  · intro m hm
    have : single i j x * single i j x = 0 := by
      apply single_mul_single_of_ne; exact hij.symm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by rw [Finset.mem_range] at hm; omega)
    simp [pow_add, pow_two, this]

def realA (d : Fin n → ℝ) : MGL n K :=
  LieAlg.exp (lie (diagonal fun i ↦ (d i : K)))

lemma val_realA (d : Fin n → ℝ) :
    (realA d).val = diagonal (fun i ↦ (Real.exp (d i) : K)) := by
  rw [realA, val_exp, exp_diag]

end

lemma eigen_real (hh : ∀ i, ∃ z, ∀ v, T (D π (H i) v) = z * T v) (d) :
    ∃ z, ∀ v, T (π.sρ (realA d) v) = z * T v := by
  choose z hz using hh
  have hs (i : Fin n) : ∃ y, ∀ v, T (D π (single i i 1) v) = y * T v := by
    rcases single_H (K := K) i with he|⟨j,he⟩
    · rw [he]; exact ⟨_,hz i⟩
    · exact ⟨z i - z j, fun v ↦ by rw [he,map_sub,_root_.sub_apply,map_sub,hz,hz,sub_mul]⟩
  choose y hy using hs
  have he : diagonal (fun i ↦ (d i : K)) = ∑ i, d i • single i i 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [single, diagonal_apply, RCLike.real_smul_eq_coe_mul]
    · intro k _ hki
      simp [single,hki]
    · simp
  refine ⟨_, eigen_exp T (diagonal fun i ↦ (d i : K)) (∑ i, d i * y i) ?_⟩
  intro v
  rw [he,map_sum,_root_.sum_apply,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,_root_.smul_apply,← Complex.coe_smul,map_smul,hy,smul_eq_mul,mul_assoc]

section Torus
omit [LocalFld K] [IsArch K]

abbrev M (n : ℕ) (K : Type) [RCLike K] := Fin n → Metric.sphere (0 : K) 1

lemma sep : Separating (M n K) := by
  let e : K →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  intro x y hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let f : C(M n K, ℂ) :=
    ⟨fun m ↦ e (m i), ce.comp (continuous_subtype_val.comp (continuous_apply i))⟩
  exact ⟨f, fun g h ↦ map_mul e _ _,
    fun he ↦ hi (Subtype.ext (e.injective he))⟩

def emb (m : M n K) : MGL n K :=
  MGL.diag (fun i ↦ unitSphereToUnits K (m i))

lemma emb_mul (m k : M n K) : emb (m*k) = emb m * emb k := by
  unfold emb; rw [← map_mul]; congr 1; funext; exact map_mul _ _ _

lemma emb_one : emb (1 : M n K) = 1 := by
  unfold emb; simp only [Pi.one_apply, map_one]; exact map_one MGL.diag

lemma emb_cont : Continuous (emb (K := K) (n := n)) := by
  unfold emb
  refine MGL.continuous_diag.comp (continuous_pi fun i ↦ ?_)
  exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_subtype_val.comp (continuous_apply i))

lemma polar (d : Fin n → Kˣ) :
    ∃ m : M n K, ∃ t, MGL.diag d = emb m * realA t := by
  let r (i) := ‖(d i).val‖
  have hr (i) : 0 < r i := norm_pos_iff.mpr (d i).ne_zero
  let m : M n K := fun i ↦ ⟨(d i).val / r i, by
    rw [mem_sphere_zero_iff_norm, norm_div, RCLike.norm_ofReal, abs_of_pos (hr i)]
    exact div_self (hr i).ne'⟩
  refine ⟨m, fun i ↦ Real.log (r i), Units.ext ?_⟩
  rw [Units.val_mul, MGL.val_diag, emb, MGL.val_diag, val_realA, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Real.exp_log (hr i)]
  exact (div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (hr i).ne')).symm

lemma emb_realA (m : M n K) (t) :
    emb m * realA t = realA t * emb m := by
  apply Units.ext
  simp [emb,val_realA,mul_comm]

end Torus

lemma act_mul (g h : MGL n K) (v : π.Smooth) :
    π.sρ (g*h) v = π.sρ g (π.sρ h v) := by rw [map_mul]; rfl

public theorem borelEigen (he : Eig π) : BorelEigen π := by
  obtain ⟨T,hne,hr,hh⟩ := he
  have hroot (i j : Fin n) (hji : j < i) (x) (v) :
      T (π.sρ (MGL.root hji.ne' x) v) = T v := by
    rw [← exp_root, eigen_exp T _ 0 (fun _ ↦ by rw [hr i j hji, zero_mul])]
    simp
  obtain ⟨S,hn,hm,hker⟩ := average (sep (n := n) (K := K)) (fun m ↦ π.sρ (emb m))
    (fun v ↦ by simp [emb_one])
    (fun _ _ _ ↦ by rw [emb_mul, act_mul])
    (π.continuous_sρ_apply (emb_cont.comp continuous_fst) continuous_snd)
    T hne
  refine ⟨S,hn, ?_, ?_⟩
  · intro i j hji x v
    rw [← sub_eq_zero, ← map_sub]
    refine hker _ (fun m ↦ ?_)
    rw [map_sub, map_sub, ← act_mul, emb, MGL.diag_mul_root, act_mul, hroot i j hji, sub_self]
  · intro d
    obtain ⟨m,t,h⟩ := polar d
    obtain ⟨y,hy⟩ := hm m
    obtain ⟨z,hz⟩ := eigen_real T hh t
    refine ⟨y*z, fun v ↦ ?_⟩
    rw [h, act_mul, hy, mul_assoc]
    congr 1
    rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
    refine hker _ (fun k ↦ ?_)
    rw [map_sub, map_smul, map_sub, map_smul, ← act_mul, emb_realA, act_mul, hz, smul_eq_mul,
      sub_self]

end OAI.NumberTheory.Langlands.Arch.Subrep
