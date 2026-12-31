module

public import OAI.NumberTheory.Langlands.Arch.Rect.Section
public import OAI.NumberTheory.Langlands.Arch.Rect.RectBasic
import OAI.NumberTheory.Langlands.Arch.Rect.RectCovariant
import OAI.NumberTheory.Langlands.MGL.UnipQLemmas
import OAI.NumberTheory.Langlands.HaarTransform

/-!
# Inserting the cutoff into the rectangular kernel

For a test supported in the frame locus. This will identify an abstractly
constructed functional on a dense family of vectors.

In the double integral all exchanges are made *after* oscillatory integration.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

/-- Continuity from domination by a continuous function vanishing at zero. -/
public lemma continuous_of_domination {E : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℂ E] (L : E →ₗ[ℂ] ℂ)
    {p : E → ℝ} (cp : Continuous p) (z : p 0 = 0) (b : ∀ x, ‖L x‖ ≤ p x) :
    Continuous L := by
  apply continuous_of_continuousAt_zero L
  unfold ContinuousAt
  rw [map_zero]
  exact squeeze_zero_norm b (z ▸ cp.tendsto 0)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {m : ℕ} {ψ : AddCharacter K}


public lemma A_pull (ψ : AddCharacter K) (Φ : Test m K) (r k h g) :
    A ψ (pull r k Φ) h g = A ψ Φ (h*r) (g*k) := by
  simp only [A,aFn,pull_apply,mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

variable (χ : LocalChar K) {b : ℝ} {W : MGL m K → ℂ}

public lemma D_pull (ψ : AddCharacter K) (Φ : Test m K) (W) (k g) :
    zeta m χ k * D ψ (pull 1 k Φ) W χ g = D ψ Φ W χ (g*k) := by
  rw [D,D, ← integral_const_mul]
  simp only [dFn_eq,A_pull,mul_one,map_mul]
  simp only [← mul_assoc]
  rw [mul_comm (zeta m χ k) (zeta m χ g)]

section

variable (he : Estimates m ψ) (q : Quant m ψ)
include he q

public lemma A_clm (h : MGL m K) :
    ∃ L : Test m K →L[ℂ] ℂ, ∀ Φ, L Φ = A ψ Φ h 1 := by
  let t : Test m K →ₗ[ℂ] ℂ :=
    ⟨⟨fun Φ => A ψ Φ h 1, fun _ _ => he.A_add ..⟩, fun _ _ => A_smul ..⟩
  refine ⟨⟨t, ?_⟩,fun _ => rfl⟩
  obtain ⟨N,C,-,hw⟩ := q.rapid_A 0
  refine continuous_of_domination t (p:=fun Φ => C * schwartzBound N Φ * iwasawaWeight 1 h)
    (by fun_prop) (by simp) (fun Φ => ?_)
  simpa [t] using hw Φ h


lemma A_cont {E : Type} [TopologicalSpace E] {f : E → Test m K} {h : E → MGL m K}
    (cf : Continuous f) (ch : Continuous h) :
    Continuous (fun x => A ψ (f x) (h x) 1) := by
  obtain ⟨L,e⟩ := A_clm he q 1
  have eq x : A ψ (f x) (h x) 1 = L (pull (h x) 1 (f x)) := by rw [e,A_pull,one_mul,one_mul]
  simp_rw [eq]
  exact L.continuous.comp (continuous_pull ch continuous_const cf)

public lemma D_clm (w : Input m ψ b W) (g) :
    ∃ L : Test m K →L[ℂ] ℂ, ∀ Φ, L Φ = D ψ Φ W χ g := by
  let t := (LinearMap.proj g).comp (he.lift χ w)
  refine ⟨⟨t, ?_⟩, fun _ => rfl⟩
  obtain ⟨N,h⟩ := q.bound_dAbs b χ
  obtain ⟨C,-,hw⟩ := h W w g
  exact continuous_of_domination t (continuous_const.mul (continuous_schwartzBound N))
    (by simp) (fun Φ => (norm_D_le ..).trans (hw Φ))


variable (w : Input m ψ b W)
include w

lemma dFn_cont {E : Type} [TopologicalSpace E] {f : E → Test m K} {h : E → MGL m K}
    (cf : Continuous f) (ch : Continuous h) :
    Continuous (fun x => dFn ψ (f x) W χ 1 (h x)) := by
  simp only [dFn_eq,map_one,one_mul]
  exact ((w.continuous.mul (continuous_twist ..)).comp ch).mul (A_cont he q cf ch)

lemma dFn_translate (Φ : Test m K) (r : MGL m K) :
    IntegralEquiv (unipLocalQ m K) (fun h => dFn ψ Φ W χ 1 (h*r))
      (unipLocalQ m K) (dFn ψ Φ W χ 1) := by
  refine (isQHaar_unipLocalQ m K).right_unimodular
    isClosed_unip.isClosedEmbedding_subtypeVal
    (dFn_cont χ he q w continuous_const continuous_id).stronglyMeasurable
    (qEquivariant_iff.mpr ?_) r
  exact dFn_unip ψ Φ W χ w.whit 1


variable {f : MGL m K → Test m K}
  (cf : Continuous f) (hf : HasCompactSupport f)
include cf hf

lemma dFn_integrable :
    Integrable (fun p : MGL m K × MGL m K => dFn ψ (f p.1) W χ 1 (p.2 * p.1))
      ((localHaar m K).prod (unipLocalQ m K)) := by
  have a : StronglyMeasurable (fun p : MGL m K × MGL m K => dFn ψ (f p.1) W χ 1 (p.2 * p.1)) :=
     (dFn_cont χ he q w (cf.comp (continuous_fst (Y:=MGL m K)))
    (continuous_snd.mul continuous_fst)).stronglyMeasurable
  have t r := dFn_translate χ he q w (f r) r
  rw [integrable_prod_iff a.aestronglyMeasurable]
  refine ⟨.of_forall fun r => (t r).integrable_iff.mpr
    (he.integrable_dFn w (f r) χ 1), ?_⟩
  obtain ⟨N,h⟩ := q.bound_dAbs b χ
  obtain ⟨C,-,hC⟩ := h W w 1
  have i : Integrable (fun r => schwartzBound N (f r)) (localHaar m K) :=
    ((continuous_schwartzBound N).comp cf).integrable_of_hasCompactSupport
      (hf.comp_left (map_zero _))
  refine (i.const_mul C).mono' a.norm.integral_prod_right'.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have e := ((t r).comp norm continuous_norm (fun c x => by simp [NNReal.smul_def])).integral_eq
  exact e.trans_le (hC _)


lemma exchange {Φ} {Ψ : MGL m K → Test m K}
    (ef : HasLCIntegral f Φ (localHaar m K))
    (e : ∀ h : MGL m K, HasLCIntegral
      (fun r => (W (h*r) * cost m χ (h*r)) • pull r 1 (f r))
      (Ψ h) (localHaar m K)) :
    ∫ h, A ψ (Ψ h) h 1 ∂(unipLocalQ m K) = D ψ Φ W χ 1 := by
  let g r h := dFn ψ (f r) W χ 1 (h*r)
  have left h : A ψ (Ψ h) h 1 = ∫ r, g r h ∂(localHaar m K) := by
    obtain ⟨L,p⟩ := A_clm he q h
    have z := (e h).clm (L.restrictScalars ℝ)
    simp only [ContinuousLinearMap.coe_restrictScalars', p, A_smul, A_pull, one_mul] at z
    simp only [g,dFn_eq,map_one,one_mul]
    exact z
  have right r : ∫ h, g r h ∂(unipLocalQ m K) = D ψ (f r) W χ 1 :=
    (dFn_translate χ he q w (f r) r).integral_eq
  simp_rw [left]
  rw [← integral_integral_swap (f:=g) (dFn_integrable χ he q w cf hf)]
  simp_rw [right]
  obtain ⟨L,p⟩ := D_clm χ he q w 1
  simp_rw [← p]
  exact (ef.clm (L.restrictScalars ℝ)).symm

end

omit [MeasurableSpace K] [BorelSpace K] in
lemma mask_compact {β Φ : Test m K} (b : Valid β) (p : Valid Φ) :
    HasCompactSupport (fun r : MGL m K => mask Φ (pull r⁻¹ 1 β)) := by
  obtain ⟨S,s,h⟩ := compact_transport p.compact p.sub b.compact b.sub
  refine HasCompactSupport.of_support_subset_isCompact s fun r hr => ?_
  obtain ⟨X,hX⟩ : ∃ X, mask Φ (pull r⁻¹ 1 β) X ≠ 0 := by
    by_contra! z
    exact hr (SchwartzMap.ext z)
  obtain ⟨hx,hr⟩ := mask_nonzero hX
  rw [pull_apply, inv_inv, Units.val_one, Matrix.mul_one] at hr
  exact h r X (subset_closure hx) (subset_closure hr)

/-- Insert the cutoff in D at 1. -/
public lemma insert_cutoff (he : Estimates m ψ) (q : Quant m ψ)
    (w : Input m ψ b W) {β Φ : Test m K} (hb : Valid β)
    (e : ∀ X ∈ locus m K, ∫ r, β (r.val * X) ∂(localHaar m K) = 1)
    (p : Valid Φ) {Ψ : MGL m K → Test m K}
    (s : ∀ h X, Ψ h X =
      β X * ∫ r, Φ ((r⁻¹).val * X) * (W (h*r) * cost m χ (h*r)) ∂(localHaar m K)) :
    ∫ h, A ψ (Ψ h) h 1 ∂(unipLocalQ m K) = D ψ Φ W χ 1 := by
  let f r := mask Φ (pull r⁻¹ 1 β)

  have cf : Continuous f := by unfold f; fun_prop
  have hf : HasCompactSupport f := mask_compact hb p
  refine exchange χ he q w cf hf ((lc_test cf hf).of_eval ?_) ?_
  · intro X
    simp only [f,mask_apply,pull_apply,inv_inv,Units.val_one,Matrix.mul_one,
      integral_const_mul]
    by_cases z : Φ X = 0
    · rw [z,zero_mul]
    rw [e X (p.sub (subset_closure z)),mul_one]
  · intro h
    have c : Continuous (fun r => (W (h*r) * cost m χ (h*r)) • pull r 1 (f r)) :=
       ((w.continuous.mul (continuous_twist (n:=m) χ⁻¹ (-((m+1)/2)))).comp
      ((continuous_const (y:=h)).mul continuous_id)).smul
      (continuous_pull continuous_id (continuous_const (y:=1)) cf)
    refine (lc_test c ?_).of_eval ?_
    · exact hf.of_isClosed_subset (isClosed_tsupport _) (closure_mono (fun r hr z => hr (by simp [z])))
    intro X
    rw [s, ← integral_const_mul]
    congr 1
    funext r
    simp only [f,smul_apply,smul_eq_mul,pull_apply,mask_apply,inv_inv,Units.val_one,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    ring

end OAI.NumberTheory.Langlands.Arch.Rect
