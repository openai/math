module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology Set Asymptotics

namespace OAI.NumberTheory.BSD.C10

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public theorem rightDeriv_shift {x v : E} {a : F} {t : ℝ} (f : E → F)
    (h : HasDerivWithinAt (fun s : ℝ => f (x + t • v + s • v)) a (Ici 0) 0) :
    HasDerivWithinAt (fun s : ℝ => f (x + s • v)) a (Ici t) t := by
  have h₁ : HasDerivWithinAt (fun s => s - t) 1 (Ici t) t :=
    (hasDerivWithinAt_id _ _).sub_const _
  have := HasDerivWithinAt.scomp t (g₁ := fun s => f (x + t • v + s • v)) (t' := Ici 0)
    (g₁' := a) (by simpa only [sub_self] using h) h₁ (fun _ hs => sub_nonneg.mpr hs)
  simpa only [Function.comp_def, sub_smul, add_assoc, add_sub_cancel, one_smul] using this

theorem norm_image_sub_le_of_norm_deriv_right_uIcc {a b C : ℝ} {f f' : ℝ → F}
    (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x ∈ uIcc a b, ‖f' x‖ ≤ C) :
    ‖f b - f a‖ ≤ C * ‖b - a‖ := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev, norm_sub_rev b]
    rw [uIcc_comm] at hf hd hb
    exact this hf hd hb (le_of_not_ge hab)
  rw [uIcc_of_le hab] at hf hd hb
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hf
    (fun x hx => hd x (Ico_subset_Icc_self hx))
    (fun x hx => hb x (Ico_subset_Icc_self hx)) b (right_mem_Icc.mpr hab)

variable {f : E → F} {a : E → F} {x v : E}

/-- Uniform expansion along a fixed direction. -/
public theorem rightPartial_expansion
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s : ℝ => f (y + s • v)) (a y) (Ici 0) 0)
    (ha : ContinuousAt a x)
    {ι : Type*} {l : Filter ι} {g : ι → E} {h : ι → ℝ}
    (hg : Tendsto g l (𝓝 x)) (hh : Tendsto h l (𝓝 0)) :
    (fun i => f (g i + h i • v) - f (g i) - h i • a x) =o[l] h := by
  rw [isLittleO_iff]
  intro c hc
  have hlo : ∀ᶠ y in 𝓝 x, ‖a y - a x‖ ≤ c :=
    (Metric.tendsto_nhds.mp ha c hc).mono fun _ hy => by simpa [dist_eq_norm_sub] using hy.le
  have ht : Tendsto (fun p : ι × ℝ => g p.1 + p.2 • v) (l ×ˢ 𝓝 0) (𝓝 x) := by
    simpa using (hg.comp tendsto_fst).add
      ((tendsto_snd : Tendsto Prod.snd (l ×ˢ 𝓝 (0 : ℝ)) _).smul_const v)
  generalize hP : (fun y =>
      ContinuousAt f y ∧
      HasDerivWithinAt (fun s : ℝ => f (y + s • v)) (a y) (Ici 0) 0 ∧
      ‖a y - a x‖ ≤ c) = P
  have hp : ∀ᶠ y in 𝓝 x, P y := hP ▸ hf.and (hd.and hlo)
  have hj := (ht.eventually hp).segment_of_prod_nhds
    (r := fun i t => P (g i + t • v)) tendsto_const_nhds hh
  subst P
  simp_rw [segment_eq_uIcc] at hj
  filter_upwards [hj] with i hi
  have hw := norm_image_sub_le_of_norm_deriv_right_uIcc
    (a := 0) (b := h i) (C := c)
    (f := fun s => f (g i + s • v) - s • a x)
    (f' := fun s => a (g i + s • v) - a x)
    (fun t ht => by
      have : ContinuousAt (fun s : ℝ => f (g i + s • v)) t :=
        (hi t ht).1.comp (f := fun s : ℝ => g i + s • v) (by fun_prop)
      exact (this.sub (by fun_prop)).continuousWithinAt)
    (fun t ht => (rightDeriv_shift f (hi t ht).2.1).sub
      (by simpa using (hasDerivWithinAt_id t (Ici t)).smul_const (a x)))
    (fun t ht => (hi t ht).2.2)
  rw [sub_right_comm]
  simpa using hw

public theorem hasLineDerivAt_of_continuous_right
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s : ℝ => f (y + s • v)) (a y) (Ici 0) 0)
    (ha : ContinuousAt a x) :
    HasLineDerivAt ℝ f (a x) x v := by
  rw [HasLineDerivAt, hasDerivAt_iff_isLittleO_nhds_zero]
  simpa using! rightPartial_expansion hf hd ha tendsto_const_nhds tendsto_id

variable {u : Set E}

private def expands (f : E → F) (u : Set E) (L : E →L[ℝ] E) : Prop :=
  ∃ F' : E → E →L[ℝ] F, ContinuousOn F' u ∧ ∀ x ∈ u,
    ∀ g, Tendsto g (𝓝 0) (𝓝 x) →
      (fun h => f (g h + L h) - f (g h) - F' x h) =o[𝓝 0] (fun h => h)

private theorem expands.zero : expands f u 0 := by
  refine ⟨fun _ => 0, continuousOn_const, ?_⟩
  intros
  simp

private theorem expands.add {L M : E →L[ℝ] E} (hL : expands f u L) (hM : expands f u M) :
    expands f u (L + M) := by
  obtain ⟨l, cl, dl⟩ := hL
  obtain ⟨m, cm, dm⟩ := hM
  refine ⟨fun x => l x + m x, cl.add cm, ?_⟩
  intro x hx g hg
  have hg' : Tendsto (fun h => g h + L h) (𝓝 0) (𝓝 x) := by
    simpa using hg.add (L.continuous.tendsto 0)
  convert! (dl x hx _ hg).add (dm x hx _ hg') using 1
  funext h
  simp only [add_apply, add_assoc]
  abel

private theorem expands.of_cont
    (hu : IsOpen u)
    (hf : ContinuousOn f u)
    (hd : ∀ y ∈ u, HasDerivWithinAt (fun s : ℝ => f (y + s • v)) (a y) (Ici 0) 0)
    (ha : ContinuousOn a u)
    (q : E →L[ℝ] ℝ) :
    expands f u (q.smulRight v) := by
  refine ⟨fun x => ContinuousLinearMap.smulRightL ℝ E F q (a x), ?_, ?_⟩
  · exact (ContinuousLinearMap.smulRightL ℝ E F q).continuous.comp_continuousOn ha
  intro x hx g hg
  exact (rightPartial_expansion
    ((eventually_mem_set.mpr <| hu.mem_nhds hx).mono fun y hy => hf.continuousAt (hu.mem_nhds hy))
    ((eventually_mem_set.mpr <| hu.mem_nhds hx).mono hd)
    (ha.continuousAt (hu.mem_nhds hx)) hg
    (show Tendsto q (𝓝 0) (𝓝 0) by simpa using q.continuous.tendsto 0)).trans_isBigO
    (q.isBigO_comp (fun h => h) _)

public theorem contDiffOn_one_of_continuous_rightPartials
    [FiniteDimensional ℝ E]
    (hu : IsOpen u) (hf : ContinuousOn f u)
    {s : Set E} (hs : Submodule.span ℝ s = ⊤)
    (hd : ∀ v ∈ s, ∃ a, ContinuousOn a u ∧
      ∀ x ∈ u, HasDerivWithinAt (fun t : ℝ => f (x + t • v)) (a x) (Ici 0) 0) :
    ContDiffOn ℝ 1 f u := by
  have : expands f u (ContinuousLinearMap.id ℝ E) := by
    obtain ⟨b, hb, hs', hi⟩ := exists_linearIndependent ℝ s
    let B := Module.Basis.mk hi (by rw [Subtype.range_val, hs', hs])
    let := FiniteDimensional.fintypeBasisIndex B
    let q (i : b) := (B.coord i).toContinuousLinearMap
    have he : ContinuousLinearMap.id ℝ E = ∑ i, (q i).smulRight (B i) := by
      ext x
      rw [sum_apply]
      exact (B.sum_repr x).symm
    rw [he]
    apply Finset.sum_induction _ _ (fun _ _ => expands.add) expands.zero
    intro i _
    have hb' : B i ∈ s := by
      simpa [B] using hb i.property
    obtain ⟨a, ha, hd⟩ := hd (B i) hb'
    exact expands.of_cont hu hf hd ha (q i)
  obtain ⟨F', hc, h⟩ := this
  change ContDiffOn ℝ (0 + 1) f u
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu.uniqueDiffOn]
  exact ⟨by simp, F', contDiffOn_zero.mpr hc, fun x hx =>
    (hasFDerivAt_iff_isLittleO_nhds_zero.mpr (h x hx _ tendsto_const_nhds)).hasFDerivWithinAt⟩

end OAI.NumberTheory.BSD.C10
