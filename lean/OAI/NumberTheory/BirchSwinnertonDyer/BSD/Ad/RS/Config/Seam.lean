module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.PaintCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Calculus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSMirror

/-! # Extension across hole boundaries by odd reflection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


namespace Config
namespace Seam

open scoped ComplexConjugate

private lemma harm_conj {f : ℂ → ℝ} {z : ℂ} (hf : HarmAt f (conj z)) :
    HarmAt (fun w ↦ f (conj w)) z := by
  obtain ⟨u,hu,he⟩ := hf.exists_analytic
  refine (holAt_complex.mpr (analyticAt_conj_conj hu)).re.congr ?_
  filter_upwards [Complex.continuous_conj.continuousAt.eventually he] with w hw
  simpa using hw.symm

private lemma right_eq {f : ℂ → ℝ} {r : ℝ}
    (hc : ContinuousOn f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.re})
    (hf : ∀ z : ℂ, ‖z‖ < r → 0 < z.re → HarmAt f z)
    (he : ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.re → (‖z‖ = r ∨ z.re = 0) → f z = 0) :
    ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.re → f z = 0 := by
  let K := {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.re}
  have hk : IsCompact K := (isCompact_closedBall 0 r).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))
    (fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.1)
  have h : ∀ z ∈ K, |f z| ≤ 0 := by
    refine compact_max hk hk.ne_univ hc.abs ?_
    rintro z ⟨hz,hz'⟩ h
    have hne := abs_pos.mp h
    have h1 := hz.lt_of_ne (fun e ↦ hne (he z hz hz' (Or.inl e)))
    have h2 := hz'.lt_of_ne (fun e ↦ hne (he z hz hz' (Or.inr e.symm)))
    refine ⟨?_, ((hf z h1 h2).1.max (hf z h1 h2).2).eq_of_max⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2]
      with w hw hw' using ⟨hw.le,hw'.le⟩
  simpa [K] using h

private lemma extend {f : ℂ → ℝ} {d : ℝ}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt f z ∧
      (0 < z.re → HarmAt f z) ∧ (z.re ≤ 0 → f z = d)) :
    ∃ u, HarmAt u 0 ∧ (∀ᶠ z in 𝓝 (0:ℂ), 0 ≤ z.re → f z = u z) := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let g z := (Poisson.extend 0 r f z).re
  let s (z : ℂ) := -conj z
  let u z := g z - g (s z) + d
  have hc : ContinuousOn f (closedBall 0 r) :=
    fun _ hz ↦ (h hz).1.continuousWithinAt
  have he := hc.mono sphere_subset_closedBall
  have uc : ContinuousOn u (closedBall 0 r) :=
    ((Poisson.continuousOn_real he).sub ((Poisson.continuousOn_real he).comp
      (show Continuous s by unfold s; fun_prop).continuousOn
      (fun _ hz ↦ by simpa [s] using hz))).add continuousOn_const
  have hu (z : ℂ) (hz : ‖z‖ < r) : HarmAt u z :=
    ((Poisson.harmonic he z (mem_ball_zero_iff.mpr hz)).sub
      (harm_conj ((Poisson.harmonic he (-conj z) (by simpa using hz)).comp
        (holAt_id.fun_neg)))).add harmAt_const
  refine ⟨u,hu 0 (by simpa using hr),?_⟩
  suffices h : ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.re → f z - u z = 0 by
    filter_upwards [closedBall_mem_nhds 0 hr] with z hz hre using
      sub_eq_zero.mp (h z (mem_closedBall_zero_iff.mp hz) hre)
  refine right_eq ((hc.sub uc).mono (fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.1))
    (fun z hz hre ↦ ((h (mem_closedBall_zero_iff.mpr hz.le)).2.1 hre).sub (hu z hz)) ?_
  intro z hz hre he
  change f z - (g z - g (s z) + d) = 0
  rcases he with he|he
  · unfold g
    have hs : s z ∈ sphere 0 r := by simpa [s]
    rw [Poisson.edge f hs,Poisson.edge f (by simpa using he),
      (h (sphere_subset_closedBall hs)).2.2 (by simpa [s])]
    ring
  · rw [show s z = z by apply Complex.ext <;> simp [s,he],
      (h (mem_closedBall_zero_iff.mpr hz)).2.2 he.le]
    ring

private lemma local_model {f : ℂ → ℝ} {d : ℝ}
    (h : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt f z ∧
      (0 < z.re → HarmAt f z) ∧ (z.re ≤ 0 → f z = d)) :
    NiceAt f 0 ∧ ∃ u, HarmAt u 0 ∧ (∀ᶠ z in 𝓝 (0:ℂ), 0 ≤ z.re → f z = u z) := by
  obtain ⟨u,hu,he⟩ := extend h
  refine ⟨?_,u,hu,he⟩
  let q (z : ℂ) := z - ↑(min 0 z.re)
  have h0 : q 0 = 0 := by simp [q]
  have hq : LipAt q 0 :=
    lipAt_id.sub (Complex.ofRealCLM.lipschitzWith.lipAt.comp
      (((LipschitzWith.const 0).min Complex.reCLM.lipschitzWith).lipAt))
  refine (hu.niceAt.lipAt.comp_nice_of_eq hq.niceAt h0).congr ?_
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa [ContinuousAt,h0] using hq.continuousAt
  filter_upwards [ht.eventually he,ht.eventually h,h] with z he hq hz
  rcases le_total 0 z.re with h|h
  · rw [show q z = z by simp [q,min_eq_left h]] at he
    simpa [q,min_eq_left h] using (he h).symm
  · have hre : (q z).re = 0 := by simp [q,min_eq_right h]
    exact (he hre.ge).symm.trans ((hq.2.2 hre.le).trans (hz.2.2 h).symm)

end Seam

variable {X : Type} [MetricSpace X] [Surface X]
    {ι : Type} [Finite ι] {H : Config X ι} {d : ι → ℝ} {f : X → ℝ}

lemma IsPaint.seam (hf : H.IsPaint d f) (x : X) :
    NiceAt f x ∧
    ∃ u, HarmAt u x ∧ (∀ᶠ y in 𝓝 x, y ∈ H.outside → f y = u y) := by
  by_cases hx : x ∈ H.free
  · exact ⟨(hf.harm x hx).niceAt,f,hf.harm x hx,.of_forall fun _ _ ↦ rfl⟩
  rw [H.mem_free] at hx
  push Not at hx
  obtain ⟨i,hx⟩ := hx
  by_cases hi : x ∈ (H.hole i).inside
  · have hu : HarmAt f x := by
      refine (harmAt_const (r:=d i)).congr ?_
      filter_upwards [(H.hole i).open_inside.mem_nhds hi] with y hy
      exact (hf.disk i y ((H.hole i).inside_subset hy)).symm
    exact ⟨hu.niceAt,f,hu,.of_forall fun _ _ ↦ rfl⟩
  obtain ⟨a,ha,he⟩ := (H.hole i).mem_edge_iff.mpr ⟨hx,hi⟩
  obtain ⟨r,hr,h⟩ := H.exists_room
  let q z := a * Complex.exp z
  have h0 : q 0 = a := by simp [q]
  have hqa : ÉtAt q 0 := by
    refine étAt_complex.mpr ⟨by unfold q; fun_prop,?_⟩
    unfold q
    rw [((Complex.hasDerivAt_exp 0).const_mul a).deriv,Complex.exp_zero,mul_one]
    exact norm_pos_iff.mp (by rw [show ‖a‖ = 1 by simpa using ha]; norm_num)
  obtain ⟨p,hp,peq⟩ := ((H.hole i).map.étAt ((H.hole i).domain
    (sphere_subset_closedBall ha))).comp_of_eq hqa h0
  have px : p 0 = x := by rw [peq, Function.comp_apply, h0, he]
  have heq (z) : ‖q z‖ = Real.exp z.re := by
    simp [q, Complex.norm_exp,show ‖a‖ = 1 by simpa using ha]
  have hmodel : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (f ∘ p) z ∧
      (0 < z.re → HarmAt (f ∘ p) z) ∧ (z.re ≤ 0 → (f ∘ p) z = d i) := by
    have hu : ∀ᶠ z in 𝓝 (0:ℂ), ‖q z‖ ≤ r :=
      hqa.continuousAt.norm (ge_mem_nhds (by simpa [heq] using hr))
    filter_upwards [p.source_mem_nhds hp,hu] with z hz hu
    refine ⟨hf.continuous.continuousAt.comp (p.continuousAt hz),
      fun hre ↦ (hf.harm _ ?_).comp (p.holAt hz), fun hre ↦ hf.disk i _ ?_⟩ <;> rw [peq]
    · exact h.free hu (by simpa [heq] using hre) i
    · exact ⟨_,by simpa [heq] using hre,rfl⟩
  obtain ⟨hn,u,hu,he⟩ := Seam.local_model hmodel
  rw [← px]
  rw [← p.left_inv hp] at hu
  refine ⟨(p.étAt hp).niceAt_comp_iff.mp hn, u ∘ p.symm,
    hu.comp (p.symm.holAt (p.map_source hp)), ?_⟩
  rw [← p.map_nhds_eq hp,eventually_map]
  filter_upwards [he,p.source_mem_nhds hp] with z he hz ho
  rw [Function.comp_apply,p.left_inv hz]
  apply he
  by_contra! hre
  exact H.mem_outside.mp ho i ⟨q z, by simpa [heq] using hre, by rw [peq]; rfl⟩

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
