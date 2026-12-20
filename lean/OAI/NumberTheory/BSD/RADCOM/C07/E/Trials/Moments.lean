module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Averages
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Width

/-!
# Weighted moment identities

First, a helper extending a set-integral identity known on all clock
rectangles to arbitrary continuous weighting. Then we translate
success masses on rectangles to integrals and obtain weighted cross
moment identities.
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace Quaternion

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials
namespace Cell

variable {C : Sheet} [C.Length] {c : Cell C} {m : Stage}

namespace StageLaws

variable (h : c.StageLaws m)
include h

public lemma coord_rv : RV m.coord :=
  ⟨h.coord_law.measurable, _, isCompact_Icc.prod isCompact_Icc, h.coord_mem⟩

public lemma in_rect : ∀ᵐ ω ∂m.μ, m.coord ω ∈ rect c.box :=
  h.coord_law.quasiMeasurePreserving.ae (ae_restrict_mem (measurable_rect _))

end StageLaws
end Cell

/-- Localization of integral inequalities. If an inequality conditioned
on any `z`-event holds for each parameter value, specialize parameter
to the random `z`. -/
public lemma localize {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z Y : Type*} [MetricSpace Z] [MetricSpace Y] [MeasurableSpace Z] [MeasurableSpace Y]
    [BorelSpace Z] [BorelSpace Y] [SecondCountableTopology Z] [SecondCountableTopology Y]
    {z : Ω → Z} {y : Ω → Y} (hz : RV z) (hy : RV y)
    (F : Z × Y → ℝ) (hF : Continuous F)
    (h : ∀ a (E : Set Z), MeasurableSet E → 0 ≤ ∫ ω in z ⁻¹' E, F (a, y ω) ∂μ)
    {E : Set Z} (hE : MeasurableSet E) :
    0 ≤ ∫ ω in z ⁻¹' E, F (z ω, y ω) ∂μ := by
  have fi : Integrable (fun ω => F (z ω, y ω)) μ := ((hz.pair hy).comp hF).int
  suffices p : ∀ ε > 0, 0 ≤ ∫ ω in z ⁻¹' E, F (z ω, y ω) + ε ∂μ by
    simp_rw [integral_add fi.integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul] at p
    let I := ∫ ω in z ⁻¹' E, F (z ω, y ω) ∂μ
    have l : Tendsto (fun ε => I + μ.real (z ⁻¹' E) * ε) (𝓝[>] 0) (𝓝 I) := by
      have L : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tendsto_const_nhds (x := I)).add
        (L.const_mul (μ.real (z ⁻¹' E)))
    exact ge_of_tendsto l (eventually_nhdsWithin_of_forall p)
  intro ε he
  have ji : Integrable (fun ω => F (z ω,y ω) + ε) μ := fi.add (integrable_const ε)
  obtain ⟨S,hS,s⟩ := hz.compact
  obtain ⟨T,hT,t⟩ := hy.compact
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod hT).uniformContinuousOn_of_continuous hF.continuousOn) ε he
  obtain ⟨K,hK,fin,cov⟩ := hS.finite_cover_balls hd
  replace cov : ∀ ω, z ω ∈ E → z ω ∈ ⋃ a ∈ K, Metric.ball a δ := fun ω _ => cov (s ω)
  induction K, fin using Set.Finite.induction_on generalizing E with
  | empty =>
    have : z ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr (fun ω x => by simpa using cov ω x)
    simp [this]
  | @insert a K _ _ ih =>
    let B := Metric.ball a δ
    have mB : MeasurableSet B := measurableSet_ball
    rw [← inter_union_sdiff E B, preimage_union, setIntegral_union (s := z ⁻¹' (E ∩ B))
      (Set.disjoint_left.mpr (fun _ x y => y.2 x.2)) (hz.meas (hE.diff mB)) ji.integrableOn ji.integrableOn]
    refine add_nonneg ((h a _ (hE.inter mB)).trans ?_) ?_
    · refine setIntegral_mono_on (((RV.const a).pair hy).comp hF).int ji.integrableOn
        (hz.meas (hE.inter mB)) fun ω w => ?_
      have ha := hK (mem_insert a K)
      have d : dist (z ω, y ω) (a, y ω) < δ := by
        rw [Prod.dist_eq]
        exact max_lt w.2 (by simpa)
      have := u _ ⟨s ω,t ω⟩ _ ⟨ha,t ω⟩ d
      rw [Real.dist_eq] at this
      linarith only [(abs_lt.mp this).1]
    · apply ih
      · exact hE.diff mB
      · exact (subset_insert ..).trans hK
      · intro ω w
        have := cov ω w.1
        rw [biUnion_insert] at this
        exact this.resolve_left w.2

namespace Cell

variable {C : Sheet} [C.Length] {c : Cell C} {m : Stage}

namespace StageLaws

variable (h : c.StageLaws m)
include h

lemma weighted_nonneg {f g : Ω → ℝ} (hf : RV f) (hg : RV g)
    (eqn : ∀ E : Set (ℝ × ℝ), MeasurableSet E →
      ∫ ω in m.coord ⁻¹' E, f ω ∂m.μ = ∫ ω in m.coord ⁻¹' E, g ω ∂m.μ)
    {r} (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * f ω ∂m.μ ≤ ∫ ω, r (m.coord ω) * g ω ∂m.μ := by
  have := h.finite
  have hv := h.coord_rv
  rw [← sub_nonneg, ← integral_sub, ← setIntegral_univ, ← preimage_univ (f := m.coord)]
  · refine localize hv (hg.pair hf) (fun p => r p.1 * p.2.1 - r p.1 * p.2.2) (by fun_prop)
      (fun x E he => ?_) .univ
    change 0 ≤ ∫ ω in m.coord ⁻¹' E, r x * g ω - r x * f ω ∂m.μ
    rw [integral_sub, integral_const_mul, integral_const_mul, eqn E he, sub_self]
    all_goals exact RV.int (by fun_prop)
  all_goals exact RV.int (by fun_prop)

lemma weighted {f : Ω → ℝ} (hf : RV f) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) {r} (hr : Continuous r)
    (req : ∀ A ≤ c.box, ∫ ω in event (clock A), f ω ∂m.μ = ∫ x in rect A, g x) :
    ∫ ω, r (m.coord ω) * f ω ∂m.μ = ∫ ω, r (m.coord ω) * g (m.coord ω) ∂m.μ := by
  have := h.finite
  have hv := h.coord_rv.comp hg
  have ff := hf.int (μ := m.μ)
  have gg := hv.int (μ := m.μ)
  let P (E : Set (ℝ × ℝ)) :=
    (∫ ω in m.coord ⁻¹' E, f ω ∂m.μ) = ∫ ω in m.coord ⁻¹' E, g (m.coord ω) ∂m.μ
  suffices eqn : ∀ E, MeasurableSet E → P E from
    le_antisymm (h.weighted_nonneg hf hv eqn hr) (h.weighted_nonneg hv hf
      (fun E e => (eqn E e).symm) hr)
  have p (A) (ha : A ≤ c.box) : P (rect A) := by
    unfold P
    rw [← integral_map h.coord_rv.meas.aemeasurable hg.aestronglyMeasurable,
      (h.coord_law.restrict_preimage (measurable_rect A)).map_eq,
      Measure.restrict_restrict (measurable_rect _),
      inter_eq_self_of_subset_left (rect_mono ha), setIntegral_congr_set (h.coord_ae ha)]
    exact req A ha
  have of_clip (E : Set (ℝ × ℝ)) (k : P (E ∩ rect c.box)) : P E := by
    have ee : (m.coord ⁻¹' E) =ᵐ[m.μ] (m.coord ⁻¹' (E ∩ rect c.box)) :=
      h.in_rect.mono fun _ w => propext (and_iff_left w).symm
    unfold P
    rw [setIntegral_congr_set ee, setIntegral_congr_set (f := fun ω => g (m.coord ω)) ee]
    exact k
  have all := of_clip univ (by rw [univ_inter]; exact p _ le_rfl)
  unfold P at all
  rw [preimage_univ, setIntegral_univ, setIntegral_univ] at all
  refine MeasurableSpace.induction_on_inter Clock.generate.symm Clock.piSystem
    (by simp [P]) ?_ ?_ ?_
  · intro E hE
    apply of_clip
    rcases Clock.clip_rect c.box hE with k|⟨A,a,k⟩
    · rw [k]; simp [P]
    · rw [k]; exact p A a
  · intro E hE ih
    have he := h.coord_rv.meas hE
    unfold P at *
    rw [preimage_compl, setIntegral_compl he ff, setIntegral_compl he gg, all, ih]
  · intro E dis m ih
    unfold P
    have me i := h.coord_rv.meas (m i)
    rw [preimage_iUnion, integral_iUnion me _ ff.integrableOn, integral_iUnion me _ gg.integrableOn]
    · exact tsum_congr ih
    all_goals exact fun _ _ k => (dis k).preimage _

end StageLaws
end Cell

@[expose] public section
namespace Decode

def frame : OrthonormalBasis (Fin 4) ℝ ℍ :=
  let : StarModule ℝ ℍ := ⟨fun r x => by ext <;> simp⟩
  qb.map ((show ℍ ≃ₗᵢ[ℝ] ℍ from starₗᵢ ℝ).trans (.neg ℝ))

lemma frame_apply (i) : frame i = axis i := by
  rw [frame, OrthonormalBasis.map_apply]; rfl

lemma axes : Orthonormal ℝ axis := by rw [← funext frame_apply]; exact frame.orthonormal

lemma recompose (x : ℍ) : ∑ i, ⟪axis i, x⟫ • axis i = x := by
  simpa only [OrthonormalBasis.repr_apply_apply, frame_apply] using frame.sum_repr x

lemma dot (x y : ℍ) : ∑ i, ⟪axis i, x⟫ * ⟪axis i, y⟫ = ⟪x,y⟫ := by
  simpa only [frame_apply, real_inner_comm x (axis _)] using frame.sum_inner_mul_inner x y

def J (t : Trial) (i : Fin 4) (ω : Ω) : ℝ :=
  bipolar (fun s => successInd t i s ω)

variable {C : Sheet} (c : Cell C)

lemma V_coord (t i ω) :
    ⟪axis i, c.V t ω⟫ = (c.w t.n).signal (fun s => successInd t i s ω) :=
  axes.inner_right_sum _ (Finset.mem_univ i)

@[fun_prop] lemma rv_success (t i s) : RV (successInd t i s) :=
  (RV.const _).indicator (measurableSet_event _)

@[fun_prop] lemma rv_J (t i) : RV (J t i) := by
  unfold J bipolar; fun_prop

@[fun_prop] lemma rv_V (t) : RV (c.V t) := by
  unfold Cell.V Width.signal; fun_prop

variable {μ : Measure Ω}

lemma integral_success (E : Set Ω) (t i s) (f : Ω → ℝ) :
    ∫ ω in E, successInd t i s ω * f ω ∂μ =
      ∫ ω in E ∩ event (success t i s), f ω ∂μ := by
  rw [← setIntegral_indicator (measurableSet_event _)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases x : ω ∈ event (success t i s) <;> simp [successInd, x]

variable [IsFiniteMeasure μ]

lemma integral_J_mul (E) (t i) {f} (hf : RV f) :
    ∫ ω in E, J t i ω * f ω ∂μ =
      bipolar (fun s => ∫ ω in E ∩ event (success t i s), f ω ∂μ) := by
  unfold J bipolar
  simp_rw [div_mul_eq_mul_div, add_mul]
  rw [integral_div, integral_add, integral_success, integral_success]
  all_goals exact RV.int (by fun_prop)

lemma integral_V_mul (E) (t i) {f} (hf : RV f) :
    ∫ ω in E, ⟪axis i, c.V t ω⟫ * f ω ∂μ =
      (c.w t.n).signal (fun s => ∫ ω in E ∩ event (success t i s), f ω ∂μ) := by
  simp_rw [V_coord, Width.signal, div_mul_eq_mul_div, sub_mul]
  rw [integral_div, integral_sub, integral_success, integral_success]
  all_goals exact RV.int (by fun_prop)

lemma integral_J (E) (t i) :
    ∫ ω in E, J t i ω ∂μ =
      bipolar (fun s => μ.real (E ∩ event (success t i s))) := by
  simpa [setIntegral_const] using integral_J_mul (μ := μ) E t i (RV.const 1)

lemma integral_V (E) (t i) :
    ∫ ω in E, ⟪axis i, c.V t ω⟫ ∂μ =
      (c.w t.n).signal (fun s => μ.real (E ∩ event (success t i s))) := by
  simpa [setIntegral_const] using integral_V_mul (μ := μ) c E t i (RV.const 1)

end Decode

open Decode
namespace Cell.StageLaws

variable {C : Sheet} [C.Length] {c : Cell C} {m : Stage}
    (h : c.StageLaws m) (hc : c.Good) {t u : Trial}
    {r : ℝ × ℝ → ℝ}

include h hc

lemma one (ht : c.Legal t) (i) (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * J t i ω ∂m.μ =
      ∫ ω, r (m.coord ω) * (c.w t.n).A t.e t.l (m.coord ω) ∂m.μ := by
  have := h.finite
  refine h.weighted (by fun_prop) (by fun_prop) hr (fun A a => ?_)
  rw [integral_J, ← hc.moment_one a ht i]
  exact congrArg bipolar (funext fun s => h.realize (.inf (clock A) (success t i s)))

lemma pair' (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n)
    (i) (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * (J t i ω * J u i ω) ∂m.μ =
      ∫ ω, r (m.coord ω) * ((c.w t.n).A t.e t.l (m.coord ω) *
        (c.w u.n).A u.e u.l (m.coord ω)) ∂m.μ := by
  have := h.finite
  refine h.weighted (f := fun ω => J t i ω * J u i ω) (by fun_prop)
    (g := fun x => (c.w t.n).A t.e t.l x * (c.w u.n).A u.e u.l x)
    (by fun_prop) hr (fun A a => ?_)
  rw [integral_J_mul _ _ _ (rv_J ..), ← hc.moment_pair a ht hu ne i]
  refine congrArg bipolar (funext fun s => ?_)
  rw [integral_J]
  exact congrArg bipolar (funext fun r =>
    h.realize (.inf (.inf (clock A) (success t i s)) (success u i r)))

lemma pair (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n) (i) :
    ∫ ω, J t i ω * J u i ω ∂m.μ =
      ∫ ω, (c.w t.n).A t.e t.l (m.coord ω) * (c.w u.n).A u.e u.l (m.coord ω) ∂m.μ := by
  simpa using h.pair' hc ht hu ne i (r := fun _ => 1) continuous_const

lemma dot' (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n) (hr : Continuous r) :
    ∫ ω, r (m.coord ω) * ⟪c.V t ω, c.V u ω⟫ ∂m.μ =
      ∫ ω, r (m.coord ω) * (d t.e t.l (m.coord ω) * d u.e u.l (m.coord ω)) ∂m.μ := by
  have := h.finite
  refine h.weighted (f := fun ω => ⟪c.V t ω, c.V u ω⟫) (by fun_prop)
    (g := fun x => d t.e t.l x * d u.e u.l x) (by fun_prop) hr (fun A a => ?_)
  rw [← hc.moment_dot a ht hu ne]
  conv_lhs =>
    enter [2, ω]
    rw [← Decode.dot]
  rw [integral_finsetSum _ (fun i _ => RV.int (by fun_prop))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_V_mul c _ _ _ (f := fun ω => ⟪axis i, c.V u ω⟫) (by fun_prop)]
  refine congrArg _ (funext fun s => ?_)
  rw [integral_V]
  exact congrArg _ (funext fun r =>
    h.realize (.inf (.inf (clock A) (success t i s)) (success u i r)))

lemma dot (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n) :
    ∫ ω, ⟪c.V t ω, c.V u ω⟫ ∂m.μ =
      ∫ ω, d t.e t.l (m.coord ω) * d u.e u.l (m.coord ω) ∂m.μ := by
  simpa using h.dot' hc ht hu ne (r := fun _ => 1) continuous_const

end Cell.StageLaws
end
end OAI.NumberTheory.BSD.RADCOM.Trials
