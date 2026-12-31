module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Selection
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Cells
import Mathlib.MeasureTheory.Measure.Support

/-!
# Joint frame laws in limits

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

open Set TopologicalSpace

section rect

variable {Y X R : Type}
  [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace R]
  {μ : Measure Y}

def rects (μ : Measure Y) (X R : Type) [MeasurableSpace X] [MeasurableSpace R] :
    Set (Set ((Y × X) × R)) :=
  {s | ∃ A ∈ cells μ, ∃ B, MeasurableSet B ∧ ∃ C, MeasurableSet C ∧
    (A ×ˢ B) ×ˢ C = s}

variable {s t : Set ((Y × X) × R)}

theorem rects.meas (h : s ∈ rects μ X R) : MeasurableSet s := by
  obtain ⟨A,hA,B,hB,C,hC,rfl⟩ := h
  exact (hA.1.prod hB).prod hC

theorem rects.univ : Set.univ ∈ rects μ X R :=
  ⟨_, cells_univ, _, MeasurableSet.univ, _, MeasurableSet.univ,
    by rw [univ_prod_univ,univ_prod_univ]⟩

theorem rects.inter (h : s ∈ rects μ X R) (h' : t ∈ rects μ X R) :
    s ∩ t ∈ rects μ X R := by
  obtain ⟨A,hA,B,hB,C,hC,rfl⟩ := h
  obtain ⟨A',hA',B',hB',C',hC',rfl⟩ := h'
  refine ⟨_, cells_inter hA hA', _, hB.inter hB', _, hC.inter hC', ?_⟩
  rw [prod_inter_prod, prod_inter_prod]

theorem rects.pi : IsPiSystem (rects μ X R) :=
  fun _ h _ h' _ => rects.inter h h'

variable [BorelSpace Y] [IsFiniteMeasure μ]
  [TopologicalSpace X] [BorelSpace X] [TopologicalSpace R] [BorelSpace R]

theorem rects.basis : IsTopologicalBasis {s | s ∈ rects μ X R ∧ IsOpen s} := by
  have h := ((cells_basis (ν := μ)).prod (isTopologicalBasis_opens (α := X))).prod
    (isTopologicalBasis_opens (α := R))
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) ?_
  intro x s hx hs
  obtain ⟨t,ht,xt,ts⟩ := h.mem_nhds_iff.mp (hs.mem_nhds hx)
  refine ⟨t,⟨?_, h.isOpen ht⟩,xt,ts⟩
  obtain ⟨_,⟨A,hA,B,hB,rfl⟩,C,hC,rfl⟩ := ht
  exact ⟨A,hA.1,B,IsOpen.measurableSet hB,C,IsOpen.measurableSet hC,rfl⟩

theorem rects.generate [SecondCountableTopology Y] [SecondCountableTopology X]
    [SecondCountableTopology R] :
    (inferInstance : MeasurableSpace ((Y × X) × R)) =
      MeasurableSpace.generateFrom (rects μ X R) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le (fun _ h => rects.meas h))
  refine BorelSpace.measurable_eq.le.trans ?_
  rw [(rects.basis (μ := μ)).borel_eq_generateFrom]
  exact MeasurableSpace.generateFrom_mono (fun _ h => h.1)

end rect

variable {I : Type} {U : UFrame I}

/-- Joint closed constraints pass to the marginal law. -/
theorem Selection.limit_closed {Y Z : Type} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [TopologicalSpace Z]
    {μ : I → Measure Y} (s : Selection U μ)
    {F : Set (Z × Y)} (hc : IsClosed F) {z : I → Z} {x : Z} (hz : Tendsto z U.f (𝓝 x))
    (h : ∀ i, ∀ᵐ y ∂μ i, (z i,y) ∈ F) :
    ∀ᵐ y ∂s.law, (x,y) ∈ F := by
  have := s.probability
  filter_upwards [Measure.support_mem_ae] with y hy
  by_contra hxy
  have hc := hc.isOpen_compl.mem_nhds hxy
  rw [nhds_prod_eq] at hc
  obtain ⟨u,hu,v,hv,hc⟩ := mem_prod_iff.mp hc
  obtain ⟨w,⟨hw,wo⟩,yw,wv⟩ := (cells_basis (ν := s.law)).mem_nhds_iff.mp hv
  have pos : 0 < s.law.real w := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall y).mp hy w (wo.mem_nhds yw)).ne' (measure_ne_top _ _)
  obtain ⟨i,hui,hi⟩ := ((hz.eventually hu).and
    ((s.tendsto hw.1).eventually (lt_mem_nhds pos))).exists
  rw [s.fixed hw] at hi
  have eq : μ i w = 0 := by
    rw [← compl_compl w]
    exact ae_iff.mp ((h i).mono fun p hx hy => @hc (z i,p) ⟨hui,wv hy⟩ hx)
  simp [Measure.real, eq] at hi

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {ν : Measure (Pair q d V)}

def columnsLaw (ν : Measure (Pair q d V)) : Measure (Columns q d V) :=
  ν.map fun y => y.1.1

structure Panel (M : Model q d V) (K : Set (d → V)) (ε : ℝ)
    (ν : Measure (Pair q d V)) : Prop where
  probability : IsProbabilityMeasure ν
  ref : ∀ᵐ y ∂ν, y.1.2 ∈ K
  near : ∀ᵐ y ∂columnsLaw ν, M.Near ε y

abbrev boxes (μ : Measure (Columns q d V)) : Set (Set (Pair q d V)) :=
  rects μ _ _

def Model.carrier (M : Model q d V) (K : Set (d → V)) : Set (Pair q d V) :=
  (M.K ×ˢ K) ×ˢ univ

variable {K : Set (d → V)} {ε : ℝ}

omit [FiniteDimensional ℝ V] [BorelSpace V] [Fintype d] in
theorem Panel.ae_carrier (h : Panel M K ε ν) : ∀ᵐ y ∂ν, y ∈ M.carrier K := by
  filter_upwards [ae_of_ae_map (by fun_prop) h.near, h.ref] with y hy hy'
  exact ⟨⟨hy.1,hy'⟩,trivial⟩

omit [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem Model.Good.compact_carrier (h : M.Good) (hK : IsCompact K) :
    IsCompact (M.carrier K) :=
  (h.compact.prod hK).prod isCompact_univ

omit [FiniteDimensional ℝ V] [BorelSpace V] [Fintype d] in
theorem columnsLaw_probability [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (columnsLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem Model.Good.closed_near (h : M.Good) :
    IsClosed {p : ℝ × Columns q d V | M.Near p.1 p.2} := by
  unfold Model.Near
  rw [ofPred_and, ofPred_forall]
  refine IsClosed.inter (h.compact.isClosed.preimage continuous_snd)
    (isClosed_iInter fun j => ?_)
  rw [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem Model.Near.exact {y : Columns q d V}
    (h : M.Near 0 y) (j : d) (z : TimeGroup G) :
    ‖y j (q.S z)‖ ^ 2 = z.scale * M.c j := by
  simpa [sub_eq_zero] using h.2 j z

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_square (j : d) (x : Unit ⊕ d → ℤ) :
    Continuous (fun p : TimeGroup G × Pair q d V => square j p.1 x p.2) := by
  have := q.continuous_S
  unfold square combo
  fun_prop

theorem Panel.integrable (h : Panel M K ε ν) (hM : M.Good) (hK : IsCompact K)
    {E : Type*} [NormedAddCommGroup E] {f : Pair q d V → E} (hf : Continuous f) :
    Integrable f ν := by
  have := h.probability
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_carrier] using
    hf.continuousOn.integrableOn_compact (μ := ν) (hM.compact_carrier hK)

theorem Panel.continuous_integral (h : Panel M K ε ν) (hM : M.Good) (hK : IsCompact K)
    {Z : Type*} [TopologicalSpace Z] {f : Z × Pair q d V → ℝ} (hf : Continuous f)
    {s} (hs : MeasurableSet s) : Continuous (fun z => ∫ y in s, f (z,y) ∂ν) := by
  have := h.probability
  refine continuous_iff_continuousAt.mpr (fun z =>
    integral_limit_cells (C := {s | MeasurableSet s}) (fun _ => id)
      (fun _ h _ k => MeasurableSet.inter h k) ?_ (hM.compact_carrier hK)
      (fun _ => h.ae_carrier) h.ae_carrier (fun _ _ => tendsto_const_nhds)
      tendsto_id hf hs)
  intro y s hs
  obtain ⟨t,ts,to',yt⟩ := mem_nhds_iff.mp hs
  exact ⟨t,to'.measurableSet,to'.mem_nhds yt,ts⟩

variable {θ : I → Measure (Pair q d V)} {e : I → ℝ}

omit [BorelSpace V] in
theorem panel_select [U.CI] (hM : M.Good) (he : Tendsto e U.f (𝓝 0))
    (h : ∀ i, Panel M K (e i) (θ i)) :
    ∃ s : Selection U (columnsLaw ∘ θ), ∀ᵐ y ∂s.law, M.Near 0 y := by
  have _ht (i) := (h i).probability
  have _ht' (i) : IsProbabilityMeasure ((columnsLaw ∘ θ) i) := columnsLaw_probability
  obtain ⟨s,-⟩ := Selection.exists U (columnsLaw ∘ θ) hM.compact
    (fun i => (h i).near.mono fun _ hy => hy.1)
  exact ⟨s, s.limit_closed hM.closed_near he fun i => (h i).near⟩

structure BoxLimit (s : Selection U (columnsLaw ∘ θ)) (ν : Measure (Pair q d V)) : Prop where
  probability : IsProbabilityMeasure ν
  mass : ∀ A ∈ boxes s.law, Tendsto (fun i => (θ i).real A) U.f (𝓝 (ν.real A))

variable {s : Selection U (columnsLaw ∘ θ)}

theorem BoxLimit.unique (h : BoxLimit s ν) {ν'} (k : BoxLimit s ν') : ν = ν' := by
  have := s.probability
  have := h.probability
  have := k.probability
  refine ext_of_generate_finite (boxes s.law) rects.generate rects.pi
    (fun A hA => ?_) (by simp)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique (h.mass A hA) (k.mass A hA))

theorem BoxLimit.square_limit (h : BoxLimit s ν)
    (hM : M.Good) (hK : IsCompact K) (hp : ∀ i, Panel M K (e i) (θ i))
    (hν : Panel M K 0 ν)
    (j : d) {z : I → TimeGroup G} {t} (hz : Tendsto z U.f (𝓝 t))
    (x : Unit ⊕ d → ℤ) {A} (hA : A ∈ boxes s.law) :
    Tendsto (fun i => ∫ y in A, square j (z i) x y ∂θ i) U.f
      (𝓝 (∫ y in A, square j t x y ∂ν)) := by
  have := s.probability
  have := h.probability
  have _ht (i) := (hp i).probability
  refine integral_limit_cells (C := boxes s.law) (fun _ => rects.meas)
    (fun _ ha _ hb => rects.inter ha hb) ?_
    (hM.compact_carrier hK) (fun i => (hp i).ae_carrier) hν.ae_carrier h.mass
    hz (continuous_square j x) hA
  intro y B hB
  obtain ⟨C,⟨hC,oC⟩,yC,CB⟩ := (rects.basis (μ := s.law)).mem_nhds_iff.mp hB
  exact ⟨C,hC,oC.mem_nhds yC,CB⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
