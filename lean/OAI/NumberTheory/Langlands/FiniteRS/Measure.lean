module

public import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
public import OAI.NumberTheory.Langlands.FiniteRS.PivotMatrix
public import OAI.NumberTheory.Langlands.Unimodular
public import OAI.NumberTheory.Langlands.HaarTransform
import OAI.NumberTheory.Langlands.MGL.Diagram

/-! # Properties of quotient measure mod unipotent -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal


theorem haar_involution {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {f : G → G}
    (hf : Continuous f) (hm : ∀ x y, f (x * y) = f x * f y) (hi : Function.Involutive f) :
    MeasurePreserving f μ μ := by
  let e : G ≃ₜ* G :=
    { toFun := f
      invFun := f
      left_inv := hi
      right_inv := hi
      map_mul' := hm
      continuous_toFun := hf
      continuous_invFun := hf }
  have : (μ.map f).IsHaarMeasure := e.isHaarMeasure_map μ
  refine ⟨hf.measurable, ?_⟩
  have key : ∃ c : ℝ≥0, μ = c • (μ + μ.map f) := by
    rw [isMulLeftInvariant_eq_smul (μ.map f) μ]
    generalize haarScalarFactor (μ.map f) μ = a
    refine ⟨(1+a)⁻¹, ?_⟩
    rw [show μ + a • μ = (1+a) • μ by rw [add_smul, one_smul], inv_smul_smul₀ (by positivity)]
  obtain ⟨c, eq⟩ := key
  rw [eq, Measure.map_smul _ hf.measurable.aemeasurable, Measure.map_add _ _ hf.measurable,
    Measure.map_map hf.measurable hf.measurable, hi.comp_self, Measure.map_id, add_comm]

variable {m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K]
    {μ : Measure (MGL m K)}

def LeftInv {E : Type*} (f : MGL m K → E) : Prop :=
  ∀ ⦃u⦄, u ∈ MGL.unip m K → ∀ g, f (u * g) = f g

omit [MeasurableSpace K] [BorelSpace K] in
theorem LeftInv.equiv {f : MGL m K → ℂ} (h : LeftInv f) :
    QEquivariant (MGL.unip m K).subtype f :=
  qEquivariant_iff.mpr fun u ↦ h u.property

omit [MeasurableSpace K] [BorelSpace K] in
local instance : SecondCountableTopology (MGL.unip m K) :=
  inferInstanceAs (SecondCountableTopology ↥(MGL.unip m K : Set (MGL m K)))

theorem IsMeasure.right (hμ : IsMeasure μ) {f : MGL m K → ℂ}
    (hf : Measurable f) (hi : LeftInv f) (g : MGL m K) :
    IntegralEquiv μ (fun x ↦ f (x * g)) μ f := by
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := hμ.qhaar
  exact h.right_unimodular MGL.isClosed_unip.isClosedEmbedding_subtypeVal
    hf.stronglyMeasurable hi.equiv g


private theorem mpg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [Unimodular G] (ν : Measure G) [ν.IsHaarMeasure] (g : G) :
    MeasurePreserving (· * g) ν ν :=
  letI := Unimodular.right (dg := ν)
  measurePreserving_mul_right _ _

open MGL in
theorem IsMeasure.inv (hμ : IsMeasure μ) {f : MGL m K → ℂ}
    (hf : Measurable f) (hi : LeftInv f) :
    IntegralEquiv μ (fun x ↦ f (flip x)) μ f := by
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := hμ.qhaar
  have c : Continuous (diagram (n := m) (R := K)) :=
    continuous_flip.mul continuous_const
  have hp : MeasurePreserving flip dg dg := by
    rw [show flip = (· * long m K) ∘ diagram from funext fun g => long_mul_contragredient g]
    exact (mpg dg _).comp
      (haar_involution dg c (map_mul _) diagram_diagram)
  let r (u : unip m K) : unip m K :=
    ⟨diagram u, (diagram_mem_unip _).mpr u.property⟩
  have hr : MeasurePreserving r dn dn :=
    haar_involution _ ((c.comp continuous_subtype_val).subtype_mk _)
      (fun _ _ => Subtype.ext (map_mul diagram ..)) (fun _ => Subtype.ext (diagram_diagram _))
  refine (h.subst (h.map_preserving measurable_subtype_coe hp hr ?_)
    isClosed_unip.isClosedEmbedding_subtypeVal hp.measurable hf.stronglyMeasurable hi.equiv).symm
  intro u g
  simp only [flip, long_mul_contragredient]
  rw [map_mul, mul_assoc]
  rfl


/-- Compare quotient measures with a fixed positive factor. -/
theorem IsMeasure.compare {μ' : Measure (MGL m K)} (hμ : IsMeasure μ) (hμ' : IsMeasure μ') :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : MGL m K → ℂ, Measurable f → LeftInv f →
      IntegralEquiv μ f μ' (fun g ↦ c • f g) := by
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := hμ.qhaar
  obtain ⟨dn', dg', ⟨_, _⟩, ⟨_, _⟩, h'⟩ := hμ'.qhaar
  have n := (haarScalarFactor_pos_of_isHaarMeasure dn dn').ne'
  have g := (haarScalarFactor_pos_of_isHaarMeasure dg dg').ne'
  refine ⟨_, div_ne_zero g n, fun f hf hi =>
    h'.transport (p := id) (r := id) h MGL.isClosed_unip.isClosedEmbedding_subtypeVal
      ?_ ?_ n (fun _ _ ↦ rfl) hf.stronglyMeasurable hi.equiv⟩
  all_goals rw [← isMulLeftInvariant_eq_smul]; exact .id _


theorem IsMeasure.integral_re_pos (hμ : IsMeasure μ) {f : MGL m K → ℂ}
    (hf : Continuous f) (hi : LeftInv f) (ht : Integrable f μ)
    (hn : ∀ g, 0 ≤ (f g).re) {x} (hp : 0 < (f x).re) :
    0 < (∫ g, f g ∂μ).re := by
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := hμ.qhaar
  have hh : IsClosedEmbedding (MGL.unip m K).subtype :=
    MGL.isClosed_unip.isClosedEmbedding_subtypeVal
  let := qHaar_openPos hh dn dg
  have e := h.unique (isQHaar_qHaar hh dn dg) hh hf.stronglyMeasurable hi.equiv
  have t := e.integrable_iff.mp ht
  rw [e.integral_eq]
  refine LT.lt.trans_eq ?_ (integral_re t)
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hf) t.re hn hp.ne'

open scoped Pointwise in
theorem IsMeasure.integrable (hμ : IsMeasure μ) {f : MGL m K → ℂ}
    (hf : Continuous f) (hi : LeftInv f) {S : Set (MGL m K)} (hc : IsCompact S)
    (hs : Function.support f ⊆ (MGL.unip m K : Set (MGL m K)) * S) :
    Integrable f μ := by
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := hμ.qhaar
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine h.integrable_of_compact continuous_subtype_val hf.aestronglyMeasurable hi.equiv hc ?_ hM
  intro g hg
  obtain ⟨u,hu,x,hx,rfl⟩ := hs hg
  exact ⟨u, ⟨⟨u,hu⟩,rfl⟩, x,hx,rfl⟩

end OAI.NumberTheory.Langlands.FiniteRS
