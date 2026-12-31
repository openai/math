module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.LocalArc

/-!
# Contacts under limiting transport
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory _root_.Topology Set
open scoped Pointwise ENNReal
open Filter

/-- Weak domination is closed for open-target tests, by inner regularity.
Here the RHS is only outer regular off 1, so conclude off 1. -/
theorem FiniteOffOne.map_le_of_closure
    {X Y K : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [One Y] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace K]
    {ν : Measure Y} (hν : FiniteOffOne ν) {μ : Measure X} [μ.InnerRegular]
    {f : K → X → Y} (hf : Continuous (Function.uncurry f)) {k : K}
    (h : k ∈ closure {a | μ.map (f a) ≤ ν})
    (hz : μ.map (f k) {1} = 0) : μ.map (f k) ≤ ν := by
  have hm (a) : Measurable (f a) := (hf.comp (continuous_const.prodMk continuous_id)).measurable
  have hl (U) (ho : IsOpen U) : μ.map (f k) U ≤ ν U := by
    rw [Measure.map_apply (hm _) ho.measurableSet,
        (ho.measurableSet.preimage (hm _)).measure_eq_iSup_isCompact]
    refine iSup_le fun S => iSup_le fun hs => iSup_le fun hc => ?_
    have hd : ({k} : Set K) ×ˢ S ⊆ Function.uncurry f ⁻¹' U := by
      rintro ⟨a,x⟩ ⟨ha,hx⟩
      change a = k at ha
      subst a
      exact hs hx

    obtain ⟨A,B,oA,_,hk,hS,e⟩ :=
      generalized_tube_lemma isCompact_singleton hc (ho.preimage hf) hd
    obtain ⟨a,ha,hla⟩ := mem_closure_iff.mp h A oA (hk rfl)
    have hla' := (show μ.map (f a) ≤ ν from hla) U
    rw [Measure.map_apply (hm _) ho.measurableSet] at hla'
    exact (measure_mono (fun x hx => @e (a,x) ⟨ha,hS hx⟩)).trans hla'
  let S := ({1}ᶜ : Set Y)
  let i := (Subtype.val : S → Y)
  have ho : IsOpen S := isClosed_singleton.isOpen_compl
  have hi : MeasurableEmbedding i := .subtype_coe ho.measurableSet
  have he : ((μ.map (f k)).comap i).map i = μ.map (f k) := by
    rw [hi.map_comap, Subtype.range_val]
    exact Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff,S] using hz)
  rw [← he, ← hν.map_comap]
  refine Measure.map_mono ?_ hi.measurable
  have := hν.comap
  have := ho.locallyCompactSpace
  intro s
  rw [s.measure_eq_iInf_isOpen (ν.comap i)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => (measure_mono hs).trans ?_
  rw [hi.comap_apply, hi.comap_apply]
  exact hl _ (ho.isOpenMap_subtype_val _ hU)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace PlacePt
variable {x y : PlacePt K} {k : K}

private lemma transport_contact_le (h : k ∈ transport x y) :
    x.contact.map (fun z => (1,k) * z * (1,k)⁻¹) ≤ y.contact := by
  have := x.good_contact.finite.innerRegular
  refine y.good_contact.finite.map_le_of_closure
    (f := fun k z => (1,k) * z * (1,k)⁻¹) (by fun_prop)
    (closure_mono ?_ h) ?_
  · rintro _ ⟨u,rfl,rfl⟩
    simp only [mem_ofPred_eq, contact_smul]
    have e : (fun z : TimeGroup K => (1,u.2) * z * (1,u.2)⁻¹) = (fun z => u * z * u⁻¹) := by
      ext <;> simp [mul_comm]
    exact (congrArg (fun f => x.contact.map f) e).le
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        show (fun z : TimeGroup K => (1,k) * z * (1,k)⁻¹) ⁻¹' {1} = {1} by
          ext z
          change (1,k) * z * (1,k)⁻¹ = 1 ↔ z = 1
          rw [mul_inv_eq_one]; simp]
    exact x.good_contact.finite.zero

theorem transport_contact (h : k ∈ transport x y) :
    x.contact.map (fun z => (1,k) * z * (1,k)⁻¹) = y.contact := by
  refine le_antisymm (transport_contact_le h) ?_
  refine le_trans ?_ (Measure.map_mono (transport_contact_le (inv_mem_transport h)) (by fun_prop))
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, show ((1,k⁻¹) : TimeGroup K) = (1,k)⁻¹ by simp,
    inv_inv, mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one]
  rw [Measure.map_id']

end PlacePt

namespace LocalArc

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : Place F} {w : Place E}
  {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)

/-- A comap identity given the relative local degree. -/
theorem fieldContact_comap {n : ℕ}
    (hn : absDegree w.Comp = n * absDegree v.Comp) :
    Q.fieldContact = n • P.fieldContact.comap b.a.map := by
  ext s hs
  have hp := (ZF.subtype_isOpenEmbedding K ι).measurableEmbedding
  have hq := (ZF.subtype_isOpenEmbedding K ι').measurableEmbedding
  have hm := b.a.map_isOpenEmbedding.measurableEmbedding
  rw [Q.fieldContact_eq, P.fieldContact_eq, Measure.smul_apply, Measure.smul_apply,
      hm.comap_apply, Measure.smul_apply, hp.comap_apply, hq.comap_apply,
      ← PlacePt.transport_contact b.carries, Measure.map_apply (by fun_prop)
        (hp.measurableSet_image' (hm.measurableSet_image' hs)), hn, mul_smul]
  congr 3
  rw [image_image]
  simp only [MotionArc.subtype_map]
  symm
  have hi : Function.Injective (fun z : TimeGroup K => (1,b.a.k) * z * (1,b.a.k)⁻¹) :=
    fun _ _ h => mul_left_cancel (mul_right_cancel h)
  simpa only [image_image] using preimage_image_eq (ZF.subtype K ι' '' s) hi

theorem map_fieldContact {n : ℕ}
    (hn : absDegree w.Comp = n * absDegree v.Comp) :
    Q.fieldContact.map b.a.map = n • P.fieldContact.restrict (range b.a.map) := by
  rw [b.fieldContact_comap hn,
    Measure.map_smul _ b.a.map_isOpenEmbedding.measurableEmbedding.measurable.aemeasurable,
      b.a.map_isOpenEmbedding.measurableEmbedding.map_comap]
