module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.Atom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
open Set Filter Topology MeasureTheory
open Cyc Common.Hodge WeilGroup

variable {p : Nat.Primes}

/-! ### Conjugating the chart -/

section

open WeilGroup Cyc

variable (s : GalAbs ℚ_[p])

private def con (i : WeilGroup p) : WeilGroup p :=
  mk (s * gal i * s⁻¹) i.deg (by
    rw [← degree_iff, map_mul, map_mul, degree_gal, map_inv]
    rw [mul_comm _ (ZHat.gen ^ _), mul_inv_cancel_right])

private lemma con_cont : Continuous (con s) :=
  (((continuous_const.mul gal.continuous).mul continuous_const).prodMk
    degree.continuous).subtype_mk _

@[no_expose]
def conjugate : WeilGroup p ≃ₜ* WeilGroup p where
  toFun := con s
  invFun := con s⁻¹
  left_inv i := WeilGroup.ext (by simp only [con, gal_mk]; group) rfl
  right_inv i := WeilGroup.ext (by simp only [con, gal_mk]; group) rfl
  map_mul' i j := WeilGroup.ext (by simp only [con, gal_mk, map_mul]; group) rfl
  continuous_toFun := con_cont _
  continuous_invFun := con_cont _

@[simp] lemma conjugate_deg (i) : (conjugate s i).deg = i.deg := by rfl
lemma conjugate_gal (i) : gal (conjugate s i) = s * gal i * s⁻¹ := by rfl
lemma conjugate_inverse (i) : conjugate s⁻¹ i = (conjugate s).symm i := by rfl

lemma measurePreserving_conjugate : MeasurePreserving (conjugate s) := by
  have : Measure.Regular (volume : Measure (WeilGroup p)) :=
    inferInstanceAs (Measure.Regular (Measure.haarMeasure (unitFiber p)))
  have hm : Measurable (conjugate s) := (conjugate s).continuous.measurable
  refine ⟨hm, ?_⟩
  let μ := Measure.map (conjugate s) volume
  have : μ.Regular := Measure.Regular.map (conjugate s).toHomeomorph
  have : μ.IsHaarMeasure := (conjugate s).isHaarMeasure_map _
  have e := Measure.isMulLeftInvariant_eq_smul_of_regular μ volume
  have one : μ {i | i.deg = 0} = 1 := by
    unfold μ
    rw [Measure.map_apply hm (isOpen_deg _).measurableSet]
    exact volume_deg_zero
  rw [e, Measure.smul_apply, volume_deg_zero, ENNReal.smul_def, smul_eq_mul, mul_one] at one
  rwa [show μ.haarScalarFactor volume = 1 by exact_mod_cast one, one_smul] at e

open Common Common.Hodge

private lemma layer_conjugate {S T : Set (WeilGroup p)}
    (h : ∀ i ∈ T, conjugate s⁻¹ i ∈ S) {x : TiltInt p} (hx : x ∈ layer S) :
    s • x ∈ layer T := by
  refine ⟨smul_mem_sep s hx.1, fun i hi => ?_⟩
  have hh := hx.2 _ (h i hi)
  rwa [conjugate_gal, inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at hh

private lemma χ_conjugate (i) : χ (conjugate s i) = χ i := by
  let c := cyc ℚ_[p] p
  change c (gal (conjugate s i)) = c (gal i)
  rw [conjugate_gal, map_mul, map_mul, map_inv, mul_comm (c s), mul_inv_cancel_right]

variable (A : Chart p)

-- extends `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Chart.translate` incl proof along same lines.
@[no_expose] def translate : Chart p where
  S := conjugate s⁻¹ ⁻¹' A.S
  sub := by
    intro i hi
    have hi' := mem_J.mp (A.sub hi)
    apply mem_J.mpr
    rwa [conjugate_deg, χ_conjugate] at hi'
  t := s • A.t
  mem := layer_conjugate s (fun _ h => h) A.mem
  wt := A.wt
  v_t := (v_smul ..).trans A.v_t
  pos := A.pos
  minimal x hx h := by
    have h' := A.minimal (s⁻¹ • x) (layer_conjugate s⁻¹ (by
      intro i hi
      rwa [inv_inv, mem_preimage, conjugate_inverse, ContinuousMulEquiv.symm_apply_apply]) hx)
    simpa using h' (by simpa)

lemma translate_t : (translate s A).t = s • A.t := by rfl
lemma translate_wt : (translate s A).wt = A.wt := by rfl

lemma translate_H (i) : conjugate s i ∈ (translate s A).H ↔ i ∈ A.H := by
  change _ ∧ _ ↔ _ ∧ _
  rw [conjugate_deg, conjugate_gal, translate_t, mul_smul, inv_smul_smul, mul_smul,
    smul_left_cancel_iff]
end

/-! ### Transporting halos -/

section

variable (i : WeilGroup p) (s : GalAbs ℚ_[p])

/-- Weil-label transport. -/
def carry : WeilGroup p ≃ₜ WeilGroup p :=
  (conjugate s).toHomeomorph.trans (Homeomorph.mulLeft i)

lemma carry_apply (j) : carry i s j = i * conjugate s j := rfl

lemma carry_deg (j) : (carry i s j).deg = i.deg + j.deg := by simp [carry_apply]

lemma carry_mem (j U) : carry i s j ∈ carry i s '' U ↔ j ∈ U :=
  (carry i s).injective.mem_set_image

lemma carry_mul (j g) : carry i s (j*g) = carry i s j * conjugate s g := by
  simp [carry_apply, mul_assoc]

lemma measure_carry (U) : volume.real (carry i s '' U) = volume.real U := by
  have h : MeasurePreserving (carry i s) :=
    (measurePreserving_mul_left volume i).comp (measurePreserving_conjugate s)
  rw [measureReal_def, ← h.measure_preimage_emb (carry i s).measurableEmbedding,
    preimage_image_eq _ (carry i s).injective, measureReal_def]

lemma pair_halo (A : Chart p) (j : WeilGroup p) (K K' : ℝ) :
    ∃ U, Halo A j K' U ∧ Halo (translate s A) (carry i s j) K (carry i s '' U) := by
  obtain ⟨W,hj,hW⟩ := exists_halo A j K'
  obtain ⟨V,hj',hV⟩ := exists_halo (translate s A) (carry i s j) K
  let U := W ∩ (carry i s) ⁻¹' V
  have hU : Halo A j K' U := by
    refine ⟨hW.clopen.inter (hV.clopen.preimage (carry i s).continuous),
      ⟨_,hj,hj'⟩, ?_, fun _ h => hW.deg _ h.1, fun _ h => hW.near _ h.1⟩
    intro g hg k
    simp only [U, mem_inter_iff, mem_preimage, carry_mul]
    exact congrArg₂ And (hW.stable g hg k)
      (hV.stable _ ((translate_H ..).mpr hg) (carry i s k))
  have sub : carry i s '' U ⊆ V := image_subset_iff.mpr inter_subset_right
  refine ⟨U,hU, ?_, hU.ne.image _, ?_,
    fun _ h => hV.deg _ (sub h), fun _ h => hV.near _ (sub h)⟩
  · rw [Homeomorph.image_eq_preimage_symm]
    exact hU.clopen.preimage (carry i s).symm.continuous
  intro g hg k
  obtain ⟨g,rfl⟩ := (conjugate s).surjective g
  obtain ⟨k,rfl⟩ := (carry i s).surjective k
  dsimp only
  rw [← carry_mul, carry_mem, carry_mem]
  exact hU.stable g ((translate_H ..).mp hg) k
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
