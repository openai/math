module

public import OAI.NumberTheory.Langlands.ArchGLDefs
import OAI.NumberTheory.Langlands.ArchGL.BlockL2
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.ArchGL.Split
import OAI.NumberTheory.Langlands.HilbRepCentral

/-! Explicit square integrability modulo the center for archimedean blocks.
Here we restate this on the quotient, rather than on the determinant-norm-one group. -/

namespace OAI.NumberTheory.Langlands.ArchGL

open _root_.MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

section
variable {n : ℕ} {π : HilbRep (MGL n K)} (hu : π.Unitary) (hi : π.Irred)
include hu hi

local notation "G" => MGL n K
local notation "Z" => Subgroup.center G
local notation "Q" => G ⧸ Z

omit [LocalFld K] [IsArch K] in
private lemma descent (v w : π) :
    ∃ f : Q → ℝ, Continuous f ∧ ∀ g : G, f g = ‖⟪v, π.ρ g w⟫_ℂ‖ ^ 2 := by
  obtain ⟨χ, hc⟩ := π.exists_central hu hi (Z).subtype continuous_subtype_val
    (fun z g ↦ (Subgroup.mem_center_iff.mp z.property g).symm)
  change ∀ z : Z, ∀ x, π.ρ z.val x = _ at hc
  have := hi.1
  obtain ⟨e, he⟩ := exists_ne (0 : π)
  let h (g : G) := ‖⟪v, π.ρ g w⟫_ℂ‖ ^ 2
  have resp (a b : G) (hab : QuotientGroup.leftRel Z a b) : h a = h b := by
    let z : Z := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
    have ne := hu z.val e
    rw [hc, norm_smul] at ne
    have nu : ‖(χ z : ℂ)‖ = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.mpr he) (ne.trans (one_mul _).symm)
    unfold h
    rw [← show a * z.val = b from mul_inv_cancel_left _ _, π.ρ_mul, hc, map_smul,
      inner_smul_right, norm_mul, nu, one_mul]
  refine ⟨Quotient.lift h resp, (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_,
    fun _ ↦ rfl⟩
  exact (continuous_const.inner (π.continuous_ρ w)).norm.pow 2

private lemma l2 [NeZero n] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure (detShell n K)) [μ.IsHaarMeasure]
    {e : π} (he : ‖e‖ = 1) (h : MemLp (fun g => ⟪e, π.ρ g.val e⟫_ℂ) 2 μ)
    (v w : π) :
    Integrable (fun g ↦ ‖⟪v, π.ρ g.val w⟫_ℂ‖ ^ 2) μ := by
  obtain ⟨d, hd, ho⟩ := shell_orthogonality hu hi he h
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  by_contra ht
  have t := ho v v w w
  simp only [Complex.conj_mul', inner_self_eq_norm_sq_to_K] at t
  simp only [← Complex.ofReal_pow, integral_complex_ofReal, integral_undef ht] at t
  simpa [hd.ne', hv, hw] using t.symm

private lemma quotient_l2 [NeZero n] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure (detShell n K)) [μ.IsHaarMeasure]
    {e : π} (he : ‖e‖ = 1) (h : MemLp (fun g => ⟪e, π.ρ g.val e⟫_ℂ) 2 μ) :
    letI : MeasurableSpace Q := borel Q
    ∃ ν : Measure Q, ν.IsHaarMeasure ∧
      ∀ v w : π, ∃ f : Q → ℝ, Continuous f ∧ Integrable f ν ∧
        ∀ g : G, f g = ‖⟪v, π.ρ g w⟫_ℂ‖ ^ 2 := by
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let r := QuotientGroup.mk' Z
  let p := r.comp (detShell n K).subtype
  have cp : Continuous p := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have mp := cp.measurable
  have hp : Function.Surjective p := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨⟨z, g⟩, rfl⟩ := (splitEquiv n K).surjective g
    have z1 : r (split n K z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr <| Subgroup.mem_center_iff.mpr fun t ↦
        (split_commute z t).symm
    refine ⟨g, ?_⟩
    rw [splitEquiv_apply, map_mul, z1, one_mul]
    rfl
  let ν := μ.map p
  have good (v w : π) : ∃ f : Q → ℝ, Continuous f ∧ Integrable f ν ∧
      ∀ g : G, f g = ‖⟪v, π.ρ g w⟫_ℂ‖ ^ 2 := by
    obtain ⟨f, fc, hf⟩ := descent hu hi v w
    refine ⟨f, fc, (integrable_map_measure fc.aestronglyMeasurable mp.aemeasurable).mpr ?_, hf⟩
    exact (l2 hu hi μ he h v w).congr (ae_of_all μ fun g ↦ (hf _).symm)
  refine ⟨ν, ?_, good⟩
  have : ν.IsMulLeftInvariant := isMulLeftInvariant_map p.toMulHom mp hp
  have : ν.IsOpenPosMeasure := by
    constructor
    intro U op ne
    rw [show ν = μ.map p from rfl, map_apply mp op.measurableSet]
    exact (op.preimage cp).measure_pos μ (ne.preimage hp) |>.ne'
  -- Pushforward is locally finite already by the coefficient estimates.
  have : IsLocallyFiniteMeasure ν := by
    constructor
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨f, fc, fi, hf⟩ := good (π.ρ g e) e
    have eq : f g = 1 := by
      rw [hf, inner_self_eq_norm_sq_to_K, hu, he]
      norm_num
    refine ⟨_, fc.continuousAt.preimage_mem_nhds (le_mem_nhds ?_), fi.measure_ge_lt_top
      (by norm_num : (0 : ℝ) < 1 / 2)⟩
    change _ < f g
    rw [eq]
    norm_num
  constructor

end

/-- The blocks used to define `ArchTempered` are indeed blocks (P6 pu:blocks):
unitary irreducible and square integrable modulo the center. -/
public theorem block_mod_center (b : ArchBlock) (hd : b.degree = absDegree K) (hb : b.Unitary) :
    let σ := b.rep K
    let L := MGL b.dim K
    let P := L ⧸ Subgroup.center L
    letI : MeasurableSpace P := borel P
    σ.Unitary ∧ σ.Irred ∧
      ∃ ν : Measure P, ν.IsHaarMeasure ∧
        ∀ v w : σ, ∃ f : P → ℝ, Continuous f ∧ Integrable f ν ∧
          ∀ g : L, f g = ‖⟪v, σ.ρ g w⟫_ℂ‖ ^ 2 := by
  borelize K
  have : NeZero b.dim := ⟨by cases b <;> simp [ArchBlock.dim]⟩
  have hu := block_unitary b hd hb
  have hi := block_irred b hd
  obtain ⟨e, he, h⟩ := block_square b hd Measure.haar
  exact ⟨hu, hi, quotient_l2 hu hi Measure.haar he h⟩

end OAI.NumberTheory.Langlands.ArchGL
