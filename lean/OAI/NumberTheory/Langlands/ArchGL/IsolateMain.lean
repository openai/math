module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
public import OAI.NumberTheory.Langlands.ArchGL.Presentation
import OAI.NumberTheory.Langlands.ArchGL.BlockL2
import OAI.NumberTheory.Langlands.ArchGL.Isolation.Projection
import OAI.NumberTheory.Langlands.ArchGL.Symmetry
import OAI.NumberTheory.Langlands.HilbDual.DetTwist

/-!
# Isolation of weight three

The L¹ discrete coefficient gives an isolating projector for the determinant-shell
restriction. With central character fixed on the positive scalar, that isolates
the representation.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArchGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

private lemma gap [MeasurableSpace K] [BorelSpace K] (hd : absDegree K = 1)
    (μ : Measure (detShell 2 K)) [μ.IsHaarMeasure] :
    ∃ g h : detShell 2 K → ℂ, Continuous g ∧ HasCompactSupport g ∧
      Continuous h ∧ Integrable h μ ∧
      (∫ t, h t * (∫ x, conj (g x) * g (x*t) ∂μ) ∂μ) ≠ 0 ∧
      ∀ (π : HilbDual (MGL 2 K)), (∀ z, π.central (z ^ 2) = 1) →
      ∀ v w, (∫ t, h t * ⟪w, π.rep.ρ t.val v⟫_ℂ ∂μ) ≠ 0 →
        (fun g => discreteCoeff 3 ((toRealC hd).mgl g)) ∈ π.rep.diagonal := by
  let τ := realDiscrete hd 3
  have hu : τ.Unitary := realDiscrete_unitary hd 2
  have hi : τ.Irred := realDiscrete_irred hd 2
  obtain ⟨e,he,hc⟩ := realDiscrete_coeff hd 2
  change τ at e
  change ‖e‖ = 1 at he
  change ∀ g, ⟪e, τ.ρ g e⟫_ℂ = discreteCoeff 3 _ at hc
  let c := fun g : detShell 2 K => ⟪e, τ.ρ g.val e⟫_ℂ
  have ha : MemLp c 2 μ ∧ Integrable c μ := by
    unfold c
    simp_rw [hc]
    obtain ⟨h,h'⟩ := discreteCoeff_estimates hd μ (show 2 ≤ 3 by decide)
    exact ⟨h,h' le_rfl⟩
  obtain ⟨d, -, H⟩ := shell_orthogonality hu hi he ha.1
  have hc' : Continuous c :=
    continuous_const.inner ((τ.continuous_ρ e).comp continuous_subtype_val)
  have h1 : c 1 = 1 := by
    change ⟪e, τ.ρ 1 e⟫_ℂ = _
    simp [inner_self_eq_norm_sq_to_K, he]
  have hh (a z) : (∫ x, c x * conj (c (a⁻¹*x*z)) ∂μ) = d * c a * conj (c z) := by
    unfold c
    rw [inner_conj_symm, ← H]
    congr 1
    ext x
    rw [mul_assoc, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, τ.ρ_mul, τ.ρ_mul,
      ← hu.inner_left, mul_comm]
  have hcc : Continuous fun g => conj (c g) := hc'.star
  have hic : Integrable (fun g => conj (c g)) μ :=
    ha.2.mono hcc.aestronglyMeasurable (by simp)
  obtain ⟨g,hg,hg',hn⟩ := Isolation.bump μ hcc (by simp [h1])
  refine ⟨g, _, hg, hg', hcc, hic, hn, fun π hπ v w hv => ?_⟩
  obtain ⟨x,hx⟩ := Isolation.diagonal (π.unitary.res _) hc' h1 ha.2 hh (v := v) (w := w) hv
  change π.rep at x
  refine ⟨x, funext fun g => ?_⟩
  obtain ⟨⟨r,g⟩, rfl⟩ := (splitEquiv 2 K).surjective g
  have hs (x) : π.rep.ρ (split 2 K r) x = x := by
    change π.rep.ρ (MGL.scalar _ (splitScalar 2 K r)) x = _
    obtain ⟨z,hz⟩ := splitScalar_sq hd 2 r
    rw [← hz, π.ρ_scalar, hπ]
    simp
  change ⟪x, π.rep.ρ (split 2 K r * g.val) x⟫_ℂ = discreteCoeff (2+1)
    ((toRealC hd).mgl (split 2 K r * g.val))
  rw [discreteCoeff_split, π.rep.ρ_mul, hs]
  exact (congrFun hx g).trans (hc _)

public theorem isolate_of [HasArchTower] : Isolate where
  gap hd μ _ := by
    obtain ⟨g,h,a,b,c,d,e,H⟩ := gap hd μ
    refine ⟨g,h,a,b,c,d,e, fun π hπ v w hv => ?_⟩
    have hi := iso_realDiscrete hd 2 π.unitary π.irred (H π hπ v w hv)
    have hi' := (rep_plane_zero hd 2).trans hi.symm
    exact (of_block (.plane 2 0) hd.symm (by rfl)).congr hi'
  twist {K} _ _ _ π h χ hu ht := by
    change Of _ _ at h
    have hd : absDegree K = 1 := (h.valid.degree (.plane 2 0) (by simp)).symm
    have hi := (Of.iso_block (b := .plane 2 0) h).trans (rep_plane_zero hd 2)
    apply HilbDual.eq_of_isIso
    exact (π.rep_detTwist χ hu).trans ((hi.twist _).trans
      ((realDiscrete_twist hd 2 χ hu ht).trans hi.symm))

end OAI.NumberTheory.Langlands.ArchGL
