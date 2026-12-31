module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum

/-! Passage to levels for the marker list, via spectral coherence. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Chime

open ArithmeticIntersections ED WireSys FundamentalCurve
open scoped InnerProductSpace

variable {d J : Type} [Fintype d]

theorem Born.lesser {K : Type} [Group K] [TopologicalSpace K]
    {H : HilbRep (TimeGroup K)} {χ : Chime K d} {U : K → J}
    (b : χ.Born H U) (q : LieQuotient K)
    (h : ∀ g k, q.proj g = q.proj k → U g = U k) : χ.Lesser q := by
  classical
  obtain ⟨v, hv, hf⟩ := b
  intro g k hg
  have hc (r s : d → ℂ) : χ.cross r s g = χ.cross r s k := by
    rw [← hv.cross_v r s (1,g), ← hv.cross_v r s (1,k)]
    have he : ((1,g) : TimeGroup K) = (1,k)*(1,k⁻¹*g) := by simp
    rw [he, map_mul, mul_apply_eq_comp, hf _ (h _ _ (by simp [hg]))]
  ext i j
  simpa [cross, Pi.single_apply] using hc (Pi.single i 1) (Pi.single j 1)

open Tower

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {χ : Chime T.K d}

theorem Born.realized {U : T.K → J} (b : χ.Born T.heightRep U)
    (spec : T.HeightSpectrum)
    (q₀ : LieQuotient T.K) (h : ∀ g k, q₀.proj g = q₀.proj k → U g = U k) :
    χ.Realized T := by
  have hl := b.lesser q₀ h
  refine ⟨q₀, hl, ?_⟩
  obtain ⟨v, hv, hf⟩ := b
  intro q hq
  let L : T.Level := .lie q
  have hm (r : d → ℂ) : (v r).val ∈ L.height := by
    rw [spec.fixed]
    intro k hk
    apply hf (1,k) _ r
    change U k = U 1
    apply h
    have he : q.proj k = 1 := L.proj_eq_one k |>.mpr hk
    simpa using congrArg (LieQuotient.projOfLE hq) he
  let w : (d → ℂ) →ₗ[ℂ] L.height :=
    (T.height.subtype.comp v).codRestrict _ hm
  refine ⟨w, L.unitary_heightRep, ?_⟩
  intro r s z
  obtain ⟨z, rfl⟩ : ∃ a, TimeGroup.map q.proj a = z := by
    obtain ⟨g,hg⟩ := q.proj_surjective z.2
    exact ⟨(z.1, g), Prod.ext rfl hg⟩
  rw [TimeGroup.map_apply_snd, (hl.mono hq).push_cross, ← hv.cross_v r s z]
  have e : _ = (L.heightRep.ρ (TimeGroup.map q.proj z) (w s)).val :=
    spec.intertwine L.le_full z (w s) (v s) rfl
  exact (congrArg (fun x => ⟪(w r).val, x⟫_ℂ) e.symm :)

end OAI.NumberTheory.Langlands.BlochKato.TP.Chime
