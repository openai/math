module

public import OAI.NumberTheory.Langlands.Adjunction
public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.DualProof
import OAI.NumberTheory.Langlands.IndSpec.CompactIso
import OAI.NumberTheory.Langlands.HilbRep.SmoothTranspose

/-!
# Dual adjunction by smooth transposition

A nonzero smooth intertwiner from a unitary irreducible yields a nonzero
(and hence dense) transpose back. Apply Frobenius and the pairing of induced
representations.
-/

namespace OAI.NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

namespace HilbRep

open scoped InnerProductSpace
variable {π σ σ' : HilbRep G}

lemma dense_intertwiner (hi : π.Irred)
    (T : σ.Smooth →L[ℂ] π.Smooth) (hne : T ≠ 0)
    (h : ∀ g x, T (σ.sρ g x) = π.sρ g (T x)) : DenseRange T := by
  have hs : ∀ g v, v ∈ T.range → π.sρ g v ∈ T.range := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, h g x⟩
  apply π.dense_smooth hs
  refine hi.dense (S := T.range.map π.sVal.toLinearMap) ?_ ?_
  · rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, hs g v hv, rfl⟩
  · intro hh
    apply hne
    refine ContinuousLinearMap.ext fun x => Smooth.ext ?_
    have hx : (T x).val ∈ T.range.map π.sVal.toLinearMap := ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [hh] at hx
    exact hx

lemma transpose_dense (hu : π.Unitary) (hi : π.Irred)
    {e : σ' ≃ₗᵢ[ℂ] σ} (hp : σ'.Paired σ e)
    (T : π.Smooth →L[ℂ] σ.Smooth) (hne : T ≠ 0)
    (h : ∀ g x, T (π.sρ g x) = σ.sρ g (T x)) : σ'.SmoothTo π := by
  obtain ⟨U, hU, hadj⟩ := exists_smooth_transpose hu.paired hp T h
  refine ⟨U, dense_intertwiner hi U ?_ hU, hU⟩
  rintro rfl
  apply hne
  refine ContinuousLinearMap.ext fun x => Smooth.ext ?_
  change (T x).val = 0
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right]
  obtain ⟨y, rfl⟩ := e.surjective y
  refine σ'.denseRange_sVal.induction_on y (isClosed_eq
    (e.continuous.inner continuous_const) continuous_const) fun z => ?_
  change ⟪e z.val, (T x).val⟫_ℂ = 0
  rw [← hadj]
  simp

end HilbRep

namespace IndSpec.Geometry

variable {P M : Type} [Group P] [TopologicalSpace P]
  [Group M] [TopologicalSpace M] [IsMatrixLie M]
  {s : IndSpec G P M} [s.Sound] (d : s.Geometry)

include d in
lemma adjunction : s.Adjunction := by
  intro π hu hi τ hτ χ χ' hχ T hne h
  obtain ⟨L, hL, ev⟩ := s.frobenius (τ.twist χ) π T h
  have hn : L ≠ 0 := by
    rintro rfl
    apply hne
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← ev]
    simp
  let := d.compact_H
  let pr : P →ₜ* M := ⟨s.proj, d.proj⟩
  have hunit (p : s.H) (v) : ‖(τ.twist χ).ρ (s.proj p) v‖ = ‖v‖ := by
    have hc : ‖(χ (s.proj p) : ℂ)‖ = 1 := norm_char_eq_one (χ.comp pr) s.H p
    rw [HilbRep.twist_ρ, norm_smul, hc, one_mul]
    exact hτ _ _
  obtain ⟨e, hp, -⟩ := paired (hτ.paired.twist χ χ' hχ) d hunit
  exact HilbRep.transpose_dense hu hi hp.symm L hn hL

end IndSpec.Geometry

public theorem proveAdjunction [HasArchInd] [HasLowerRegular] : HasArchAdjunction where
  lowerAdjunction s K _ _ _ := (s.lower_regular K).toGeometry.adjunction

end OAI.NumberTheory.Langlands
