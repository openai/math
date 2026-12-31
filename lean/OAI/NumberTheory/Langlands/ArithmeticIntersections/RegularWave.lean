module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinWave
public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
public import OAI.NumberTheory.Langlands.ArtinInduction
import OAI.NumberTheory.Langlands.EulerData.Completed
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.Param.ProfiniteBrauer
import OAI.NumberTheory.Langlands.ParamInd

public section

open NumberField MeasureTheory
open scoped ContDiff Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Langlands

private noncomputable def regular (G : Type) [Group G] [TopologicalSpace G] : Param G :=
  Param.ind 1 (⊥ : Subgroup G).subtypeₜ

private lemma char_regular {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] (g : G) :
    (regular G).char g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let H : Subgroup G := ⊥
  have hd := Param.goodInd_subtype H (isOpen_discrete ..)
  have hr : H.subtypeₜ.toMonoidHom.range = ⊥ := Subgroup.range_subtype H
  rw [regular]; split
  · rename_i hg; subst g
    rw [Param.char_one_group, Param.dim_ind _ hd, hr]; simp
  · rename_i hg
    refine Param.char_ind_zero _ hd ?_
    rw [hr]
    intro x
    induction x using QuotientGroup.induction_on with
    | H x => simpa [QuotientGroup.eq, mul_eq_one_iff_eq_inv]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma regular_comp (i : K →ₐ[ℚ] AlgClosure ℚ) :
    ∃ f : ClosureHom ℚ K,
      (regular Gal(K/ℚ)).comp (AbsGal.res i) = Param.ind 1 f.galMap := by
  let f := ClosureHom.ofEmb _ i.toRingHom i.commutes
  have hf : f.base.Finite := (RingHom.finite_algebraMap (A := ℚ) (B := K)).mpr inferInstance
  have he (σ) : σ ∈ f.range ↔ AbsGal.res i σ = 1 := by
    rw [f.mem_range_iff hf, ClosureHom.ofEmb_emb]
    change (∀ x, σ (i x) = i x) ↔ _
    simp_rw [← AbsGal.map_res i σ]
    exact ⟨fun h ↦ AlgEquiv.ext fun x ↦ i.injective (h x), fun h x ↦ by rw [h]; rfl⟩
  let a : AbsGal K →ₜ* (⊥ : Subgroup Gal(K/ℚ)) := 1
  refine ⟨f,?_⟩
  rw [regular, Param.ind_restrict _ (a := a)
    (Param.goodInd_subtype _ (isOpen_discrete ..)) f.goodInd_galMap 1, Param.comp_one]
  · intro x
    rw [mul_one, one_mul]
    exact (he _).mp ⟨x,rfl⟩
  · intro g
    obtain ⟨σ,rfl⟩ := AbsGal.res_surjective i g
    exact ⟨σ,1,by simp⟩
  · intro σ h eqn
    have : h = 1 := Subsingleton.elim ..
    subst h
    rw [mul_one, one_mul, map_one] at eqn
    obtain ⟨x,hx⟩ := (he _).mpr eqn
    exact ⟨x,hx,rfl⟩

variable [ArtinTheory] [FiniteArtinTheory] [ParamFamily.InductionTheory]
  [LocalWeil.IndFiniteAPI]

private lemma explicit_regular :
    artinExplicit (regular Gal(K/ℚ)).char = (1 : HeckeChar K).euler.explicit := by
  let i : K →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  obtain ⟨f,hf⟩ := regular_comp i
  have hi := ArtinPull.euler f (artinPull_one _) 1
  rw [(FiniteArtinTheory.explicit _ i).artinExplicit_eq, hf, ← artinEuler_one]
  exact hi.explicit ((artinLaws ..).tempered (fun _ ↦ by simp)).growth
    ((artinLaws ..).continuation (fun _ ↦ by simp))

variable [ArtinComparison]

/-- P1 example uni:regular: Dedekind-zeta trace from identity indicator. -/
lemma IsLieWave.dedekind
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    {W : LieWave Gal(K/ℚ)} (hw : IsLieWave S h W)
    (hm : MatchesFrob K S h)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    W.L (fun z ↦ if z.2 = 1 then f z.1.toAdd else 0) =
      (Module.finrank ℚ K : ℂ)⁻¹ * (1 : HeckeChar K).euler.trace f := by
  let n : ℂ := Module.finrank ℚ K
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have eqn := hw.artin hm (regular Gal(K/ℚ)).rep (f := fun x ↦ n⁻¹ * f x)
    (contDiff_const.mul hf) hc.mul_left
  rw [Param.char_rep, explicit_regular, ExplicitData.trace_const_mul,
    EulerData.explicit_trace _ hc] at eqn
  rw [← eqn]
  congr 1
  funext z
  rw [char_regular, IsGalois.card_aut_eq_finrank]
  split
  · rw [mul_comm _ (f _), mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · rw [mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
