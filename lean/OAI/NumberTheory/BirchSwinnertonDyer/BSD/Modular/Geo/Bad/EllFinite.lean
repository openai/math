module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Abelian scheme kernels over local domains

Elementary finite free argument. Lie helpers for dimension one.
See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

variable {R : Type} [CommRing R]

private lemma finite_of_bc (X : Sch R) [IsProper X.scheme.hom]
    (h : ∀ (k : Type) [Field k] (a : R →+* k), (X.bc a).FiniteFree) :
    IsFinite X.scheme.hom := by
  suffices LocallyQuasiFinite X.scheme.hom from
    IsFinite.of_isProper_of_locallyQuasiFinite _
  apply locallyQuasiFinite_iff_isFinite_fiber.mpr
  intro x
  let a := (Spec.preimage ((Spec (.of R)).fromSpecResidueField x)).hom
  refine (congrArg (fun f => IsFinite (pullback.snd X.scheme.hom f)) (Spec.map_preimage _)).mp ?_
  change IsFinite (pullback.snd _ (spMap a))
  rw [← (X.isPullback_bc a).isoPullback_inv_snd]
  have := h _ a
  have := Sch.FiniteFree.isFinite (X.bc a)
  infer_instance

open IsLocalRing Module

private lemma free_of_fibers [IsLocalRing R] [IsDomain R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : finrank (ResidueField R) (ResidueField R ⊗[R] M) =
      finrank (FractionRing R) (FractionRing R ⊗[R] M)) :
    Module.Free R M := by
  let b := Module.finBasis (ResidueField R) (ResidueField R ⊗[R] M)
  choose v hv using fun i =>
    TensorProduct.mk_surjective R M (ResidueField R) Ideal.Quotient.mk_surjective (b i)
  have hs := span_eq_top_of_tmul_eq_basis v b hv
  apply Module.Free.of_basis (Basis.mk _ hs.ge)
  apply LinearIndependent.of_comp (TensorProduct.mk R (FractionRing R) M 1)
  let K := FractionRing R
  apply LinearIndependent.restrict_scalars (K := K)
  · simp only [Algebra.smul_def, mul_one]
    exact IsFractionRing.injective R K
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · let H := Submodule.span K (Set.range ((TensorProduct.mk R K M 1) ∘ v))
    have hone : ⊤ ≤ Submodule.comap (TensorProduct.mk R K M 1) (H.restrictScalars R) := by
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    change ⊤ ≤ H
    intro x _
    induction x with
    | tmul a m =>
      have : 1 ⊗ₜ[R] m ∈ H := hone (show m ∈ _ from trivial)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using H.smul_mem a this
    | add x y hx hy => exact H.add_mem (hx trivial) (hy trivial)
  · rw [Fintype.card_fin, h]

private lemma ff_of_fibers [IsLocalRing R] [IsDomain R]
    (X : Sch R) [IsProper X.scheme.hom] (d : ℕ)
    (h : ∀ (k : Type) [Field k] (a : R →+* k),
      (X.bc a).FiniteFree ∧ (X.bc a).finOrder = d) :
    X.FiniteFree ∧ X.finOrder = d := by
  have hf := finite_of_bc X (fun k _ a => (h k a).1)
  have := Sch.Aff.of_finite hf
  have := (X.finite_scheme_iff).mp hf
  have deg (k : Type) [Field k] [Algebra R k] : finrank k (k ⊗[R] X.Func) = d :=
    (X.tensorFuncBc k).toLinearEquiv.finrank_eq.trans (h k _).2
  have := free_of_fibers X.Func ((deg _).trans (deg _).symm)
  have : X.FiniteFree := ⟨inferInstance, inferInstance⟩
  exact ⟨this,(Sch.finOrder_bc X (residue R)).symm.trans (h _ _).2⟩

lemma ff_tors [IsLocalRing R] [IsDomain R] {A : GS R} (ha : A.AbDim 1)
    {n : ℕ} (hn : 0 < n) :
    (A.tors n).FiniteFree ∧ (A.tors n).finOrder = n^2 := by
  have := ha.proper
  have : A.Separated := ⟨A.model,inferInstance⟩
  have := GS.isClosedImmersion_kerι (n • 𝟙 A)
  have : IsClosedImmersion (A.torsι n).scheme.left := this
  have hp : IsProper (A.tors n).scheme.hom := by
    rw [← Over.w (A.torsι n).scheme]
    infer_instance
  have : IsProper (A.tors n).space.scheme.hom := hp
  apply ff_of_fibers
  intro k _ a
  have := (ha.bc a).isAV
  refine ⟨(GS.IsAV.finiteHeight (A.bc a)).finiteFree hn, ?_⟩
  exact ((A.bc a).finOrder_tors hn).trans (by rw [(ha.bc a).dim,mul_one])

lemma lie_tors_cyclic [IsLocalRing R] {A : GS R} (ha : A.AbDim 1) {n : ℕ}
    (hn : (n:R) = 0) :
    Nonempty ((A.tors n).Lie ≃ₗ[R] R) := by
  have hinj : Function.Injective (A.torsι n).lie := by
    intro x y e
    apply GS.Lie.ext
    exact Subtype.ext (congrArg GS.Lie.val e)
  have hsur : Function.Surjective (A.torsι n).lie := by
    intro x
    have : n • x = 0 := by rw [← Nat.cast_smul_eq_nsmul R, hn, zero_smul]
    have hx : n • x.val = 0 := by
      simpa only [map_nsmul,map_zero] using! congrArg (GS.Lie.valHom A) this
    refine ⟨⟨⟨x.val, hx⟩, ?_⟩, rfl⟩
    exact Subtype.ext x.reduce_eq_zero
  have := ha.isSmooth
  obtain ⟨_,_⟩ := A.lie_finite_projective
  have : Free R A.Lie := free_of_flat_of_isLocalRing
  have h : finrank R A.Lie = 1 := by
    have : SmoothOfRelativeDimension 1 A.space.scheme.hom := ha.smoothDim
    rw [A.lieTangent.finrank_eq]
    exact Sch.finrank_tangent _ _ _
  let e : A.Lie ≃ₗ[R] R := LinearEquiv.ofFinrankEq _ _ (by simpa using h)
  let i : (A.tors n).Lie ≃ₗ[R] A.Lie := LinearEquiv.ofBijective (A.torsι n).lie ⟨hinj,hsur⟩
  exact ⟨i.trans e⟩

lemma lie_tors_killed (A : GS R) {n : ℕ} (v : (A.tors n).Lie) :
    (n:R) • v = 0 :=
  (Nat.cast_smul_eq_nsmul ..).trans <| GS.Lie.ext <| by
    change GS.Lie.valHom (A.tors n) (n • v) = GS.Lie.valHom (A.tors n) 0
    rw [map_nsmul,map_zero]
    exact GS.tors_nsmul _

/-- A single function detecting the infinitesimal tangent. -/
@[expose] def Detects (G : GS R) (z : G.Func) : Prop :=
  ∀ v : G.Lie, (G.eval v.val z).snd = 0 → v = 0

lemma eval_fst (G : GS R) (z : G.Func) (v : G.Lie) :
    (G.eval v.val z).fst = G.eval (0 : G.pt (.id R)) z := by
  rw [← v.reduce_eq_zero, GS.eval_map]
  rfl

lemma eval_smul (G : GS R) (z : G.Func) (v : G.Lie) (r : R) :
    (G.eval (r • v).val z).snd = r * (G.eval v.val z).snd := by
  rw [GS.Lie.smul_val, GS.eval_map]
  rfl

lemma eval_zero (G : GS R) (z : G.Func) :
    (G.eval (0 : G.Lie).val z).snd = 0 := by
  simpa using eval_smul G z 0 0

lemma lie_ext (G : GS R) [G.Aff] (v : G.Lie)
    (h : ∀ z, (G.eval v.val z).snd = 0) : v = 0 := by
  apply GS.Lie.ext
  apply GS.eval_injective
  apply RingHom.ext
  intro z
  ext
  · rw [eval_fst, eval_fst]
  · rw [h, eval_zero]

lemma detects_of_rank_one {k : Type} [Field k] (G : GS k) [G.Aff]
    (e : G.Lie ≃ₗ[k] k) :
    ∃ z, Detects G z := by
  have h : ∃ z, (G.eval (e.symm 1).val z).snd ≠ 0 := by
    by_contra! h
    exact (show e.symm 1 ≠ 0 by simp) (lie_ext G (e.symm 1) h)
  obtain ⟨z,hz⟩ := h
  refine ⟨z, fun v hv => ?_⟩
  have he : e v • e.symm 1 = v := by simp [← map_smul]
  rw [← he, eval_smul] at hv
  simpa using (mul_eq_zero.mp hv).resolve_right hz

lemma detects_of_killed_unit (A : GS R) {n : ℕ} (hn : IsUnit (n:R)) :
    Detects (A.tors n) 0 := by
  intro v _
  have := lie_tors_killed A v
  exact (IsUnit.smul_eq_zero hn).mp this

lemma exists_detects {k : Type} [Field k] {A : GS k} (ha : A.AbDim 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ z, Detects (A.tors n) z := by
  have := (ff_tors ha hn).1
  by_cases h : (n : k) = 0
  · exact detects_of_rank_one _ (lie_tors_cyclic ha h).some
  · exact ⟨_, detects_of_killed_unit _ (isUnit_iff_ne_zero.mpr h)⟩

lemma detects_zero_impossible {k : Type} [Field k] {A : GS k} (ha : A.AbDim 1)
    {n : ℕ} (hn : (n:k) = 0) : ¬ Detects (A.tors n) 0 := by
  intro h
  obtain ⟨e⟩ := lie_tors_cyclic ha hn
  exact (show e.symm 1 ≠ 0 by simp) (h (e.symm 1) (by simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
