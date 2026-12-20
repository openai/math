module

public import OAI.Analysis.Nonarchimedean.FieldExtensions
public import OAI.Analysis.Nonarchimedean.ContractiveHom

/-!
# The Berkovich spectrum

A point of the spectrum is a multiplicative seminorm bounded by the ambient norm.
Pointwise evaluation embeds the spectrum as a compact Hausdorff subspace of
`R → ℝ≥0`. Each point has a normed residue field through which all its
realizations by contractive homomorphisms factor.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

@[expose] public section BerkovichSpectrum

variable (R : Type u) [SeminormedCommRing R]

/-- The Berkovich spectrum of a nonarchimedean seminormed ring. -/
structure BerkovichSpectrum where
  val : Valuation R ℝ≥0
  apply_le_nnnorm : ∀ x, val x ≤ ‖x‖₊

namespace BerkovichSpectrum

variable {R}

instance : TopologicalSpace (BerkovichSpectrum R) :=
  .induced (fun v ↦ (v.val : R → ℝ≥0)) inferInstance

theorem isEmbedding_eval : Topology.IsEmbedding (fun v : BerkovichSpectrum R ↦ (v.val : R → ℝ≥0)) where
  eq_induced := rfl
  injective := by
    rintro ⟨v, _⟩ ⟨w, _⟩ h
    cases DFunLike.coe_injective h
    rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → BerkovichSpectrum R) :
    Continuous f ↔ ∀ x, Continuous fun a ↦ (f a).val x :=
  isEmbedding_eval.continuous_iff.trans continuous_pi_iff

theorem continuous_eval (x : R) : Continuous (fun v : BerkovichSpectrum R ↦ v.val x) :=
  (continuous_iff id).mp continuous_id x

instance : T2Space (BerkovichSpectrum R) := isEmbedding_eval.t2Space

instance : CompactSpace (BerkovichSpectrum R) where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun U _ ↦ by
    have h (x : R) :
        ∃ r ∈ Set.Icc 0 ‖x‖₊, Tendsto (fun v ↦ v.val x) (U : Filter (BerkovichSpectrum R)) (𝓝 r) :=
      isCompact_Icc.ultrafilter_le_nhds' (U.map fun (v : BerkovichSpectrum R) ↦ v.val x)
        (show ∀ᶠ v in (U : Filter (BerkovichSpectrum R)), v.val x ∈ Set.Icc 0 ‖x‖₊ from
          Eventually.of_forall fun v ↦ ⟨zero_le, v.apply_le_nnnorm x⟩)
    choose w hw ht using h
    refine ⟨⟨{
      toFun := w
      map_zero' := tendsto_nhds_unique (ht 0) (by simp)
      map_one' := tendsto_nhds_unique (ht 1) (by simp)
      map_mul' x y := tendsto_nhds_unique (ht _) (by simp_rw [map_mul]; exact (ht x).mul (ht y))
      map_add_le_max' x y :=
        le_of_tendsto_of_tendsto' (ht _) ((ht x).max (ht y)) (fun v ↦ v.val.map_add _ _) },
      fun x ↦ (hw x).2⟩, Set.mem_univ _, tendsto_id'.mp ?_⟩
    exact isEmbedding_eval.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr ht)

end BerkovichSpectrum

end BerkovichSpectrum

namespace BerkovichSpectrum

section Fraction

variable {R K L : Type*} [CommRing R] [NormedField K] [NormedField L]

private theorem exists_fractionRing_lift (f : R →+* K) (g : R →+* L)
    (h : ∀ x, ‖g x‖ = ‖f x‖) (frac : ∀ z, ∃ a b, z = f a / f b) :
    ∃ k : K →+*₁ L, ∀ x, k (f x) = g x := by
  let s := f.rangeRestrict
  have hs := f.rangeRestrict_surjective
  have : IsFractionRing f.range K := .of_field _ _ (fun z => by
    obtain ⟨a, b, e⟩ := frac z; exact ⟨s a, s b, e⟩)
  let t := s.liftOfSurjective hs ⟨g, fun x hx => by
    replace hx : f x = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    rw [RingHom.mem_ker, ← norm_eq_zero, h, hx, norm_zero]⟩
  have ht (x) : t (s x) = g x := RingHom.liftOfSurjective_comp_apply ..
  have inj : Function.Injective t := (injective_iff_map_eq_zero t).mpr (fun x hx => by
    obtain ⟨x, rfl⟩ := hs x
    rw [ht, ← norm_eq_zero, h, norm_eq_zero] at hx
    exact Subtype.ext hx)
  let k : K →+* L := IsFractionRing.lift inj
  have hk (x) : k (f x) = g x :=
    (IsFractionRing.lift_algebraMap inj (s x)).trans (ht x)
  refine ⟨⟨k, ?_⟩, hk⟩
  intro z
  obtain ⟨a, b, rfl⟩ := frac z
  rw [map_div₀, hk, hk, norm_div, norm_div, h, h]

end Fraction

variable {R : Type u} [SeminormedCommRing R]

/-- A point is realized in the fraction field of the quotient by its kernel.
Every realization in a normed field factors through this one. -/
public theorem exists_residueField (v : BerkovichSpectrum R) :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K)
      (f : R →+*₁ K), (∀ x, ‖f x‖₊ = v.val x) ∧
      ∀ (L : Type u) [NormedField L] (g : R →+*₁ L),
        (∀ x, ‖g x‖₊ = v.val x) → ∃ k : K →+*₁ L, k.comp f = g := by
  obtain ⟨K, _, _, f, hf, frac⟩ := exists_normedField_of_valuation v.val
  refine ⟨_, _, inferInstance,
    ⟨f, fun x => (hf x).le.trans (NNReal.coe_le_coe.mpr (v.apply_le_nnnorm x))⟩,
    fun x => NNReal.eq (hf x), ?_⟩
  intro L _ g hg
  obtain ⟨k, hk⟩ := exists_fractionRing_lift f g.toRingHom (fun x => (hf x).symm ▸
    congrArg NNReal.toReal (hg x)) frac
  exact ⟨k, ContractiveHom.ext hk⟩

end BerkovichSpectrum

end OAI.Analysis.Nonarchimedean
