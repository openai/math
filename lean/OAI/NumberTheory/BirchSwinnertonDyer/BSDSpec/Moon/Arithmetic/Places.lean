module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF.Trait
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Geo.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Models over rings of integers

On an open of Spec 𝓞 K:

* Closed points are finite places (all but finitely many).
* The local completion gives lifts of Frobenius and inertia.
* For a good system realized throughout the open, the dual of the
  realizing representation satisfies the hypotheses on number-field
  systems (`IsPure`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory NumberField Filter BSD
namespace BSDSpec.Moon.Arithmetic

open Abelian Trace
noncomputable section

variable {K : Type} [Field K] [NumberField K] [Places K]
  {X : Scheme.{0}} {η : Spec (.of K) ⟶ X}

private abbrev integers (K : Type) [Field K] := Spec (.of (𝓞 K))

private def point (v : FPlace K) : CP (integers K) :=
  ⟨⟨v.asIdeal, inferInstance⟩,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (inferInstance : v.asIdeal.IsMaximal)⟩

private lemma q_point (v : FPlace K) : (point v).q = v.q := by
  rw [v.q_eq, Ideal.absNorm_apply]
  refine (Nat.card_congr ((Scheme.Spec.residueFieldIso _ _).commRingCatIsoToRingEquiv).toEquiv).trans ?_
  exact (Nat.card_congr (Equiv.ofBijective _ v.asIdeal.bijective_algebraMap_quotient_residueField)).symm

private lemma point_bijective : Function.Bijective (point (K := K)) := by
  constructor
  · intro v w e
    have e' : v.asIdeal = w.asIdeal := congrArg (fun x => PrimeSpectrum.asIdeal x.val) e
    apply FPlace.equivPrime.injective
    ext : 1; exact e'
  · rintro ⟨⟨P, hp⟩, hc⟩
    have : P.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨P, hp⟩).mp hc
    obtain ⟨v, hv⟩ := FPlace.equivPrime.surjective ⟨P, hp, NeZero.ne _⟩
    exact ⟨v, Subtype.ext (PrimeSpectrum.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv))⟩

private lemma cofinite_points (s : Set (integers K)) (ho : IsOpen s) (hn : s.Nonempty) :
    ∀ᶠ v : FPlace K in cofinite, (point v).val ∈ s := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨_, ⟨y, rfl⟩, hy, h⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := 𝓞 K)).exists_subset_of_mem_open hx ho
  have ne : (y : K) ≠ 0 := by
    intro hz
    have : y = 0 := Subtype.ext hz
    exact hy (this.symm ▸ zero_mem _)
  filter_upwards [FPlace.eventually_norm_eq_one ne] with v hv
  exact h ((v.norm_algebraMap_int_lt y).not.mp (not_lt.mpr hv.ge))

local instance : FiniteTypeZ (integers K) := (Base.integers K).model.ft

variable [FiniteTypeZ X] (j : X ⟶ integers K) [IsOpenImmersion j]

include j in
omit [Places K] in
private lemma dimension [Nonempty X] : dim X = 1 := by
  rw [Geo.dim_flat_qf j]
  exact Geo.dim_spec_integer _

open IsLocalRing

private lemma lifts (hj : η ≫ j = integersPt K)
    (x : CP X) (v : FPlace K) (hv : x.map j = point v) :
    Lift η x x.q v.arithFrob⁻¹ ∧
      ∀ σ ∈ v.inertia, Lift η x 1 σ := by
  let a := Spec.map (CommRingCat.ofHom v.intMap)
  have e : a (closedPoint _) = j x :=
    (show a (closedPoint _) = (point v).val from
      PrimeSpectrum.ext (Ideal.ext (v.intMap_mem_maximalIdeal))).trans
      (congrArg Subtype.val hv).symm
  have h : Set.range a ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    apply ((specializes_closedPoint y).map a.continuous).mem_open j.isOpenEmbedding.isOpen_range
    exact ⟨x, e.symm⟩
  let b := IsOpenImmersion.lift j a h
  have hb : b ≫ j = a := by simp [b]
  have be : b (closedPoint _) = x := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hb, e]
  have square : Spec.map (CommRingCat.ofHom (algebraMap (LocalInt v.Completion) v.Completion)) ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap K v.Completion)) ≫ η := by
    rw [← cancel_mono j, Category.assoc, hb, Category.assoc, hj]
    unfold a integersPt
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg _ (CommRingCat.hom_ext (RingHom.ext (fun z => rfl)))
  rw [← x.q_open j, hv, q_point, ← v.card_localRes, ← be]
  constructor
  · have := NF.lift_frob b square v.prolong
    rw [map_inv] at this
    exact this
  · rintro _ ⟨τ, hτ, rfl⟩
    exact NF.lift_inertia b square v.prolong hτ

omit [FiniteTypeZ X] in
public lemma compare (goal : LiftGoal)
    {j : X ⟶ Spec (.of (𝓞 K))} [IsOpenImmersion j] (hj : η ≫ j = integersPt K)
    {Λ : Factors X} {w : ℕ} (hg : Good Λ w)
    {V : Rho (Galois K)} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    (hw : Weak ℓ V.char)
    (hu : ∀ x : CP X, Unram η V x)
    (hΛ : fiber η V = Λ) :
    dim X = 1 ∧
    (∃ E, IsPure (standard K) ℓ E w V.dual) ∧
    ∃ u : CP X → FPlace K, Function.Injective u ∧
      (∀ᶠ v in cofinite, v ∈ Set.range u) ∧
      (∀ x, (u x).q = x.q ∧ V.dual.roots (u x).arithFrob = Λ x) := by
  have h : Model η := (Base.integers K).model.of_open j hj
  have := h.ft
  have := h.integral
  refine ⟨dimension j, ?_⟩
  obtain ⟨-, E, f, p⟩ := hg
  choose u hu' using fun x : CP X => point_bijective.surjective (x.map j)
  have him : ∀ᶠ v in cofinite, v ∈ Set.range u := by
    filter_upwards [cofinite_points _ j.isOpenEmbedding.isOpen_range (Set.range_nonempty j)]
      with v hv
    obtain ⟨x, hx⟩ := (CP.range_open j _).mpr hv
    exact ⟨x, point_bijective.injective ((hu' x).trans hx)⟩
  have eq (x : CP X) : (u x).q = x.q ∧ V.dual.roots (u x).arithFrob = Λ x := by
    rw [← q_point, hu', x.q_open j]
    rw [Rho.roots_dual, ← Rho.roots_inv, ← hΛ,
      (goal η h x).2 _ (hu x) _ (lifts j hj x _ (hu' x).symm).1]
    exact ⟨rfl, rfl⟩
  have inj : Function.Injective u := by
    intro x y e
    apply CP.injective_open j
    rw [← hu', ← hu', e]
  refine ⟨⟨E, f, ?_, ?_, ?_⟩, u, inj, him, eq⟩
  · exact (hw.comp continuous_inv).congr fun σ => (V.char_dual σ).symm
  · change ∀ᶠ v : FPlace K in cofinite, v.inertia ≤ _
    rw [Rho.ker_dual]
    apply him.mono
    rintro _ ⟨x, rfl⟩ σ hσ
    exact hu x _ ((lifts j hj x _ (hu' x).symm).2 σ hσ)
  · change ∀ᶠ v : FPlace K in cofinite, PureAt E v.q w (V.dual.roots v.arithFrob)
    apply him.mono
    rintro _ ⟨x, rfl⟩
    rw [(eq x).1, (eq x).2]
    exact p x

end
end BSDSpec.Moon.Arithmetic

end OAI.NumberTheory.BirchSwinnertonDyer
