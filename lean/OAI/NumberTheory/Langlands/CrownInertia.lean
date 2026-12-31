module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.DArtin
public import OAI.ArithmeticGeometry.Langlands.Cyclo
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.Gal
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.FinPlace.UnramDisc
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The motion inertia surjects onto the cyclotomic units. -/

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open IsCyclotomicExtension

open IntermediateField
attribute [local instance high] IntermediateField.algebra'

private lemma field (N : ℕ) [NeZero N] : ∃ E : GField, IsCyclotomicExtension {N} ℚ E := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) N
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let F : LField := ⟨ℚ⟮ζ⟯,IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)⟩
  have : IsCyclotomicExtension {N} ℚ F := IsCyclotomicExtension.equiv {N} ℚ ℚ⟮ζ⟯ F.isoSubfieldAlg.symm
  exact ⟨⟨F,isGalois {N} ℚ F⟩,this⟩

private lemma full {p : Nat.Primes} (k : ℕ) (E : GField)
    [IsCyclotomicExtension {p.val ^ (k+1)} ℚ E] {v : FinPlace E} (h : v.p = p) :
    v.inertia ℚ = ⊤ := by
  have := v.liesOver_val h
  apply Subgroup.eq_top_of_card_eq
  rw [v.card_inertia ℚ,IsGalois.card_aut_eq_finrank,
    Rat.finrank (p.val ^ (k + 1)) E,Nat.totient_prime_pow_succ p.property,
    v.ramIdx_rat_eq_int,Rat.ramificationIdx_eq_of_prime_pow p k E]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [ArtinContact K]
variable (x : PlacePt K) {p : Nat.Primes} (h : x.rational = FinPlace.ratEquiv.symm p)
  (a : ℤ_[p]ˣ)

include h

private lemma inertia_finite (k : ℕ) :
    ∃ g : K, (1,g) ∈ x.D ∧ PadicInt.toZModPow (k+1) (cyclo ℚ p (GalCompact.gal K g)).val =
      PadicInt.toZModPow (k+1) a.val := by
  let N := p.val ^ (k+1)
  obtain ⟨E,hE⟩ := field N
  have hh := (x.restrict_rational E.base).trans h
  obtain ⟨v,hv,vp⟩ : ∃ v : FinPlace E, x.place E.base = v ∧ v.p = p := by
    cases e : x.place E.base with
    | infinite => rw [e,Place.restrict_infinite] at hh; contradiction
    | finite v =>
      rw [e,Place.restrict_finite,v.restrict_rat,Place.finite_inj,Equiv.apply_eq_iff_eq] at hh
      exact ⟨v,rfl,hh⟩
  obtain ⟨σ,hs⟩ := (autEquivPow E (Polynomial.cyclotomic.irreducible_rat
    (NeZero.pos N))).surjective
      (Units.map (PadicInt.toZModPow (k+1)).toMonoidHom a)
  obtain ⟨⟨t,g⟩,hg,e⟩ := (x.one_mem_DOn_artin E v hv σ).mpr (by rw [full k E vp]; trivial)
  change (t,GalCompact.artin K E g) = (1,σ) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨g,hg,ZMod.val_injective _ ((zeta_spec N ℚ E).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)⟩
  trans GalCompact.artin K E g (zeta N ℚ E)
  · apply E.emb.injective
    rw [map_pow,GalCompact.artin_apply,E.emb_proj,cyclo_spec p _ _ (by
      rw [← map_pow,(zeta_spec N ℚ E).pow_eq_one,map_one])]
  · exact ((zeta_spec N ℚ E).autToPow_spec ℚ _).symm.trans
      (congrArg (fun i => zeta N ℚ E ^ i.val.val) hs)

public theorem PlacePt.inertia_cyclo :
    ∃ g : K, (1,g) ∈ x.D ∧ cyclo ℚ p (GalCompact.gal K g) = a := by
  have z : IsCompact {g : K | (1,g) ∈ x.D} :=
    (x.D.isClosed'.preimage (continuous_const.prodMk continuous_id)).isCompact
  have c := (z.image (Units.continuous_val.comp
    ((cyclo ℚ p).continuous.comp (GalCompact.gal K).continuous))).isClosed
  obtain ⟨g,hg,e⟩ := c.closure_subset (a := a.val) (Metric.mem_closure_iff.mpr (by
    intro ε hp
    have q : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hp (inv_lt_one_of_one_lt₀ q)
    obtain ⟨g,hg,e⟩ := inertia_finite x h a k
    refine ⟨_, ⟨g,hg,rfl⟩, lt_of_le_of_lt ?_ ((pow_le_pow_of_le_one
      (inv_nonneg.mpr ((zero_le_one.trans q.le))) (inv_lt_one_of_one_lt₀ q).le
        (Nat.le_succ k)).trans_lt hk)⟩
    rw [dist_eq_norm_sub, inv_pow, ← zpow_natCast, ← zpow_neg,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub,sub_eq_zero]
    exact e.symm))
  exact ⟨g,hg,Units.ext e⟩

end OAI.NumberTheory.Langlands
