module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Packets
import Mathlib.FieldTheory.PrimitiveElement
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Tag by a primitive element

A closed set over qbar can be recovered from a slice of a set
cut by integer equations, with one extra coordinate, itself
only ranging over a finite set.

Cf. also analogous polynomial lifting in
`OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus.Return` (`clear_den`);
here it's simpler, and we use existing lemmas for lifting,
clearing denominators and primitive elements.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Tile MvPolynomial IntermediateField

variable {ι κ : Type}

private lemma common_param (p : Finset (MvPolynomial ι qbar)) :
    ∃ a : qbar, ∀ f ∈ p,
      f ∈ range (MvPolynomial.map (Polynomial.aeval (R := ℚ) a).toRingHom) := by
  let E := adjoin ℚ (p.biUnion MvPolynomial.coeffs : Set qbar)
  have : FiniteDimensional ℚ E :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  -- cf. OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.primitive_exists (non-cached);
  -- lift step also as in Mathlib FieldTheory.PrimitiveElement
  obtain ⟨b,hb⟩ := Field.exists_primitive_element ℚ E
  let a : qbar := b.val
  have e : ℚ⟮a⟯ = E := by
    rw [← lift_adjoin_simple ℚ E b]
    exact (congrArg IntermediateField.lift hb).trans (lift_top ..)
  refine ⟨a, fun f hf => mem_range_map_iff_coeffs_subset.mpr (fun z hz => ?_)⟩
  change z ∈ (Polynomial.aeval a).range
  rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic a), e]
  exact subset_adjoin _ _ (Finset.mem_biUnion.mpr ⟨f,hf,hz⟩)

private lemma poly_specialize (i : ι → κ) (k : κ) (a : qbar) (f : MvPolynomial ι qbar)
    (hf : f ∈ range (MvPolynomial.map (Polynomial.aeval (R := ℚ) a).toRingHom)) :
    ∃ g : MvPolynomial κ ℚ, ∀ z : κ → ℂ, z k = a → aeval z g = aeval (z ∘ i) f := by
  obtain ⟨p,rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.aeval (X k) c, fun z e => ?_⟩
    rw [← Polynomial.aeval_algHom_apply, aeval_X, e, map_C, aeval_C]
    exact Polynomial.aeval_algHom_apply qbar.val a c
  | add p q ih jh =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨h,hh⟩ := jh
    exact ⟨g + h, fun z e => by rw [_root_.map_add, _root_.map_add, _root_.map_add, hg z e, hh z e]⟩
  | mul_X p j ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g * X (i j), fun z e => by simp [hg z e]⟩

private lemma clear_zero (g : MvPolynomial κ ℚ) :
    ∃ u : MvPolynomial κ ℤ, ∀ z : κ → ℂ, aeval z u = 0 ↔ aeval z g = 0 := by
  obtain ⟨d,hd,u,hu⟩ := Groups.clear_poly_denoms_int g
  exact ⟨u, fun z => by rw [← aeval_map_algebraMap ℚ z u, hu]; simp [hd]⟩

private lemma finite_root (k : κ) (a : qbar) :
    ∃ p : MvPolynomial κ ℤ,
      (∀ z : κ → ℂ, z k = a → aeval z p = 0) ∧
      ((fun z => z k) '' {z : κ → ℂ | aeval z p = 0}).Finite := by
  obtain ⟨f,hf,ha⟩ := mem_algebraicClosure_iff.mp a.2
  obtain ⟨p,hp⟩ := clear_zero (Polynomial.aeval (X k) f)
  simp_rw [← Polynomial.aeval_algHom_apply, aeval_X] at hp
  refine ⟨p, fun z e => by rw [hp, e]; exact ha, (f.rootSet_finite ℂ).subset ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact Polynomial.mem_rootSet.mpr ⟨hf,(hp z).mp hz⟩

lemma finite_zero [Finite κ] (z : κ → qbar) :
    ∃ P : Set (MvPolynomial κ ℤ), P.Finite ∧ (fun k => (z k : ℂ)) ∈ zeros P ∧
      (zeros P).Finite := by
  choose p hp fp using fun k => finite_root k (z k)
  refine ⟨range p, finite_range _, ?_, ?_⟩
  · rintro _ ⟨k,rfl⟩
    exact hp k _ rfl
  · exact (Finite.pi' fp).subset fun x hx k => ⟨_, hx _ (mem_range_self k),rfl⟩

lemma tag [Finite ι] (i : ι → κ) (k : κ) {s : Set (ι → ℂ)} (hs : ZC s) (d : Defined s) :
    ∃ (a : qbar) (P : Set (MvPolynomial κ ℤ)), P.Finite ∧
      (∀ z : κ → ℂ, z k = a → (z ∈ zeros P ↔ z ∘ i ∈ s)) ∧
      ((fun z => z k) '' zeros P).Finite := by
  obtain ⟨p,hp⟩ := hs.equations_q d Imm.id QMorph.id
  obtain ⟨a,h⟩ := common_param p
  choose g hg using fun f : p => poly_specialize i k a f (h f f.property)
  choose u hu using fun f => clear_zero (g f)
  obtain ⟨v,hv,fv⟩ := finite_root k a
  refine ⟨a, insert v (range u), (finite_range _).insert _, fun z e => ?_, ?_⟩
  · rw [hp]
    constructor
    · intro hz f hf
      exact (hg ⟨f,hf⟩ z e).symm.trans
        ((hu _ z).mp (hz _ (mem_insert_of_mem _ (mem_range_self _))))
    · rintro hz w (rfl | ⟨f,rfl⟩)
      · exact hv z e
      · rw [hu, hg f z e]
        exact hz f f.2
  · exact fv.subset (image_mono fun _ hz => hz v (mem_insert _ _))

lemma finite_cheap {P : Set (MvPolynomial κ ℤ)} (h : P.Finite) :
    ∃ n, ∀ p ∈ P, Cheap n p := by
  let f (p : MvPolynomial κ ℤ) := p.support.sup (fun d => (p.coeff d).natAbs)
  use h.toFinset.sup (fun p => max p.totalDegree (f p))
  intro p hp
  rw [← h.mem_toFinset] at hp
  refine Cheap.mono (n := max p.totalDegree (f p)) ⟨le_max_left .., ?_⟩
    (Finset.le_sup (f := fun q => max (totalDegree q) (f q)) hp)
  intro d
  by_cases hd : p.coeff d = 0
  · simp [hd]
  · exact le_trans (b := f p)
      (Finset.le_sup (f := fun d => (p.coeff d).natAbs) (mem_support_iff.mpr hd)) (le_max_right ..)

end OAI.AlgebraicGeometry.ZilberPink.Listing
