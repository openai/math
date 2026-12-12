module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.FinitePlace
public import Mathlib.RingTheory.Frobenius
public import OAI.NumberTheory.Transcendence.Arith.Relative

/-! # Finite Galois extension transport

Rename a finite Galois extension across field isomorphisms, matching
places, inertia and arithmetic Frobenius. In particular this lets us
move external Artin data to subfields of ℂ without changing Euler factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open OAI.NumberTheory.Transcendence.Arith

variable (k l K L : Type) [Field k] [Field l] [Field K] [Field L]
  [Algebra k l] [Algebra K L]

/-- Identify two field extensions. -/
structure Square where
  bot : k ≃+* K
  top : l ≃+* L
  comm : (algebraMap K L).comp bot.toRingHom = top.toRingHom.comp (algebraMap k l)

namespace Square

variable {k l K L} (e : Square k l K L)

/-- Identify Galois groups. -/
def gal : Gal(l/k) ≃* Gal(L/K) :=
  letI : Algebra k K := e.bot.toRingHom.toAlgebra
  letI : Algebra k L := ((algebraMap K L).comp e.bot.toRingHom).toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : l ≃ₐ[k] L := { e.top with commutes' := DFunLike.congr_fun e.comm.symm }
  f.autCongr.trans (AlgEquiv.extendScalarsHomOfSurjective e.bot.surjective)

theorem gal_apply_top (g : Gal(l/k)) (x : l) :
    e.gal g (e.top x) = e.top (g x) := by
  change e.top (g (e.top.symm (e.top x))) = _
  rw [RingEquiv.symm_apply_apply]

variable [NumberField k] [NumberField l] [NumberField K] [NumberField L]

theorem below (w : FinPlace L) :
    (finPlaceEquiv e.top w).comap (algebraMap k l) =
      finPlaceEquiv e.bot (w.comap (algebraMap K L)) := by
  rw [finPlaceEquiv_apply, finPlaceEquiv_apply, ← FinPlace.comap_comp, ← e.comm,
    FinPlace.comap_comp]

open RingOfIntegers

omit [NumberField k] [NumberField K] in
private theorem congruence (w : FinPlace L) (g : Gal(l/k)) (n : ℕ) :
    (∀ x : 𝓞 l, g • x - x ^ n ∈ (finPlaceEquiv e.top w).asIdeal) ↔
    (∀ x : 𝓞 L, e.gal g • x - x ^ n ∈ w.asIdeal) := by
  let f := mapRingEquiv e.top
  rw [f.surjective.forall]
  refine forall_congr' fun x => ?_
  change f (g • x - x ^ n) ∈ w.asIdeal ↔ _
  rw [map_sub, map_pow, show e.gal g • f x = f (g • x) from Subtype.ext (gal_apply_top ..)]

theorem frob [IsGalois k l] [IsGalois K L] (w : FinPlace L) (g : Gal(l/k)) :
    IsArithFrobAt (𝓞 k) g (finPlaceEquiv e.top w).asIdeal ↔
    IsArithFrobAt (𝓞 K) (e.gal g) w.asIdeal := by
  change (∀ x : 𝓞 l,
      g • x - x ^ ((finPlaceEquiv e.top w).comap
        (algebraMap k l)).asIdeal.absNorm ∈ (finPlaceEquiv e.top w).asIdeal) ↔ _
  rw [congruence, below, absNorm_finPlaceEquiv]
  rfl

omit [NumberField k] [NumberField K] in
theorem inertia (w : FinPlace L) :
    ((finPlaceEquiv e.top w).asIdeal.inertia Gal(l/k)).map e.gal.toMonoidHom =
      w.asIdeal.inertia Gal(L/K) := by
  ext g
  obtain ⟨g, rfl⟩ := e.gal.surjective g
  change e.gal.toMonoidHom g ∈ _ ↔ _
  rw [Subgroup.mem_map_iff_mem e.gal.injective]
  simpa only [pow_one] using! (e.congruence w g 1)

end Square

open OAI.NumberTheory.Transcendence

/-- Realize both fields (and the embedding) in ℂ. -/
theorem exists_square [NumberField K] [NumberField L] [IsGalois K L] :
    ∃ (k l : IntermediateField ℚ ℂ) (h : k ≤ l),
      NumberField k ∧ NumberField l ∧
      letI := incAlg h
      IsGalois k l ∧ Nonempty (Square k l K L) := by
  let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let g := f.comp (IsScalarTower.toAlgHom ℚ K L)
  let k := g.fieldRange
  let l := f.fieldRange
  have h : k ≤ l := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩
  let a : K ≃+* k := g.equivFieldRange.toRingEquiv
  let b : L ≃+* l := f.equivFieldRange.toRingEquiv
  let := incAlg h
  refine ⟨k, l, h, of_ringEquiv _ _ a, of_ringEquiv _ _ b, ?_, ⟨a.symm, b.symm, ?_⟩⟩
  · exact IsGalois.of_equiv_equiv (f := a) (g := b) rfl
  · ext x
    apply b.injective
    change algebraMap k l (a (a.symm _)) = b (b.symm _)
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end OAI.NumberTheory.ExtendedRiemannHypothesis
