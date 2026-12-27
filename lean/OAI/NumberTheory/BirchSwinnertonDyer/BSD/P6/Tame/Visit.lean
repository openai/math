module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Edge
public import Mathlib.Order.Filter.Cocardinal
import Mathlib.Data.Finsupp.Encodable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension

/-!
# Points specialized at generic field embeddings
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Common Filter
open scoped Bay LocalNorm
variable (E : EC ℚ) (p q : Nat.Primes)


section

variable {S : Type} [CommRing S] [Algebra ℚ S] [Algebra.FiniteType ℚ S]

private lemma coord_count : Countable S := by
  obtain ⟨ι,_,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℚ S)
  have : Countable (MvPolynomial ι ℚ) :=
    AddMonoidAlgebra.coeffEquiv.injective.countable
  exact hf.countable

open scoped RingTheory

private lemma count_ker [IsDomain S] (h : ringKrullDim S = 1) :
    ({f : S →+* Ω q | RingHom.ker f ≠ ⊥} : Set _).Countable := by
  have : Countable S := coord_count
  have := Algebra.FiniteType.isNoetherianRing ℚ S
  have h1 : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr (by simp [h])
  have : Countable (Ideal S) := Function.Surjective.countable
    (f := fun t : Finset S => Ideal.span t) (fun I => IsNoetherian.noetherian I)
  let A := {I : Ideal S // I.IsMaximal}
  let g (I : A) (u : S ⧸ I.val →ₐ[ℚ] Ω q) := u.toRingHom.comp (Ideal.Quotient.mk _)
  refine (Set.countable_iUnion (t := fun I => Set.range (g I)) ?_).mono ?_
  · intro I
    have := I.property
    let := Ideal.Quotient.field I.val
    have := finite_of_finite_type_of_isJacobsonRing ℚ (S ⧸ I.val)
    exact Set.countable_range _
  · intro f hf
    let I : A := ⟨_, Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h1 _ hf (RingHom.ker_isPrime f)⟩
    exact Set.mem_iUnion.mpr ⟨I, (Ideal.Quotient.lift I.val f fun _ h => h).toRatAlgHom,rfl⟩

end


lemma ff_countable : Countable (FF E) := by
  obtain ⟨c,_⟩ := E.space.exists_affChart_nontrivial
  let := c.a.toAlgebra
  have : Algebra.FiniteType ℚ c.S := c.finiteType
  have : Countable c.S := coord_count
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  refine Function.Surjective.countable (f := fun x : c.S × c.S =>
    algebraMap _ _ x.1 / algebraMap _ _ x.2) fun y => ?_
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective c.S y
  exact ⟨(a,b),e⟩

private lemma generic_chart (c : E.space.AffChart) :
    ∀ᶠ P in cocountable, c.contains P → E.space.Generic (P : E.space.pts (Ω q)) := by
  cases subsingleton_or_nontrivial c.S
  · refine Eventually.of_forall fun P h => ?_
    have := c.nontrivial ((c.contains_iff P).mp h)
    exact (not_nontrivial_iff_subsingleton.mpr ‹_› this).elim
  rw [Filter.Eventually, mem_cocountable]
  let := c.a.toAlgebra
  have : Algebra.FiniteType ℚ c.S := c.finiteType
  have dim : E.space.dim = 1 := E.dim_eq_one
  refine ((count_ker q (S := c.S) (by simp [c.dim, dim])).image
    (fun f => E.space.map f (Subsingleton.elim ..) c.pt)).mono ?_
  intro P h
  obtain ⟨hp,n⟩ := Classical.not_imp.mp h
  obtain ⟨f,e,rfl⟩ := c.exists_lift hp
  refine ⟨f,fun h => n ((c.generic_map_pt_iff f e).mpr fun t =>
    isUnit_iff_ne_zero.mpr fun z => ?_),rfl⟩
  exact (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
    ((RingHom.ker_eq_bot_iff_eq_zero f).mp h t z)


theorem generic_visit : ∀ᶠ P in cocountable, ∃ i, visit E q i = P := by
  obtain ⟨ι,_,c,hc⟩ := E.space.exists_finite_atlas
  filter_upwards [eventually_all.mpr (fun i => generic_chart E q (c i))] with P h
  obtain ⟨i,hp⟩ := hc.exists_contains P
  obtain ⟨j,_,e⟩ := (h i hp).exists_map_eta
  exact ⟨j,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
