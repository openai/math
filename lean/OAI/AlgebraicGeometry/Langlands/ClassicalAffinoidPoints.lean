module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import OAI.AlgebraicGeometry.Langlands.Berk.Gauss
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Classical points of strict affinoids

Every prime ideal is the kernel of a Berkovich point. Over an algebraically
closed field, maximal ideals correspond to classical points and these are dense.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

open Affinoid

omit [IsUltrametricDist A] [CompleteSpace A] in
lemma nontrivial (x : Berk A) : Nontrivial A :=
  ⟨0,1,fun he => by simpa using congrArg x he⟩

variable (K) in
include K in
lemma exists_generic [IsDomain A] : ∃ x : Berk A, ∀ a, x a = 0 → a = 0 := by
  obtain ⟨n,f,hf,hi⟩ := normalization K A
  obtain ⟨x,hx⟩ := surjective_finite f hf hi (gauss _ K)
  let := f.toAlgebra
  have : Module.Finite (TateAlg (Fin n) K) A := hf
  let I := RingHom.ker (x.val K)
  have hc : I.comap (algebraMap (TateAlg (Fin n) K) A) = ⊥ := by
    apply bot_unique
    intro a ha
    have hz : map f x a = 0 := (x.val_eq_zero K (f a)).mp ha
    rwa [hx, gauss_apply, norm_eq_zero] at hz
  refine ⟨x,fun a ha => ?_⟩
  have : a ∈ I := (x.val_eq_zero K a).mpr ha
  rwa [Ideal.eq_bot_of_under_eq_bot hc] at this

variable (K)

include K in
lemma exists_prime (I : Ideal A) (hI : I.IsPrime) :
    ∃ x : Berk A, ∀ a, x a = 0 ↔ a ∈ I := by
  have := Affinoid.isClosed K I
  obtain ⟨x,hx⟩ := exists_generic K (A := A ⧸ I)
  refine ⟨map (Ideal.Quotient.mkₐ K I) x, fun a => ?_⟩
  rw [map_apply, Ideal.Quotient.mkₐ_eq_mk, ← Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨hx _,fun h => by rw [h, map_zero]⟩

include K in
lemma isNilpotent_iff (a : A) : IsNilpotent a ↔ ∀ x : Berk A, x a = 0 := by
  constructor
  · intro h x
    exact (x.val_eq_zero K _).mp ((h.map (x.val K)).eq_zero)
  · intro h
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    obtain ⟨x,hx⟩ := exists_prime K I hI
    exact (hx a).mp (h x)

end OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands

section Pt

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

lemma pt_surjective (x : A →ₐ[K] K) : Function.Surjective x :=
  fun a => ⟨algebraMap K A a, by simp⟩

lemma pt_ker_isMaximal (x : A →ₐ[K] K) : (RingHom.ker x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective x (pt_surjective x)

lemma pt_ker_le {x y : A →ₐ[K] K} (h : RingHom.ker x ≤ RingHom.ker y) : y = x := by
  ext a
  have : a - algebraMap K A (x a) ∈ RingHom.ker x := by simp
  simpa [sub_eq_zero] using h this

end Pt

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
variable [IsAlgClosed K]

namespace Affinoid

variable (K)

lemma exists_pt_of_maximal (I : Ideal A) (hI : I.IsMaximal) :
    ∃ x : A →ₐ[K] K, RingHom.ker x = I := by
  have := finite_quotient K I hI
  let x : A ⧸ I →ₐ[K] K := IsAlgClosed.lift
  let y := x.comp (Ideal.Quotient.mkₐ K I)
  refine ⟨y,(hI.eq_of_le (pt_ker_isMaximal y).ne_top ?_).symm⟩
  intro a ha
  simp [y,Ideal.Quotient.eq_zero_iff_mem.mpr ha]


lemma nonempty_pt [Nontrivial A] : Nonempty (A →ₐ[K] K) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  obtain ⟨x,_⟩ := exists_pt_of_maximal K I hI
  exact ⟨x⟩

variable {K} in
lemma comap_maximal {C : Type*} [CommRing C] [Algebra K C] (f : C →ₐ[K] B) (I : Ideal B) (hI : I.IsMaximal) :
    (I.comap f).IsMaximal := by
  obtain ⟨x,rfl⟩ := exists_pt_of_maximal K I hI
  exact pt_ker_isMaximal (x.comp f)

lemma isUnit_iff (a : A) : IsUnit a ↔ ∀ x : A →ₐ[K] K, x a ≠ 0 := by
  refine ⟨fun h x => (h.map x).ne_zero, fun h => ?_⟩
  by_contra ha
  obtain ⟨I,hI,ha⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (Ideal.span_singleton_eq_top.not.mpr ha)
  obtain ⟨x,rfl⟩ := exists_pt_of_maximal K I hI
  exact h x (ha (Ideal.mem_span_singleton_self _))

end Affinoid

namespace Berk

lemma denseRange_pt : DenseRange (pt (K := K) (A := A)) := by
  intro x
  refine mem_closure_iff.mpr (fun U hU hx => ?_)
  obtain ⟨V,hV,⟨B,f,h⟩,hvu⟩ := Affinoid.exists_region K (hU.mem_nhds hx)
  obtain ⟨y,_⟩ := h.surj (mem_of_mem_nhds hV)
  have := y.nontrivial
  obtain ⟨z⟩ := Affinoid.nonempty_pt (A := B) K
  exact ⟨_, hvu (h.mem (pt z)), z.comp f, rfl⟩

end Berk

namespace Affinoid

variable (K)

lemma isNilpotent_iff (a : A) : IsNilpotent a ↔ ∀ x : A →ₐ[K] K, x a = 0 := by
  rw [Berk.isNilpotent_iff K]
  refine ⟨fun h x => norm_eq_zero.mp (h (Berk.pt x)), fun h x => ?_⟩
  exact (Berk.denseRange_pt (K := K)).induction_on x
    (isClosed_eq (Berk.continuous_eval a) continuous_const)
    (fun y => norm_eq_zero.mpr (h y))

lemma eq_of_pts [IsReduced A] {a b : A} (h : ∀ x : A →ₐ[K] K, x a = x b) : a = b :=
  sub_eq_zero.mp ((isNilpotent_iff K (a-b)).mpr (by simpa [sub_eq_zero])).eq_zero

end Affinoid
end OAI.AlgebraicGeometry.Langlands
