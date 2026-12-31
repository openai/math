module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.AlgebraicGeometry.Langlands.Affinoid.DegreeCompare
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
import OAI.AlgebraicGeometry.Langlands.Affinoid.Inverse
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.FiniteModel

/-!
# Finite covers with full fibers
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Function Module

section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

def mirror : R →ₐ[k] ((R →ₐ[k] k) → k) := AlgHom.pi id

def Reflects (k R : Type) [Field k] [CommRing R] [Algebra k R] : Prop :=
  Injective (mirror (R := R) (k := k))

lemma interpolate {ι : Type} [Finite ι] (y : ι → R →ₐ[k] k) (hy : Injective y)
    (t : ι → k) : ∃ r, ∀ i, y i r = t i := by
  classical
  let := Fintype.ofFinite ι
  have sep i j (h : i ≠ j) : ∃ r, y i r = 1 ∧ y j r = 0 := by
    obtain ⟨r,hr⟩ := DFunLike.ne_iff.mp (hy.ne h)
    use (y i r - y j r)⁻¹ • (r - algebraMap k R (y j r))
    simp [sub_eq_zero,hr]
  have ind (i) : ∃ r, ∀ j, y j r = if i = j then 1 else 0 := by
    choose! f a b using sep i
    use ∏ j ∈ Finset.univ.erase i, f j
    intro j
    rw [map_prod]
    split
    · subst j
      exact Finset.prod_eq_one fun l hl => a _ (Finset.mem_erase.mp hl).1.symm
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ‹_›,Finset.mem_univ j⟩) (b _ ‹_›)
  choose f hf using ind
  use ∑ i, t i • f i
  intro i
  simp [hf]

variable [Module.Finite k R]

lemma surjective_mirror : Surjective (mirror (k := k) (R := R)) := by
  intro t
  obtain ⟨r,h⟩ := interpolate id injective_id t
  exact ⟨r,funext h⟩

lemma reflects_iff : Reflects k R ↔ Nat.card (R →ₐ[k] k) = finrank k R := by
  let := Fintype.ofFinite (R →ₐ[k] k)
  rw [Nat.card_eq_fintype_card, ← finrank_pi k]
  exact ⟨fun h =>
      (LinearEquiv.ofBijective mirror.toLinearMap ⟨h,surjective_mirror⟩).finrank_eq.symm,
    fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := mirror.toLinearMap)
      h.symm).mpr surjective_mirror⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Reflects.quotient (h : Reflects k R) {S : Type} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (hf : Surjective f) : Reflects k S := by
  classical
  let := Fintype.ofFinite (R →ₐ[k] k)
  intro a b hab
  obtain ⟨a,rfl⟩ := hf a
  obtain ⟨b,rfl⟩ := hf b
  have h' (y : R →ₐ[k] k) : ∃ r, f r = 1 ∧ (y a = y b ∨ y r = 0) := by
    by_cases hy : RingHom.ker f ≤ RingHom.ker y
    · use 1,map_one _
      left
      have hh := congrFun hab (f.liftOfSurjective hf y hy)
      change ((f.liftOfSurjective hf y hy).comp f) a = ((f.liftOfSurjective hf y hy).comp f) b at hh
      rwa [AlgHom.liftOfSurjective_comp] at hh
    · obtain ⟨r,h0,h1⟩ := Set.not_subset.mp hy
      change f r = 0 at h0
      change y r ≠ 0 at h1
      exact ⟨1 - (y r)⁻¹ • r,by simp [h0],.inr (by simp [h1])⟩
  choose r hr hr' using h'
  have e : a * ∏ y, r y = b * ∏ y, r y := by
    apply h
    funext y
    change y _ = y _
    rw [map_mul,map_mul,map_prod]
    rcases hr' y with h|h
    · rw [h]
    · rw [Finset.prod_eq_zero (Finset.mem_univ y) h, mul_zero,mul_zero]
  simpa [hr] using congrArg f e

lemma Reflects.power [IsAlgClosed k] (h : Reflects k R) {p : ℕ} (hp : 0 < p) (a : R) :
    ∃ b, b ^ p = a := by
  choose t ht using fun y : R →ₐ[k] k => IsAlgClosed.exists_pow_nat_eq (y a) hp
  obtain ⟨b,rfl⟩ := surjective_mirror t
  use b
  apply h
  rw [map_pow]
  exact funext ht

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

structure Glass (f : A →ₐ[k] B) (n : ℕ) : Prop where
  degree : Degree f n
  card (x : A →ₐ[k] k) : Nat.card (PtFiber f x) = n

lemma glass_iff {f : A →ₐ[k] B} {n} (h : Degree f n) :
    Glass f n ↔ ∀ x, Reflects k (FiberAlg f x) := by
  have eq x : Reflects k (FiberAlg f x) ↔ Nat.card (PtFiber f x) = n := by
    have := (h.fiberAlg x).1
    rw [reflects_iff,(h.fiberAlg x).2,Nat.card_congr (equiv_ptFiber f x).some]
  simp only [eq]
  exact ⟨Glass.card, Glass.mk h⟩

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

def TestsUnique {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) : Prop :=
  ∀ (C : AffinoidAlg K) (g h : B →ₐ[K] C), g.comp f = h.comp f → g = h

lemma TestsUnique.surjective {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Module.Finite K A] [Module.Finite K B] {f : A →ₐ[K] B} (h : TestsUnique f) : Surjective f := by
  let m := AffinoidModel.ofFinite (Algebra.ofId K A) (RingHom.finite_algebraMap.mpr inferInstance)
  let := m.normed
  let := m.alg
  have := m.ultra
  have := m.complete
  have := m.aff
  let m := AffinoidModel.ofFinite (Algebra.ofId K B) (RingHom.finite_algebraMap.mpr inferInstance)
  let := m.normed
  let := m.alg
  have := m.ultra
  have := m.complete
  have := m.aff
  refine MonoOn.surjective (fun C g g' _ _ => h C g g') ?_
  let := f.toAlgebra
  exact Module.Finite.of_restrictScalars_finite K A B

section
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
  {f : A →ₐ[K] B} {g : C →ₐ[K] D} {n m : ℕ}

lemma surj_fiber (hf : Degree f n) (hg : Degree g m)
    {i : A →ₐ[K] C} {j : B →ₐ[K] D} (he : j.comp f = g.comp i) (hj : TestsUnique j)
    (x : C →ₐ[K] K) :
    ∃ u : FiberAlg f (x.comp i) →ₐ[K] FiberAlg g x,
      Surjective u ∧ u.comp (fiberMap _ _) = (fiberMap g x).comp j := by
  have := (hf.fiberAlg (x.comp i)).1
  have := (hg.fiberAlg x).1
  obtain ⟨u,hu⟩ := fiberLift f (x.comp i) ((fiberMap g x).comp j) (fun a => by
    change fiberMap g x (j.comp f a) = _
    rw [he]; exact fiberMap_apply ..)
  refine ⟨u, TestsUnique.surjective ?_, hu⟩
  intro T v w hv
  have e : v.comp (fiberMap g x) = w.comp (fiberMap g x) := hj T _ _ (by
    rw [AlgHom.comp_assoc,AlgHom.comp_assoc, ←hu, ←AlgHom.comp_assoc,
      ← AlgHom.comp_assoc,hv])
  ext a
  obtain ⟨a,rfl⟩ := fiberMap_surjective g x a
  exact DFunLike.congr_fun e a

lemma Glass.localize (hf : Glass f n) (hg : Degree g m)
    {i : A →ₐ[K] C} {j : B →ₐ[K] D} (he : j.comp f = g.comp i) (hj : TestsUnique j) :
    Glass g m := by
  refine (glass_iff hg).mpr fun x => ?_
  have := (hf.degree.fiberAlg (x.comp i)).1
  obtain ⟨u,h,-⟩ := surj_fiber hf.degree hg he hj x
  exact ((glass_iff hf.degree).mp hf (x.comp i)).quotient u h
end

variable
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

lemma IsDom.testsUnique {f : A →ₐ[K] B} {U} (h : IsDom U f) : TestsUnique f :=
  fun _ _ _ => h.ext

lemma Glass.spans {f : A →ₐ[K] B} {n} (h : Glass f n) {p : ℕ} (hp : 0 < p)
    (R : Subring B) (ha : ∀ a, f a ∈ R) (hb : ∀ b : B, b ^ p ∈ R) (b : B) : b ∈ R := by
  let := f.toAlgebra
  have : Module.Finite A B := h.degree.finite
  let N : Submodule A B := { R with
    smul_mem' := fun a _ => R.mul_mem (ha a) }
  change b ∈ N
  by_contra hn
  have hn' : N.colon {b} ≠ ⊤ := by simpa [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton]
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn'
  obtain ⟨x,rfl⟩ := exists_pt_of_maximal K m hm
  suffices H : ⊤ ≤ N ⊔ RingHom.ker x • (⊤ : Submodule A B) by
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl H
    have hrm : r ∈ RingHom.ker x := hle (Submodule.mem_colon_singleton.mpr
      (hr' (Submodule.smul_mem_pointwise_smul b r _ Submodule.mem_top)))
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using (RingHom.ker x).sub_mem hrm hr))
  rw [Ideal.smul_top_eq_map]
  intro z _
  have := (h.degree.fiberAlg x).1
  obtain ⟨u,hu⟩ := ((glass_iff h.degree).mp h x).power hp (fiberMap f x z)
  obtain ⟨v,rfl⟩ := fiberMap_surjective f x u
  refine Submodule.mem_sup.mpr ⟨_,hb v,z - v^p, ?_, add_sub_cancel _ _⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change fiberMap f x _ = 0
  rw [map_sub,map_pow,hu,sub_self]

end OAI.AlgebraicGeometry.Langlands.Affinoid
