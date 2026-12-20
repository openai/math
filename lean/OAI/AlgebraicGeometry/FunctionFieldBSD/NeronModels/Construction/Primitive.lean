module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Place
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

/-!
# Primitive tuples

A primitive tuple has no common prime divisor.
Over a UFD we can choose one to represent any projective point
over the fraction field. If that point extends to the ring,
the tuple is unimodular, with a version after flat base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {R S : Type} [CommRing R] [CommRing S]
variable {ι : Type}

def Primitive (T : ι → R) : Prop :=
  ∀ q : R, Prime q → ∃ i, ¬ q ∣ T i

open _root_.AlgebraicGeometry.PSpace
open scoped nonZeroDivisors

lemma exists_primitive [Finite ι] [IsDomain R] [WfDvdMonoid R]
    (x : (PSpace ι).pt (FractionRing R)) :
    ∃ T, Rep x (fr R ∘ T) ∧ Primitive T := by
  have hb : ∃ T, Rep x (fr R ∘ T) := by
    obtain ⟨v,h⟩ := exists_rep x
    obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ v
    choose T hT using hb
    use T
    convert h.unit_smul (IsLocalization.map_units (FractionRing R) b).unit using 1
    funext i
    exact (hT i).trans (Algebra.smul_def _ _)
  -- minimize as in Deep.Kummer.Purity
  obtain ⟨_,⟨T,h,i,rfl,n⟩,m⟩ := wellFounded_dvdNotUnit.has_min
    {a | ∃ T, Rep x (fr R ∘ T) ∧ ∃ i, T i = a ∧ T i ≠ 0} (by
      obtain ⟨T,h⟩ := hb
      obtain ⟨i,u⟩ := h.unimod.exists_isUnit
      exact ⟨_,T,h,i,rfl, fun e => u.ne_zero (by rw [Function.comp_apply,e,map_zero])⟩)
  refine ⟨T,h, fun q p => ?_⟩
  by_contra! a
  choose U e using a
  have nn : U i ≠ 0 := fun z => n (by rw [e,z,mul_zero])
  refine m (U i) ⟨U,?_,i,rfl,nn⟩ ⟨nn,q,p.not_isUnit,(e i).trans (mul_comm ..)⟩
  have b : IsUnit (fr R q) :=
    IsLocalization.map_units _ (⟨q, mem_nonZeroDivisors_of_ne_zero p.ne_zero⟩ : R⁰)
  convert h.unit_smul b.unit⁻¹ using 1
  rw [eq_inv_smul_iff]
  funext j
  change fr R q * _ = fr R (T j)
  rw [e,map_mul]
  rfl

open IsLocalRing

lemma prime_dvd_of_flat [IsLocalRing S]
    {φ : R →+* S} (hf : φ.Flat) {p a : R}
    (hp : Prime p) (h : ¬ IsUnit (φ p)) (d : φ p ∣ φ a) : p ∣ a := by
  let := φ.toAlgebra
  have : Module.Flat R S := hf
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have le : Ideal.span {p} ≤ (maximalIdeal S).under R :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
  obtain ⟨P,_,_,e⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal S) le
  rw [← Ideal.mem_span_singleton,e.over]
  have : p ∈ P.under R := e.over ▸ (Ideal.subset_span rfl)
  exact Ideal.mem_of_dvd P d this

lemma Primitive.unit_of_flat [UniqueFactorizationMonoid R] [IsLocalRing S]
    {T : ι → R} (hT : Primitive T)
    {φ : R →+* S} (hf : φ.Flat)
    {a : R} (ha : a ≠ 0) (d : ∀ i, φ a ∣ φ (T i)) :
    IsUnit (φ a) := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ _ h => exact h.map _
  | h₃ a p hn hp ih =>
    rw [map_mul] at d ⊢
    refine IsUnit.mul ?_ (ih hn (fun i => dvd_of_mul_left_dvd (d i)))
    by_contra e
    obtain ⟨i,u⟩ := hT p hp
    exact u (prime_dvd_of_flat hf hp e (dvd_of_mul_right_dvd (d i)))

lemma Primitive.rep_of_flat [UniqueFactorizationMonoid R] [IsLocalRing S]
    {T : ι → R} (hT : Primitive T) {φ : R →+* S} (hf : φ.Flat)
    {D : Type} [CommRing D] [IsLocalRing D] (ψ : S →+* D) (hψ : Function.Injective ψ)
    {y : (PSpace ι).pt S} (r : Rep (y.map ψ) (ψ ∘ φ ∘ T)) :
    Rep y (φ ∘ T) := by
  obtain ⟨U,u⟩ := exists_rep y
  have e (i j : ι) : φ (T i) * U j = φ (T j) * U i := by
    apply hψ
    rw [map_mul,map_mul]
    exact r.cross (u.map ψ) i j
  obtain ⟨j,hj⟩ := u.unimod.exists_isUnit
  have d (i : ι) : φ (T j) ∣ φ (T i) := by
    apply (hj.dvd_mul_right).mp
    rw [e]
    exact dvd_mul_right _ _
  have n : T j ≠ 0 := by
    intro eq
    rw [eq,map_zero] at d
    obtain ⟨i,hi⟩ := r.unimod.exists_isUnit
    exact hi.ne_zero (by simp [zero_dvd_iff.mp (d i)])
  have m : Unimod (φ ∘ T) := unimod_of_isUnit (i := j) (hT.unit_of_flat hf n d)
  obtain ⟨x,v⟩ := m.exists_pt
  rwa [← (v.eq_iff_cross u).mpr e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
