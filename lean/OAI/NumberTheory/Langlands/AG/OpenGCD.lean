module

public import OAI.NumberTheory.Langlands.AG.RingProperty
public import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-! GCD domains restrict to affine opens. -/

open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.AG.OpenGCD
open Space
variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  [IsDomain A]
  {f : A ⟶ B} (h : OpenImm (Spec.map f))
include h

private lemma cancel {a : A} (ha : a ≠ 0) {x y : B} (e : f.hom a * x = f.hom a * y) :
    x = y := by
  let := f.hom.toRingHom.toAlgebra
  have : Module.Flat A B := h.ring_flat
  exact smul_right_injective B ha e

private lemma den (x : B) (q : PrimeSpectrum B) :
    ∃ s : A, f.hom s ∉ q.asIdeal ∧ ∃ a, f.hom s * x = f.hom a := by
  obtain ⟨s,hs,_⟩ := h.exists_awayIso q
  change f.hom s ∉ q.asIdeal at hs
  have hs0 : s ≠ 0 := fun e => hs (by rw [e,map_zero]; exact Ideal.zero_mem _)
  let t := (toAway (f.hom s)).hom
  have sq (b : A) : (awayMap f s).hom (algebraMap A (AwayAlg s) b) = t (f.hom b) :=
    ConcreteCategory.congr_hom (toAway_awayMap f s) b
  let z := inv (awayMap f s) (t x)
  have zn : (awayMap f s).hom z = t x :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (awayMap f s)) (t x)
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj s z
  refine ⟨s^n,by rw [map_pow]; exact q.asIdeal.primeCompl.pow_mem hs n,a,?_⟩
  have r : t (f.hom (s^n)*x) = t (f.hom a) := by
    rw [map_mul,mul_comm,← zn,← sq,← sq,← map_mul,map_pow,e]
  obtain ⟨m,d⟩ := IsLocalization.Away.exists_of_eq (S := AwayAlg (f.hom s)) (f.hom s) r
  rw [← map_pow] at d
  exact cancel h (pow_ne_zero _ hs0) d

private lemma pair (x y : B) (q : PrimeSpectrum B) :
    ∃ s : A, f.hom s ∉ q.asIdeal ∧
      ∃ a b, f.hom s * x = f.hom a ∧ f.hom s * y = f.hom b := by
  obtain ⟨i,hi,a,e⟩ := den h x q
  obtain ⟨j,hj,b,g⟩ := den h y q
  refine ⟨i*j,by rw [map_mul]; exact q.asIdeal.primeCompl.mul_mem hi hj,j*a,i*b,?_,?_⟩
  · rw [map_mul,mul_comm (f.hom i),mul_assoc,e,map_mul]
  · rw [map_mul,mul_assoc,g,map_mul]

variable [Nontrivial B]

private lemma injective : Injective f.hom :=
  (injective_iff_map_eq_zero _).mpr fun _ e => by
    by_contra n
    exact one_ne_zero (cancel h n (by rw [e,zero_mul,zero_mul]))

private lemma domain : IsDomain B := by
  have : NoZeroDivisors B := by
    constructor
    intro x y z
    let q : PrimeSpectrum B := Classical.ofNonempty
    obtain ⟨s,n,a,b,e,g⟩ := pair h x y q
    have k : s ≠ 0 := fun c => n (by rw [c,map_zero]; exact Ideal.zero_mem _)
    have : a*b = 0 := injective h (by rw [map_mul,map_zero,← e,← g,mul_mul_mul_comm,z,mul_zero])
    rcases mul_eq_zero.mp this with rfl|rfl
    · exact .inl (cancel h k (by rw [e,map_zero,mul_zero]))
    · exact .inr (cancel h k (by rw [g,map_zero,mul_zero]))
  exact NoZeroDivisors.to_isDomain _

private lemma common [GCDMonoid A] {x y : A} {z : B}
    (hx : f.hom x ∣ z) (hy : f.hom y ∣ z) :
    f.hom (lcm x y) ∣ z := by
  obtain ⟨u,e⟩ := hx
  obtain ⟨v,g⟩ := hy
  let I := Submodule.colon (Ideal.span {f.hom (lcm x y)}) {z}
  have mem (s) : s ∈ I ↔ f.hom (lcm x y) ∣ s*z :=
    Submodule.mem_colon_singleton.trans Ideal.mem_span_singleton
  have t : I = ⊤ := by
    by_contra n
    obtain ⟨P,p,L⟩ := Ideal.exists_le_maximal I n
    obtain ⟨s,c,a,b,i,j⟩ := pair h u v ⟨P,inferInstance⟩
    have r : f.hom (x*a) = f.hom s * z := by rw [map_mul,← i,e,mul_left_comm]
    have w : x*a = y*b := injective h (by rw [r,map_mul,← j,g,mul_left_comm])
    have : lcm x y ∣ x*a := lcm_dvd (dvd_mul_right ..) ⟨_,w⟩
    exact c (L ((mem _).mpr (by rw [← r]; exact map_dvd _ this)))
  exact (one_mul z).symm ▸ (mem 1).mp (by rw [t]; trivial)

public theorem preserve [IsGCDMonoid A] : IsDomain B ∧ IsGCDMonoid B := by
  have := domain h
  obtain ⟨_⟩ := ‹IsGCDMonoid A›
  refine ⟨this,isGCDMonoid_iff_exists_lcm.mpr ⟨inferInstance,fun x y => ?_⟩⟩
  let q : PrimeSpectrum B := Classical.ofNonempty
  obtain ⟨s,n,a,b,i,j⟩ := pair h x y q
  have nz : f.hom s ≠ 0 := fun e => n (by rw [e]; exact Ideal.zero_mem _)
  have left := map_dvd f.hom (dvd_lcm_left a b)
  have right := map_dvd f.hom (dvd_lcm_right a b)
  have sd : f.hom s ∣ f.hom (lcm a b) := by
    rw [← i] at left
    exact (dvd_mul_right _ x).trans left
  obtain ⟨z,r⟩ := sd
  refine ⟨z,fun d => ?_⟩
  rw [← mul_dvd_mul_iff_left nz (b := x),← mul_dvd_mul_iff_left nz (b := y),
    ← mul_dvd_mul_iff_left nz (b := z),i,j,← r]
  exact ⟨fun ⟨u,v⟩ => common h u v, fun t => ⟨left.trans t,right.trans t⟩⟩

end OAI.NumberTheory.Langlands.AG.OpenGCD
