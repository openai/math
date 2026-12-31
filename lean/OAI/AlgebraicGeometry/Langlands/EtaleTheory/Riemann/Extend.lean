module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Place
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.FiniteStability

/-! # Extension to places with algebraically closed target -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {L M : Type} [Field L] [Field M]
private lemma closed_point {k A : Type} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra k M] [IsAlgClosed M] :
    Nonempty (A →ₐ[k] M) := by
  obtain ⟨I,h⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k I)⟩

open TensorProduct Algebra.TensorProduct in
private lemma closed_lift {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [IsAlgClosed M]
    (f : A →+* M) (p : PrimeSpectrum B) (h : p.asIdeal.comap (algebraMap A B) = RingHom.ker f) :
    ∃ g : B →+* M, ∀ x, g (algebraMap A B x) = f x := by
  have := RingHom.ker_isPrime f
  let q : PrimeSpectrum A := ⟨RingHom.ker f, inferInstance⟩
  let k := q.asIdeal.ResidueField
  let : Algebra k M := (Ideal.ResidueField.lift q.asIdeal f le_rfl
    (fun _ h => isUnit_iff_ne_zero.mpr h)).toAlgebra
  have hn : Nontrivial (k ⊗[A] B) := q.nontrivial_iff_mem_rangeComap.mpr
    ⟨p, PrimeSpectrum.ext h⟩
  obtain ⟨g⟩ : Nonempty (k ⊗[A] B →ₐ[k] M) := closed_point
  refine ⟨g.toRingHom.comp includeRight.toRingHom, fun x => ?_⟩
  change g (includeRight _) = _
  rw [includeRight.commutes, IsScalarTower.algebraMap_apply A k, g.commutes]
  exact Ideal.ResidueField.lift_algebraMap ..

open IsLocalRing in
lemma centered (A : Subring L) (q : PrimeSpectrum A) :
    ∃ (v : ValuationSubring L) (h : A ≤ v.toSubring),
      (maximalIdeal v).comap (Subring.inclusion h) = q.asIdeal := by
  let B := (LocalSubring.ofPrime A q.asIdeal).toSubring
  obtain ⟨v,h⟩ := (LocalSubring.ofPrime A q.asIdeal).exists_le_valuationSubring
  let f : B →+* v := Subring.inclusion h.1
  have : IsLocalHom f := h.2
  refine ⟨v,(LocalSubring.le_ofPrime ..).trans h.1, ?_⟩
  change ((maximalIdeal v).comap f).comap (algebraMap A B) = q.asIdeal
  rw [maximalIdeal_comap]
  exact IsLocalization.AtPrime.under_maximalIdeal B _

private def graphs (L M : Type) [Field L] [Field M] : Set (Subring (L × M)) :=
  { G | ∀ x : M, (0,x) ∈ G → x=0 }

private def graph {A : Subring L} (f : A →+* M) := (A.subtype.prod f).range

private lemma graph_ok {A : Subring L} (f : A →+* M) : graph f ∈ graphs L M := by
  rintro x ⟨a,e⟩
  obtain rfl : a = 0 := Subtype.ext (congrArg Prod.fst e)
  exact (congrArg Prod.snd e).symm.trans (map_zero _)

private lemma max_graph {A : Subring L} (f : A →+* M) :
    ∃ (B : Subring L) (g : B →+* M), graph f ≤ graph g ∧
      Maximal (fun G => G ∈ graphs L M) (graph g) := by
  obtain ⟨G,h,m⟩ := zorn_le_nonempty₀ (graphs L M) (by
    intro C hC d i hi
    have : Nonempty C := ⟨⟨_,hi⟩⟩
    refine ⟨⨆ G : C, G.val, ?_, fun _ hx => le_iSup (fun G : C => G.val) ⟨_,hx⟩⟩
    intro x hx
    obtain ⟨⟨G,hG⟩,hx⟩ := (Subring.mem_iSup_of_directed d.directed).mp hx
    exact hC hG x hx) _ (graph_ok f)
  let p := (RingHom.fst L M).comp G.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero _).mpr (by
    rintro ⟨⟨x,y⟩,hm⟩ (h : x=0)
    obtain rfl := h
    obtain rfl := m.1 y hm
    rfl)
  let e := RingEquiv.ofBijective p.rangeRestrict ⟨fun _ _ h => inj (congrArg Subtype.val h),
    p.rangeRestrict_surjective⟩
  let g := ((RingHom.snd L M).comp G.subtype).comp e.symm.toRingHom
  have le : G ≤ graph g := by
    intro x hx
    exact ⟨e ⟨x,hx⟩,Prod.ext rfl (congrArg (fun a : G => a.val.2) (e.symm_apply_apply _))⟩
  exact ⟨_,g,h.trans le, by rwa [le_antisymm (m.2 (graph_ok _) le) le]⟩
open IsLocalRing in
private lemma dom_eq [IsAlgClosed M] {B : Subring L} (g : B →+* M)
    (m : Maximal (fun G => G ∈ graphs L M) (graph g))
    (v : ValuationSubring L) (h : B ≤ v.toSubring)
    (c : (maximalIdeal v).comap (Subring.inclusion h) = RingHom.ker g) :
    B = v.toSubring := by
  apply le_antisymm h
  intro x hx
  let D := Algebra.adjoin B {x}
  have d : D.toSubring ≤ v.toSubring := by
    let S : Subalgebra B L := { v.toSubring with algebraMap_mem' := fun y => h y.property }
    exact show D ≤ S from Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  let p : PrimeSpectrum D := PrimeSpectrum.comap (Subring.inclusion d)
    (⟨maximalIdeal v, inferInstance⟩ : PrimeSpectrum v)
  have : Algebra.FiniteType B D := D.fg_iff_finiteType.mp ⟨{x}, by simp [D]⟩
  obtain ⟨f,e⟩ := closed_lift g p c
  let f' : D.toSubring →+* M := f
  have le : graph g ≤ graph f' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨algebraMap B D a,Prod.ext rfl (e a)⟩
  let z : D := ⟨x,Algebra.subset_adjoin rfl⟩
  obtain ⟨y,eq⟩ := m.2 (graph_ok _) le (show (x,f z) ∈ graph f' from ⟨z,rfl⟩)
  rw [← show y.val = x from congrArg Prod.fst eq]
  exact y.property

lemma Place.extension [IsAlgClosed M] {A : Subring L} (f : A →+* M) :
    ∃ p : Place L M, ∀ x : A, (x : L) ∈ p.dom ∧ p x = f x := by
  classical
  obtain ⟨B,g,h,m⟩ := max_graph f
  obtain ⟨v,hv,e⟩ := centered B ⟨RingHom.ker g,RingHom.ker_isPrime g⟩
  obtain rfl := dom_eq g m v hv e
  change IsLocalRing.maximalIdeal v = RingHom.ker g at e
  let u (x) := if hx : x ∈ v.toSubring then g ⟨x,hx⟩ else 0
  refine ⟨⟨v.toSubring,u,by simp [u]; exact map_zero g,
    by simp [u]; exact map_one g,?_,?_,?_⟩, ?_⟩
  · intro x y a b
    simp only [u,dite_eq_left a,dite_eq_left b,dite_eq_left (add_mem a b)]
    exact map_add g ⟨_,a⟩ ⟨_,b⟩
  · intro x y a b
    simp only [u,dite_eq_left a,dite_eq_left b,dite_eq_left (mul_mem a b)]
    exact map_mul g ⟨_,a⟩ ⟨_,b⟩
  · intro x hx
    have hi := (v.mem_or_inv_mem x).resolve_left hx
    refine ⟨hi, (dite_eq_left hi).trans ?_⟩
    change _ ∈ RingHom.ker g
    rw [← e, v.valuation_lt_one_iff]
    exact (by simpa using inv_lt_one_of_one_lt₀ (not_le.mp (mt v_le.mpr hx)))
  · intro x
    obtain ⟨y,eq⟩ := h (show ((x:L),f x) ∈ graph f from ⟨x,rfl⟩)
    rw [← show y.val = (x:L) from congrArg Prod.fst eq]
    exact ⟨y.property,(dite_eq_left y.property).trans (congrArg Prod.snd eq)⟩

lemma Place.along {A : Type} [CommRing A] [IsAlgClosed M]
    (i : A →+* L) (hi : Function.Injective i) (f : A →+* M) :
    ∃ p : Place L M, ∀ x, i x ∈ p.dom ∧ p (i x) = f x := by
  let e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  obtain ⟨p,h⟩ := Place.extension (f.comp e.symm.toRingHom)
  exact ⟨p,fun x => ⟨(h (e x)).1,(h (e x)).2.trans (congrArg f (e.symm_apply_apply x))⟩⟩

variable [IsAlgClosed M] [Algebra M L]

namespace Place

def Retract (p : Place L M) :=
  ∀ a, algebraMap M L a ∈ p.dom ∧ p (algebraMap M L a) = a

open Polynomial in
lemma specialize {x : L} (h : Transcendental M x) (t : M) :
    ∃ p : Place L M, p.Retract ∧ x ∈ p.dom ∧ p x = t := by
  obtain ⟨p,g⟩ := along (aeval x).toRingHom (transcendental_iff_injective.mp h) (evalRingHom t)
  exact ⟨p,fun a => by simpa using g (C a),by simpa using g X⟩

lemma escape {x : L} (h : Transcendental M x) :
    ∃ p : Place L M, p.Retract ∧ x ∉ p.dom := by
  obtain ⟨p,g,m,e⟩ := specialize (x := x⁻¹)
    (fun k => h (by simpa using k.inv)) (0 : M)
  have ne : x ≠ 0 := by rintro rfl; exact h (isAlgebraic_zero ..)
  exact ⟨p,g,fun k => by simpa [ne,e] using p.mul k m⟩

lemma of_bounded {x : L} (h : ∀ p : Place L M, p.Retract → x ∈ p.dom) :
    ∃ a, algebraMap M L a = x := by
  have hx : IsAlgebraic M x := by
    by_contra k
    obtain ⟨p,g,m⟩ := escape k
    exact m (h p g)
  let y : integralClosure M L := ⟨x,hx.isIntegral⟩
  obtain ⟨a,e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := M)).2 y
  exact ⟨a,congrArg Subtype.val e⟩

end Place
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
