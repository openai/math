module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Localizing subrings at valuations -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {L M : Type} [Field L] [Field M] {A B : Subring L} {v : ValuationSubring L} {x : L}

/-- Local-global principle for ideal membership of 1. -/
lemma ideal_one (I : Ideal A)
    (h : ∀ v : ValuationSubring L, A ≤ v.toSubring → ∃ x ∈ I, v.valuation x.val = 1) :
    (1 : A) ∈ I := by
  suffices I = ⊤ by rw [this]; trivial
  by_contra hI
  obtain ⟨v, hv, hm⟩ := I.image_subset_nonunits_valuationSubring hI
  obtain ⟨x,hx,ex⟩ := h v hv
  exact (v.mem_nonunits_iff.mp (hm ⟨x,hx,rfl⟩)).ne ex

/-- Localize `B` at denominators in `A` of valuation one. -/
def ls (A B : Subring L) (v : ValuationSubring L) (h : A ≤ B) : Subring L where
  carrier := {x | ∃ s ∈ A, v.valuation s = 1 ∧ s*x ∈ B}
  zero_mem' := ⟨1,A.one_mem,map_one _,by rw [mul_zero]; exact B.zero_mem⟩
  one_mem' := ⟨1,A.one_mem,map_one _,by rw [mul_one]; exact B.one_mem⟩
  neg_mem' := by
    rintro _ ⟨s,hs,e,x⟩
    exact ⟨s,hs,e,by simpa only [mul_neg] using B.neg_mem x⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,e,x⟩ ⟨t,ht,f,y⟩
    refine ⟨_,A.mul_mem hs ht, by rw [map_mul, e, f, one_mul], ?_⟩
    rw [mul_add, mul_comm s, mul_assoc, mul_comm t s, mul_assoc]
    exact B.add_mem (B.mul_mem (h ht) x) (B.mul_mem (h hs) y)
  mul_mem' := by
    rintro _ _ ⟨s,hs,e,x⟩ ⟨t,ht,f,y⟩
    exact ⟨_,A.mul_mem hs ht, by rw [map_mul, e, f, one_mul],
      by rw [mul_mul_mul_comm]; exact B.mul_mem x y⟩

lemma le_ls {h} : B ≤ ls A B v h :=
  fun _ hx => ⟨1,A.one_mem,map_one _,by rwa [one_mul]⟩

abbrev localize (A : Subring L) (v : ValuationSubring L) := ls A A v le_rfl

lemma le_localize : A ≤ localize A v := le_ls

lemma loc_ls {h} : localize A v ≤ ls A B v h :=
  fun _ ⟨_,hs,e,x⟩ => ⟨_,hs,e,h x⟩

lemma loc_mono (h : A ≤ B) : localize A v ≤ localize B v :=
  fun _ ⟨_,hs,e,x⟩ => ⟨_,h hs,e,h x⟩

lemma v_le : x ∈ v.toSubring ↔ v.valuation x ≤ 1 := (v.valuation_le_one_iff _).symm

lemma loc_bound (h : A ≤ v.toSubring) : localize A v ≤ v.toSubring := by
  rintro x ⟨s,_,e,m⟩
  simpa only [v_le, map_mul, e, one_mul] using h m

lemma loc_global
    (h : ∀ v : ValuationSubring L, A ≤ v.toSubring → x ∈ localize A v) :
    x ∈ A := by
  let I : Ideal A := {
    carrier := {s | (s : L)*x ∈ A}
    zero_mem' := by change (0 : L) * x ∈ A; simp
    add_mem' := by
      intro a b ha hb
      change ((a:L)+b)*x ∈ A
      rw [add_mul]; exact A.add_mem ha hb
    smul_mem' := by
      intro s a ha
      change ((s:L)*a)*x ∈ A
      rw [mul_assoc]; exact A.mul_mem s.property ha }
  suffices (1 : A) ∈ I by rwa [← one_mul x]
  apply ideal_one
  intro v hv
  obtain ⟨s,m,e,hx⟩ := h v hv
  exact ⟨⟨s,m⟩,hx,e⟩

lemma loc_frac (hx : x ∈ localize A v) {y : L} (hy : x*y ∈ localize A v)
    (e : v.valuation x = 1) : y ∈ localize A v := by
  obtain ⟨s,hs,f,m⟩ := hx
  obtain ⟨t,ht,g,n⟩ := hy
  refine ⟨_, A.mul_mem m ht, by rw [map_mul, map_mul, e, f, g, one_mul, one_mul], ?_⟩
  rw [mul_assoc s, mul_assoc, mul_comm x, mul_assoc t]
  exact A.mul_mem hs n

lemma loc_orient (hA : A ≤ v.toSubring) (h : x ∈ A ∨ x⁻¹ ∈ A)
    (hx : x ∈ v.toSubring) : x ∈ localize A v := by
  obtain m | m := h
  · exact le_localize m
  by_cases z : x = 0
  · exact z ▸ (localize A v).zero_mem
  refine ⟨_,m, le_antisymm (v_le.mp (hA m)) ?_, by rw [inv_mul_cancel₀ z]; exact A.one_mem⟩
  calc
    1 = v.valuation x⁻¹ * v.valuation x := by rw [← map_mul, inv_mul_cancel₀ z, map_one]
    _ ≤ _ := mul_le_of_le_one_right zero_le (v_le.mp hx)

lemma prolong (f : L →+* M) (v : ValuationSubring L) :
    ∃ w : ValuationSubring M, w.comap f = v := by
  obtain ⟨w,h,loc⟩ := IsLocalRing.exists_factor_valuationRing
    (f.comp v.toSubring.subtype : v →+* M)
  use w
  ext x
  refine ⟨fun hx => ?_, fun hx => h ⟨_,hx⟩⟩
  obtain m | m := v.mem_or_inv_mem x
  · exact m
  by_cases z : x = 0
  · exact z ▸ v.zero_mem
  have u : IsUnit (⟨x⁻¹,m⟩ : v) := by
    apply loc.map_nonunit
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hx⟩,Subtype.ext (show f x⁻¹ * f x = 1 by
      rw [← map_mul, inv_mul_cancel₀ z, map_one])⟩
  apply (v.valuation_le_one_iff x).mp
  have e : v.valuation x⁻¹ = 1 := (v.valuation_eq_one_iff _).mp u
  rw [map_inv₀, inv_eq_one] at e
  exact e.le

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
