module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.GroupTheory.Torsion

/-! # Primary components of Sha -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Filter Function

namespace PPrimary

variable (A : Type) [AddCommGroup A] (p : Nat.Primes)

abbrev part := AddCommGroup.primaryComponent A p.val


lemma card [Finite A] :
    padicValNat p (Nat.card (part A p)) = padicValNat p (Nat.card A) := by
  let Q := A ⧸ part A p
  have : ¬ p.val ∣ Nat.card Q := by
    intro h
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' _ h
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (part A p) x
    have : p.val • x ∈ part A p := (QuotientAddGroup.eq_zero_iff _).mp
      (show QuotientAddGroup.mk' _ _ = 0 from by
        rw [map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero,hx])
    obtain ⟨n,hn⟩ := this
    have : QuotientAddGroup.mk' (part A p) x = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨n+1, by rw [pow_succ, mul_smul]; exact hn⟩
    rw [this, addOrderOf_zero] at hx
    exact p.prop.ne_one hx.symm
  rw [(part A p).card_eq_card_quotient_mul_card_addSubgroup,
    padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne',
    padicValNat.eq_zero_of_not_dvd this, zero_add]


private lemma mem (H : AddSubgroup A) (hh : ∀ p, part A p ≤ H) (x : A)
    (m : ℕ) (hm : m ≠ 0) (hx : m • x = 0) :
    x ∈ H := by
  rw [← QuotientAddGroup.eq_zero_iff, ← one_smul ℕ (x : A ⧸ H),
    ← addOrderOf_dvd_iff_nsmul_eq_zero, Nat.dvd_one]
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨n,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  apply hk
  apply hd.trans
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  apply (map_nsmul (QuotientAddGroup.mk' H) k x).symm.trans
  exact (QuotientAddGroup.eq_zero_iff _).mpr <|
    hh ⟨p,hp⟩ ⟨n, (mul_smul ..).symm.trans hx⟩


lemma eq_zero_of_coprime (x : part A p) (m : ℕ) (hm : ¬ p.val ∣ m) (hx : m • x = 0) :
    x = 0 := by
  obtain ⟨n,hn⟩ := x.prop
  rw [← one_smul ℕ x, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    ← ((p.prop.coprime_iff_not_dvd.mpr hm).pow_left n).gcd_eq_one]
  exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext hn))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)

lemma eq_zero (x : part A p) [Finite (part A p)] (h : padicValNat p (Nat.card (part A p)) = 0) :
    x = 0 :=
  eq_zero_of_coprime A p x _ (by
    rw [← pow_one p.val, padicValNat_dvd_iff_le Nat.card_pos.ne', h]; decide)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x))


lemma finite (ht : ∀ x : A, ∃ m : ℕ, m ≠ 0 ∧ m • x = 0)
    (h : ∀ p, Finite (part A p))
    (h' : ∀ᶠ p in cofinite, padicValNat p.val (Nat.card (part A p)) = 0) :
    Finite A := by
  let S : Set Nat.Primes := {p | padicValNat p (Nat.card (part A p)) ≠ 0}
  let := (show S.Finite from h').fintype
  classical
  let f : (∀ p : S, part A p.val) →+ A := AddMonoidHom.mk'
    (fun x => ∑ p, (x p).val) (fun x y => Finset.sum_add_distrib)
  refine Finite.of_surjective f (fun x => ?_)
  obtain ⟨m,hm,hx⟩ := ht x
  refine mem A f.range (fun p y hy => ?_) x m hm hx
  by_cases hp : p ∈ S
  · let q : S := ⟨p,hp⟩
    refine ⟨Pi.single q ⟨y,hy⟩, ?_⟩
    dsimp only [f]
    rw [AddMonoidHom.mk'_apply, Fintype.sum_eq_single q, Pi.single_eq_same]
    intro r hr; rw [Pi.single_eq_of_ne hr]; rfl
  · rw [show y = 0 from congrArg Subtype.val (eq_zero A p ⟨y,hy⟩ (not_not.mp hp))]
    exact f.range.zero_mem


lemma le_part (n : ℕ) : ntors A (p.val^n) ≤ part A p := fun _ h => ⟨n,h⟩

lemma ntors_eq [Finite (part A p)] :
    ∀ᶠ n : ℕ in atTop, ntors A (p.val^n) = part A p := by
  have (x : part A p) : ∀ᶠ n : ℕ in atTop, x.val ∈ ntors A (p.val^n) := by
    obtain ⟨m,hm⟩ := x.prop
    filter_upwards [eventually_ge_atTop m] with n hn
    show p.val^n • x.val = 0
    rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, hm, smul_zero]
  filter_upwards [eventually_all.mpr this] with n hn
  exact le_antisymm (le_part ..) (fun x hx => hn ⟨x,hx⟩)


variable {A} {B : Type} [AddCommGroup B]

def map (f : A →+ B) : part A p →+ part B p :=
  (f.comp (part A p).subtype).codRestrict _ (fun x => by
    obtain ⟨n,hn⟩ := x.prop
    exact ⟨n,(map_nsmul f _ x.val).symm.trans (by rw [hn,map_zero])⟩)

def congr (f : A ≃+ B) : part A p ≃+ part B p where
  __ := map p f.toAddMonoidHom
  invFun := map p f.symm.toAddMonoidHom
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

end PPrimary

namespace CRep

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [CompactSpace G]
  (M : CRep R G) [DiscreteTopology M]


theorem h1_torsion (x : M.H1) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  cases x with | mk z =>
  let := (isCompact_range z.continuous).finite_of_discrete.fintype
  refine ⟨Fintype.card (Set.range z), Fintype.card_pos.ne', ?_⟩
  rw [← map_nsmul, H1.mk_eq_zero_iff]
  refine ⟨-(∑ x : Set.range z, x.val), Z1.ext fun g => ?_⟩
  let f (x : Set.range z) : Set.range z :=
    ⟨z g + M.ρ g x, by obtain ⟨_,h,rfl⟩ := x; exact ⟨g*h,z.mul ..⟩⟩
  have hf : Surjective f := by
    rintro ⟨_,h,rfl⟩
    refine ⟨⟨_,g⁻¹*h,rfl⟩,Subtype.ext ((z.mul ..).symm.trans ?_)⟩
    rw [mul_inv_cancel_left]
  have h : (∑ x : Set.range z, x.val) = ∑ x : Set.range z, (z g + M.ρ g x) :=
    (Fintype.sum_equiv (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf))
      _ _ (fun _ => rfl)).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at h
  rw [coboundary_apply, Z1.nsmul_apply,map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
    sub_eq_iff_eq_add]
  exact h


end CRep

namespace GS

variable {K : Type} [Field K] [NumberField K] [Places K]
    (G : GS K) [G.LocallyFiniteType]

/-- The p-primary subgroup of Sha. -/
abbrev ShaPrimary (p : Nat.Primes) : Type := PPrimary.part G.Sha p

theorem sha_torsion (x : G.Sha) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨n,hn,h⟩ := G.galPts.h1_torsion x.val
  exact ⟨n,hn,Subtype.ext h⟩

theorem card_sha_primary [Finite G.Sha] (p : Nat.Primes) :
    padicValNat p (Nat.card (G.ShaPrimary p)) = padicValNat p (Nat.card G.Sha) :=
  PPrimary.card ..

theorem finite_sha_of_primary (h : ∀ p, Finite (G.ShaPrimary p))
    (h' : ∀ᶠ p : Nat.Primes in cofinite, padicValNat p (Nat.card (G.ShaPrimary p)) = 0) :
    Finite G.Sha :=
  PPrimary.finite G.Sha G.sha_torsion h h'

end GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
