module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SUnits
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Kummer theory with restricted ramification.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable (K : Type) [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (n : ℕ) (hn : SupportedOn S n)

private lemma fg_of_index {A B : Type} [AddCommGroup A] [AddCommGroup B] [AddGroup.FG A]
    (f : A →+ B) (h : f.range.index ≠ 0) : AddGroup.FG B := by
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Finite (B ⧸ f.range) := (Nat.finite_of_card_ne_zero h)
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_exact (f := f.toIntLinearMap)
    (g := (QuotientAddGroup.mk' f.range).toIntLinearMap)
    (fun b ↦ QuotientAddGroup.eq_zero_iff b)
    QuotientAddGroup.mk_surjective)

lemma fg_sUnits (S : Finset Nat.Primes) : AddGroup.FG (sUnits K S) := by
  obtain ⟨e, -, he,-⟩ := exists_global_units_lattice K (Splaces K S)
    (show Finite (SPlace K S) from inferInstance) infinite_mem_Splaces
    (fun g v hv ↦ by rw [Subsingleton.elim g 1, one_smul]; exact hv)
    (sUnits K S) (fun _ ↦ mem_sUnits)
  have := fg_of_index e he
  exact AddGroup.fg_of_surjective (f := AddMonoidHom.fst (sUnits K S) ℤ) Prod.fst_surjective

namespace muS

abbrev inflate : (muS K n hn).H1 →ₗ[ℤ] (muRep K n).H1 :=
  (muS K n hn).inflateH1 (Iso.refl _)

lemma inflate_injective : Injective (inflate K n hn) :=
  (muS K n hn).inflateH1_injective _

lemma inflate_loc (r : Ref K) (v : Place K) (c) :
    muRep.locAbsH1 n r v (inflate K n hn c) =
      (atPlace K n hn r v).H1 ((muS K n hn).locH1 r v c) := by
  cases c; rfl

lemma range_inflate (c) :
    c ∈ (inflate K n hn).range ↔ ∀ v : FPlace K, v.p ∉ S → v.inertia ≤ c.ker :=
  (muS K n hn).mem_range_inflateH1 _ c

variable [NeZero n]

lemma kummer_mem_range_inflate (x : Additive Kˣ) :
    muRep.kummer K n x ∈ (inflate K n hn).range ↔
      ∀ v : FPlace K, v.p ∉ S → (n : ℤ) ∣ globalOrd v x := by
  rw [range_inflate]
  exact forall₂_congr fun v hv ↦ muRep.inertia_kummer v (mt (hn v.p) hv) x

private lemma exists_kummer (x : sUnits K S) :
    ∃ c, inflate K n hn c = muRep.kummer K n x :=
  (kummer_mem_range_inflate K n hn x).mpr fun v hv ↦ by rw [mem_sUnits_ord.mp x.2 v hv]; simp

/-- Kummer map on S-units. -/
def kummer : sUnits K S →+ (muS K n hn).H1 where
  toFun x := (exists_kummer K n hn x).choose
  map_zero' := inflate_injective K n hn (by rw [(exists_kummer K n hn _).choose_spec]; simp)
  map_add' x y := inflate_injective K n hn (by
    rw [map_add, (exists_kummer K n hn _).choose_spec, (exists_kummer K n hn _).choose_spec,
      (exists_kummer K n hn _).choose_spec]; exact map_add _ _ _)

lemma inflate_kummer (x : sUnits K S) :
    inflate K n hn (kummer K n hn x) = muRep.kummer K n x :=
  (exists_kummer K n hn x).choose_spec

lemma loc_kummer (r : Ref K) (v : Place K) (x : sUnits K S) :
    (atPlace K n hn r v).H1 ((muS K n hn).locH1 r v (kummer K n hn x)) =
      muRep.kummer v.Completion n (mapAddUnits K v.Completion x) := by
  rw [← inflate_loc, inflate_kummer, muRep.locAbsH1_kummer]

lemma kummer_eq_zero_iff (x : sUnits K S) :
    kummer K n hn x = 0 ↔ ∃ y : sUnits K S, n • y = x := by
  rw [← (inflate_injective K n hn).eq_iff, inflate_kummer, map_zero, muRep.kummer_eq_zero_iff]
  constructor
  · rintro ⟨y,hy⟩
    have h : y ∈ sUnits K S := (mem_sUnits_nsmul n).mp (hy.symm ▸ x.2)
    exact ⟨⟨y,h⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩

lemma kummer_surjective (h : PrincipalOut K S) :
    Surjective (kummer K n hn) := by
  intro c
  obtain ⟨x,hx⟩ := muRep.kummer_surjective K n (inflate K n hn c)
  have hd := (kummer_mem_range_inflate K n hn x).mp ⟨c,hx.symm⟩
  obtain ⟨y,hy⟩ := h ((divisorOrd K x).mapRange (· / (n : ℤ)) (by simp))
  have hz : x - n • y ∈ sUnits K S := mem_sUnits_ord.mpr fun v hv ↦ by
    rw [map_sub, map_nsmul, hy v hv, Finsupp.mapRange_apply, divisorOrd_apply, nsmul_eq_mul,
      Int.mul_ediv_cancel' (hd v hv), sub_self]
  refine ⟨⟨_,hz⟩, inflate_injective K n hn ?_⟩
  rw [inflate_kummer]
  show muRep.kummer K n (x - n • y) = _
  rw [map_sub, hx, muRep.kummer_nsmul, sub_zero]

private lemma finite_H1_of_principalOut (h : PrincipalOut K S) :
    Finite (muS K n hn).H1 := by
  have := fg_sUnits K S
  have surj := kummer_surjective K n hn h
  have := AddGroup.fg_of_surjective surj
  refine _root_.AddCommGroup.finite_of_fg_isAddTorsion _ fun c ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos n,?_⟩
  obtain ⟨x,rfl⟩ := surj c
  rw [← map_nsmul, kummer_eq_zero_iff]
  exact ⟨x,rfl⟩

end muS

lemma muRep.finite_unramH1 (hn : SupportedOn S n) :
    {c : (muRep K n).H1 | ∀ (v : FPlace K), v.p ∉ S → v.inertia ≤ c.ker}.Finite := by
  obtain ⟨T,hst,hT⟩ := exists_principalOut K S
  have : NeZero n := ⟨hn.ne_zero⟩
  have := muS.finite_H1_of_principalOut K n (hn.mono hst) hT
  refine (Set.finite_range (muS.inflate K n (hn.mono hst))).subset ?_
  intro c hc
  exact (muS.range_inflate ..).mpr fun v hv ↦ hc v (mt (@hst _) hv)

lemma muS.finite_H1 : Finite (muS K n hn).H1 := by
  have h := muRep.finite_unramH1 K n hn
  rw [show _ = Set.range (muS.inflate K n hn) from Set.ext fun c ↦ (muS.range_inflate ..).symm] at h
  have : Finite (Set.range (muS.inflate K n hn)) := h
  exact Finite.of_injective (Set.rangeFactorization (muS.inflate K n hn)) fun _ _ h ↦
    muS.inflate_injective K n hn (congrArg Subtype.val h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
