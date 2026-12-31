module

public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.BZ.LetterBasic
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.LocalChar.Finite
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-! # The inverse roots for cuspidal pairs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {π τ : UPCusp K}

local notation "q" => (resCard K : ℂ)
local notation "ϖ" => uniformizer K

lemma normPow_pi (s : ℂ) : (LocalChar.normPow K s ϖ : ℂ) = (q ^ s)⁻¹ := by
  have h : q ≠ 0 := by have := one_lt_resCard K; exact_mod_cast (by omega : resCard K ≠ 0)
  rw [LocalChar.coe_normPow,coe_modulus_uniformizer,Real.log_inv,
    Complex.cpow_def_of_ne_zero h,← Complex.exp_neg]
  simp [mul_comm]

lemma normPow_congr {s t : ℂ} (e : q ^ s = q ^ t) :
    LocalChar.normPow K s = LocalChar.normPow K t :=
  (LocalChar.unramified_normPow _).ext (LocalChar.unramified_normPow _)
    (Units.ext (by rw [normPow_pi,normPow_pi,e]))

private lemma root_cover (π τ : UPCusp K) :
    ∃ A : Finset ℂ, A.card ≤ π.rank ∧ ∀ a, IsUSCRoot π τ a → a ∈ A := by
  let c := π.toIrr.central ϖ / τ.toIrr.dual.central ϖ
  refine ⟨Polynomial.nthRootsFinset π.rank (c:ℂ),
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..), ?_⟩
  rintro _ ⟨s,rfl,h⟩
  rw [Polynomial.mem_nthRootsFinset π.pos, ← inv_inv (q ^ s), ← normPow_pi]
  let d := LocalChar.normPow K s ϖ
  have e : d⁻¹ ^ π.rank = c := by
    unfold c d
    rw [← h, Irr.central_nu]
    simp
  rw [← e,Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val]

lemma mem_uscRoots {a : ℂ} : a ∈ uscRoots π τ ↔ IsUSCRoot π τ a := by
  obtain ⟨A,_,h⟩ := root_cover π τ
  have hf : {a | IsUSCRoot π τ a}.Finite :=
    A.finite_toSet.subset (fun a ha => h a ha)
  rw [uscRoots,dite_eq_left hf,Set.Finite.mem_toFinset,Set.mem_ofPred]

variable [BasicTheory K]

lemma nu_dual_symm (x y : Irr K) (s : ℂ) : x.nu s = y.dual ↔ y.nu s = x.dual := by
  rw [← Irr.dual_injective.eq_iff, Irr.dual_nu,Irr.dual_dual,
    ← (Irr.nu_injective s).eq_iff]
  simp [Irr.nu_nu,eq_comm]

lemma dual_re {s : ℂ} (h : π.toIrr.nu s = τ.toIrr.dual) : s.re = 0 := by
  simpa only [Irr.slope_nu _ π.pos,UPCusp.slope_toIrr,zero_add,Irr.slope_dual,neg_zero]
    using congrArg Irr.slope h

lemma IsUSCRoot.symm {a : ℂ} (h : IsUSCRoot π τ a) : IsUSCRoot τ π a := by
  obtain ⟨s,rfl,h⟩ := h
  exact ⟨s,rfl,(nu_dual_symm ..).mp h⟩

lemma IsUSCRoot.dual {a : ℂ} (h : IsUSCRoot π τ a) :
    IsUSCRoot π.dual τ.dual a⁻¹ := by
  obtain ⟨s,rfl,h⟩ := h
  exact ⟨-s,(Complex.cpow_neg ..).symm,
    by rw [π.toIrr_dual,τ.toIrr_dual,← Irr.dual_nu,h]⟩

theorem rootsTheory : Roots K where
  card_le π τ := by
    obtain ⟨_,ha,h⟩ := root_cover π τ
    exact (Finset.card_le_card (fun _ hx => h _ (mem_uscRoots.mp hx))).trans ha
  mem _ _ _ := mem_uscRoots
  mem_cpow π τ s := by
    rw [mem_uscRoots]
    refine ⟨?_, fun h => ⟨s,rfl,h⟩⟩
    rintro ⟨t,e,h⟩
    rw [← h,Irr.nu,Irr.nu,normPow_congr e]
  norm_eq h := by
    obtain ⟨s,rfl,e⟩ := mem_uscRoots.mp h
    rw [Complex.norm_natCast_cpow_of_pos ((Nat.zero_lt_one).trans (one_lt_resCard K)),
      dual_re e,Real.rpow_zero]
  symm _ _ := by
    ext a
    rw [mem_uscRoots,mem_uscRoots]
    exact ⟨IsUSCRoot.symm,IsUSCRoot.symm⟩
  dual π τ := by
    apply (Multiset.Nodup.ext (Finset.nodup _) ((Finset.nodup _).map inv_injective)).mpr
    intro a
    simp only [Multiset.mem_map, ← Finset.mem_def, mem_uscRoots]
    constructor
    · intro h
      exact ⟨a⁻¹, by simpa only [UPCusp.dual_dual] using h.dual,inv_inv _⟩
    · rintro ⟨_,h,rfl⟩
      exact h.dual
  twist {χ} h π τ := by
    ext a
    rw [mem_uscRoots,mem_uscRoots]
    simp only [IsUSCRoot]
    refine exists_congr fun s => and_congr_right (fun _ => ?_)
    rw [UPCusp.toIrr_twist _ h, UPCusp.toIrr_twist _ h,Irr.dual_twist]
    rw [← (Irr.twist_injective χ⁻¹).eq_iff]
    simp [Irr.nu,Irr.twist_twist,mul_comm χ]

open scoped Classical

/-- Formula for orders on a pair of unitary cuspidal representations. -/
abbrev UscOrd (π τ : UPCusp K) (γ : MerUnits) : Prop :=
  ∀ s : ℂ, γ.ord s =
    (if π.toIrr.nu s = τ.toIrr.dual then 1 else 0) -
    (if π.toIrr.nu (s - 1) = τ.toIrr.dual then 1 else 0)

lemma dual_nu_dual (x y : Irr K) (s : ℂ) :
    x.dual.nu (1-s) = y.dual.dual ↔ x.nu (s-1) = y.dual := by
  rw [show 1-s = -(s-1) by ring, ← Irr.dual_nu, Irr.dual_injective.eq_iff]

lemma degree_of_rat {n : ℕ} (hn : 1 < n) (f : MerUnits) (hr : f.val ∈ rational n)
    (ho : ∀ s, f.ord s = 0) : ∃ d, f.HasDegree n d := by
  obtain ⟨d,c,rfl⟩ := monomial_of_rat hn f hr ho
  refine ⟨d,c,?_⟩
  congr 1
  ext s
  rw [MerUnits.zpow_apply,MerUnits.expLinear_apply,MerUnits.expLinear_apply,
    ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

lemma UscOrd.degree {γ : MerUnits} (h : UscOrd π τ γ) (hr : γ.val ∈ rational (resCard K)) :
    ∃ d, (γ * MerUnits.ofRoots (resCard K) (uscRoots π τ).val /
      (MerUnits.ofRoots (resCard K) (uscRoots π.dual τ.dual).val).reflect 1).HasDegree
        (resCard K) d := by
  have hn := one_lt_resCard K
  have : Roots K := rootsTheory
  apply degree_of_rat hn
  · rw [map_div,map_mul,MerUnits.val_reflect]
    exact div_mem (mul_mem hr (ofRoots_mem_rational hn _))
      (reflect_mem_rational _ (ofRoots_mem_rational hn _))
  · intro s
    simp only [MerUnits.ord_div, MerUnits.ord_mul, MerUnits.ord_reflect, MerUnits.ord_ofRoots hn,
      Multiset.count_eq_of_nodup (Finset.nodup _), ← Finset.mem_def, Roots.mem_cpow,
      UPCusp.toIrr_dual,dual_nu_dual,h s,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ring

omit [BasicTheory K] in
private lemma test_letter (l : Letter K) (τ : UPCusp K) (s : ℝ) :
    l.base.toIrr.nu (s + (l.exp : ℂ)) = τ.toIrr ↔ (⟨τ,-s⟩ : Letter K) = l := by
  rw [← Letter.toIrr_injective.eq_iff]
  change _ ↔ τ.toIrr.nu ↑(-s) = l.base.toIrr.nu _
  symm
  rw [← (Irr.nu_injective s).eq_iff,Irr.nu_nu,Irr.nu_nu,Complex.ofReal_neg,
    neg_add_cancel,Irr.nu_zero,eq_comm,add_comm _ (s : ℂ)]

lemma count_of_usc (γ : Irr K → Irr K → MerUnits)
    (hord : ∀ x y : UPCusp K, UscOrd x y (γ x.toIrr y.toIrr))
    (hsupp : ∀ x y, γ x y = (x.support.map fun l => γ l.toIrr y).prod)
    (hnu : ∀ x y z, γ (x.nu z) y = (γ x y).translate z)
    (x : Irr K) (τ : UPCusp K) (s : ℝ) :
    (γ x τ.toIrr.dual).ord (s : ℂ) =
      (x.support.count ⟨τ, -s⟩ : ℤ) - x.support.count ⟨τ, 1 - s⟩ := by
  rw [hsupp,← τ.toIrr_dual]
  induction x.support using Multiset.induction with
  | empty => simp
  | cons l L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,MerUnits.ord_mul,ih,Letter.toIrr,hnu,
      MerUnits.ord_translate,hord _ _ _,UPCusp.toIrr_dual,Irr.dual_dual,
      show (s : ℂ)+l.exp-1 = ↑(s-1) + (l.exp : ℂ) by push_cast; ring,
      test_letter,test_letter,neg_sub,Multiset.count_cons,Multiset.count_cons]
    push_cast
    ring
end OAI.NumberTheory.Langlands.FiniteRS
