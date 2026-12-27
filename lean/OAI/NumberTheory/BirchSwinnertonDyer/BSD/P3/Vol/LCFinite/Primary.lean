module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HatSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}}


open Category Preadditive

variable {X Y : P.RAb}

namespace LCFinite

open Adic
attribute [local irreducible] Frac.functor

lemma epi_frac (hX : LCFinite X) (p : Option ℕ) :
    Epi (Frac.ι p X) := by
  let f := Frac.ι p X
  have fin : elen (image f) ≠ ⊤ := ne_top_of_le_ne_top hX (by rw [← erk_eq_elen_image]; exact erk_le_elen_source _)
  have h : Frac.IsLocal p (image f) := by
    intro n
    have : TF (Frac.mult p n) (Frac.obj p X) := by
      have := Frac.isLocal_obj p X n
      exact inferInstanceAs (Mono _)
    have := (this.of_mono (image.ι f)).mono
    exact isIso_of_mono_of_elen_le _ le_rfl fin
  obtain ⟨g,hg⟩ := Frac.exists_desc h (factorThruImage f)
  have e : g ≫ image.ι f = 𝟙 _ :=
    Frac.hom_ext (Frac.isLocal_obj p X) (by rw [← assoc,hg,image.fac,comp_id])
  have := epi_of_epi_fac e
  change Epi f
  rw [← image.fac f]; infer_instance

lemma frac (hX : LCFinite X) (p : Option ℕ) : LCFinite (Frac.obj p X) := by
  have := hX.epi_frac p
  exact ne_top_of_le_ne_top hX (elen_le_of_epi (Frac.ι p X))

lemma red (hX : LCFinite X) (n : ℕ) : LCFinite (Red n X) :=
  ne_top_of_le_ne_top hX (elen_le_of_epi (mk n X))

variable [P.Saturated]

lemma epi_hat (hX : LCFinite X) (p : ℕ) : Epi (ι p X) := by
  refine hX.compact.epi_limit (D := tower p X)
    (fun _ => (hX.red _).compact.lc) _ ?_
  intro n
  change Epi (ι p X ≫ Hat.π p X n)
  rw [Hat.ι_π]; infer_instance

lemma hat (hX : LCFinite X) (p : ℕ) : LCFinite (Hat p X) := by
  have := hX.epi_hat p
  exact ne_top_of_le_ne_top hX (elen_le_of_epi (ι p X))

attribute [local irreducible] Hat

omit [P.Saturated] in
lemma entropy_primary (hX : LCFinite X) (p : ℕ) :
    elen (kernel (Frac.ι (some p) X)) = ⨆ n : ℕ, elen (Red (p^n) X) := by
  rw [← esize_kernelSubobject, Frac.kernelSubobject_ι]
  simp only [Frac.block_some]
  rw [Probe.esize_iSup]
  · refine iSup_congr fun n => ?_
    have h : erk (p^n • 𝟙 X) ≠ ⊤ := ne_top_of_le_ne_top hX (erk_le_elen_source _)
    rw [esize_kernelSubobject, elen_kernel _ h]
    exact (elen_cokernel _ h).symm
  · apply Monotone.directed_le
    refine monotone_nat_of_le_succ fun n => ?_
    simpa [pow_succ',mul_smul] using kernelSubobject_comp_le (p^n • 𝟙 X) (p • 𝟙 X)

omit [P.Saturated] in
private lemma hat_frac_zero (p : ℕ) :
    IsZero (Hat p (Frac.obj (some p) X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Hat.hom_ext
  intro n
  let Y := Frac.obj (some p) X
  have : IsIso (p^n • 𝟙 Y) := by
    simpa only [Frac.block_some] using (Frac.isLocal_obj (some p) X).isIso_block 0 n
  have z : mk (p^n) Y = 0 := (cancel_epi (p^n • 𝟙 Y)).mp (by simp)
  have : IsZero (Red (p^n) Y) :=
    (IsZero.iff_id_eq_zero _).mpr ((cancel_epi (mk (p^n) Y)).mp (by rw [comp_id,comp_zero,z]))
  exact this.eq_of_tgt ..

lemma primary_isIso (hX : LCFinite X) (p : ℕ) :
    IsIso (kernel.ι (Frac.ι (some p) X) ≫ ι p X) := by
  let f := Frac.ι (some p) X
  have : Epi f := hX.epi_frac _
  have hk : LCFinite (kernel f) := ne_top_of_le_ne_top hX (elen_kernel_le f)
  have ex := Completion.exact_hat p (.kernel f) (fun _ => hk.red _) (fun _ => hX.red _)
    (fun _ => (hX.frac _).red _)
  have := hk.epi_hat p
  have := ex.epi_iff.mpr ((hat_frac_zero p).eq_of_tgt ..)
  have : Epi (kernel.ι f ≫ ι p X) := by rw [← Hat.ι_map]; infer_instance
  exact isIso_of_epi_of_elen_le (kernel.ι f ≫ ι p X)
    ((hX.entropy_primary p).le.trans (iSup_le fun n => elen_le_of_epi (Hat.π p X n))) (hX.hat p)

lemma frac_hat_zero (hX : LCFinite X) (p : ℕ) :
    IsZero (Frac.obj (some p) (Hat p X)) := by
  have := hX.primary_isIso p
  let k := kernel.ι (Frac.ι (some p) X)
  apply Frac.isZero_iff.mpr
  apply (cancel_epi (k ≫ ι p X)).mp
  rw [assoc, ← Frac.ι_map, ← assoc, kernel.condition, zero_comp, comp_zero]

omit [P.Saturated] in
lemma local_of_ι_zero (hX : LCFinite X) (hz : ∀ p : Nat.Primes, ι p X = 0) :
    Frac.IsLocal none X := by
  have hp (p : Nat.Primes) : IsIso (p.val • 𝟙 X) := by
    have ex : ExactPair (p.val • 𝟙 X) (mk p X) := .cokernel _
    have e : Adic.mk (p.val ^ 1) X = 0 := by rw [← Hat.ι_π, hz, zero_comp]
    rw [pow_one] at e
    have := ex.epi_iff.mpr e
    exact isIso_of_epi_of_elen_le _ le_rfl hX
  rw [Frac.isLocal_none_iff]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he]; infer_instance
    obtain ⟨p,hp',k,rfl⟩ := Nat.exists_prime_and_dvd he
    have hk := Nat.pos_of_mul_pos_left hn
    have := ih k (by nlinarith [hp'.one_lt]) hk
    have : IsIso (p • 𝟙 X) := hp ⟨p,hp'⟩
    rw [show (p*k) • 𝟙 X = (p • 𝟙 X) ≫ (k • 𝟙 X) by
      rw [nsmul_comp, id_comp, mul_smul]]
    infer_instance

omit [P.Saturated] in
private lemma joint (hX : LCFinite X) (k : Y ⟶ X) [Mono k]
    (hf : k ≫ Frac.ι none _ = 0)
    (hh : ∀ p : Nat.Primes, k ≫ ι p X = 0) : k = 0 := by
  have hY : LCFinite Y := ne_top_of_le_ne_top hX (elen_le_of_mono k)
  have := (local_of_ι_zero hY (fun p => by
    have := hX.mono_hat p k
    rw [← cancel_mono (Hat.map p k), Hat.ι_map, hh, zero_comp])).isIso_ι
  have e : Frac.ι none Y = 0 := by
    rw [← cancel_mono ((Frac.functor none).map k), Frac.ι_map, hf, zero_comp]
  have z : 𝟙 Y = 0 := (cancel_mono (Frac.ι none Y)).mp (by rw [id_comp,zero_comp,e])
  rw [← id_comp k,z,zero_comp]

omit [P.Saturated] in
private lemma local_red (p q : Nat.Primes) (ne : p ≠ q) (n : ℕ) (X : P.RAb) :
    Frac.IsLocal (some p.val) (Red (q.val^n) X) := by
  let r := q.val^n
  have hc : Nat.Coprime p q := (Nat.coprime_primes p.2 q.2).mpr (fun h => ne (Subtype.ext h))
  obtain ⟨a,b,h⟩ := (hc.pow_right n).isCoprime
  let d := 𝟙 (Red r X)
  have h' : a • (p.val • d) = d := by
    have e : (a * (p.val:ℤ) + b * r) • d = d := by rw [h,one_smul]
    rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,
      Red.nsmul_id,smul_zero,add_zero] at e
    exact e
  rw [Frac.isLocal_some_iff]
  exact ⟨⟨a • d, by rw [comp_zsmul, comp_id]; exact h', by rw [zsmul_comp,id_comp]; exact h'⟩⟩

private lemma orthogonal (hX : LCFinite X) (p q : Nat.Primes) (ne : p ≠ q)
    (f : Hat p X ⟶ Hat q Y) : f = 0 := by
  apply Hat.hom_ext
  intro n
  rw [zero_comp]
  obtain ⟨g,hg⟩ := Frac.exists_desc (local_red p q ne n Y) (f ≫ Hat.π q Y n)
  rw [← hg,(hX.frac_hat_zero p).eq_of_src g 0,comp_zero]

private lemma to_tor (hX : LCFinite X) (p : Nat.Primes) :
    ∃ f : Hat p X ⟶ kernel (Frac.ι none X),
      f ≫ kernel.ι _ ≫ ι p X = 𝟙 _ := by
  let c := kernel.ι (Frac.ι (some p.val) X)
  have : IsIso (c ≫ ι p X) := hX.primary_isIso p
  let g := inv (c ≫ ι p X) ≫ c
  have hY : Frac.IsLocal (some p.val) (Frac.obj none X) :=
    fun _ => (Frac.isLocal_none_iff _).mp (Frac.isLocal_obj none X) p p.2.pos
  have e : g ≫ Frac.ι none X = 0 := by
    obtain ⟨k,hk⟩ := Frac.exists_desc hY (Frac.ι none X)
    rw [← hk]
    simp [g,c]
  exact ⟨kernel.lift _ _ e, by rw [kernel.lift_ι_assoc]; unfold g; rw [assoc,IsIso.inv_hom_id]⟩

omit [P.Saturated] in
private lemma orthogonal_le {I : Type*} (A : I → P.RAb) (f : X ⟶ Y)
    (i : ∀ j, A j ⟶ X) (p : ∀ j, Y ⟶ A j)
    (h : ∀ j, i j ≫ f ≫ p j = 𝟙 _)
    (h' : ∀ j k, j ≠ k → i j ≫ f ≫ p k = 0) :
    ∑' j, elen (A j) ≤ erk f := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let B := fun j : s => A j
  let k : (⨁ B) ⟶ Y := biproduct.desc (fun j => i j) ≫ f
  have hk (j : s) : k ≫ p j = biproduct.π B j := by
    apply biproduct.hom_ext'
    intro l
    simp only [k,assoc,biproduct.ι_desc_assoc]
    by_cases e : l = j
    · subst l; simpa using h j
    · rw [h' _ _ (fun he => e (Subtype.ext he)), biproduct.ι_π_ne _ e]
  have : Mono k := by
    refine ⟨fun _ _ e => biproduct.hom_ext _ _ fun j => ?_⟩
    rw [← hk,← assoc,e,assoc]
  rw [← Finset.sum_attach]
  exact (elen_biproduct B).ge.trans ((erk_of_mono k).ge.trans (erk_comp_le_right _ _))

lemma tor_isIso (hX : LCFinite X) :
    IsIso (kernel.ι (Frac.ι none X) ≫ Pi.lift (fun p : Nat.Primes => ι p X)) := by
  let A := fun p : Nat.Primes => Hat p X
  let k := kernel.ι (Frac.ι none X)
  let f := k ≫ Pi.lift (fun p : Nat.Primes => ι p X)
  have eq p : f ≫ Pi.π A p = k ≫ ι p X := by rw [show f = _ from rfl, assoc, Pi.lift_comp_π]
  have : Mono f := by
    have z : kernel.ι f = 0 := by
      rw [← cancel_mono k, zero_comp]
      refine joint hX _ (by simp [k]) (fun p => ?_)
      rw [assoc, ← eq, ← assoc,kernel.condition, zero_comp]
    exact (ExactPair.kernel f).mono_iff.mpr z
  apply isIso_of_mono_of_elen_le f _ (ne_top_of_le_ne_top hX (elen_kernel_le (Frac.ι none X)))
  rw [← erk_of_mono f, elen_pi]
  choose i hi using hX.to_tor
  exact orthogonal_le A f i (Pi.π A) (fun p => by rw [eq]; exact hi _)
    (fun p q ne => hX.orthogonal p q ne _)

lemma entropy_tor (hX : LCFinite X) :
    elen (kernel (Frac.ι none X)) = ∑' p : Nat.Primes, elen (Hat p X) := by
  have := hX.tor_isIso
  exact (@elen_of_isIso _ _ _ _ _ _ _ this).trans (elen_pi _)

lemma entropy_eq (hX : LCFinite X) :
    X.entropy = (Frac.obj none X).entropy + ∑' p : Nat.Primes, (Hat p X).entropy := by
  have := hX.epi_frac none
  have e := elen_kernel_add_elen (Frac.ι none X)
  rw [hX.entropy_tor,add_comm] at e
  exact e.symm

lemma splitting (hX : LCFinite X) :
    IsIso (biprod.lift (Frac.ι none X) (Pi.lift (fun p : Nat.Primes => ι p X))) := by
  let f := biprod.lift (Frac.ι none X) (Pi.lift (fun p : Nat.Primes => ι p X))
  have : Mono f := by
    apply (ExactPair.kernel f).mono_iff.mpr
    apply hX.joint
    · simpa only [zero_comp,f,biprod.lift_fst] using kernel.condition_assoc f biprod.fst
    · intro p
      simpa only [zero_comp,f,biprod.lift_snd_assoc,Pi.lift_comp_π] using
        kernel.condition_assoc f (biprod.snd ≫ Pi.π _ p)
  apply isIso_of_mono_of_elen_le f _ hX
  rw [elen_biprod,elen_pi]
  exact hX.entropy_eq.ge

lemma tor_sum (hX : LCFinite X) :
    ∃ i : ∀ p : Nat.Primes, Hat p X ⟶ kernel (Frac.ι none X),
      (∀ p, i p ≫ kernel.ι _ ≫ ι p X = 𝟙 _) ∧ IsIso (Sigma.desc i) := by
  choose i hi using hX.to_tor
  have e := orthogonal_le _ (Sigma.desc i) (Sigma.ι _) (fun p => kernel.ι _ ≫ ι p X)
    (fun p => by rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc]; exact hi _) (fun p q ne => hX.orthogonal p q ne _)
  refine ⟨i,hi,?_⟩
  rw [← hX.entropy_tor] at e
  have nf := ne_top_of_le_ne_top hX (elen_kernel_le (Frac.ι none X))
  have := epi_of_elen_le_erk e nf
  exact isIso_of_epi_of_elen_le _ (by rw [elen_sigma,hX.entropy_tor]) nf

end LCFinite
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
