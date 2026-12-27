module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Quintic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Optimal splitting fields
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CategoryTheory

private lemma nsmul_id (G : AV ℚ) (n : ℕ) (x : G.Sha) :
    (n • (𝟙 G.toGS)).onSha x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,succ_nsmul,GS.onSha_add]; simp [ih]

open Module

private lemma norm (G : AV ℚ) (x : G.Sha) (L : Type) [Field L] [CharZero L]
    (h : G.galResH1 (GalAbs.lift ℚ L) x.val = 0) :
    finrank ℚ L • x = 0 := by
  by_cases hz : finrank ℚ L = 0
  · simp [hz]
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  have : NumberField L := .mk
  let := Places.canonical L
  have hi : (G.resUnit L).onSha x = 0 := by
    apply ((G.bc (algebraMap ℚ L)).resSha ℚ).injective
    rw [map_zero]
    apply Subtype.ext
    rw [GS.resSha_apply,GS.NatHom.val_onSha]
    have e := GS.galResH1_natural (G := G.toGS) (i := GalAbs.lift ℚ L)
      (u := G.resUnit L) (c := x.val)
    rw [h, map_zero] at e
    exact (congrArg ((G.bc (algebraMap ℚ L)).resEval ℚ).onGalPts.H1 e).trans (map_zero _)
  rw [← nsmul_id,← GS.resUnit_resTrace,GS.onSha_comp,AddMonoidHom.comp_apply,hi,map_zero]

open IntermediateField
open BSDSpec.Quintic (solution)
open scoped Classical

private def target (b : Code) : ℕ :=
  (if (5:ℤ) ∣ b.1 then 1 else 5) * (if ∀ j, 2 ∣ b.2 j - b.2 0 then 1 else 2)

private abbrev root : ℂ := Real.sqrt 11

private lemma sq : root ^2 = 11 := by
  unfold root; norm_cast; norm_num

private lemma bounds (b : Code) :
    0 < finrank ℚ (solution H b) ∧ finrank ℚ (solution H b) ≤ target b := by
  have h : IsIntegral ℚ root := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [sq, ←map_ofNat (algebraMap ℚ ℂ)]; exact isIntegral_algebraMap)
  have h2 : finrank ℚ ℚ⟮root⟯ ≤ 2 := by
    let p : Polynomial ℚ := Polynomial.X^2 - Polynomial.C 11
    have hp : p.natDegree = 2 := by simp [p]
    rw [adjoin.finrank h, ←hp]
    apply Polynomial.natDegree_le_of_dvd
    · apply minpoly.dvd; simp [p,sq]
    · intro hz; rw [hz] at hp; simp at hp
  have := adjoin.finiteDimensional h
  have step (p : Prop) [Decidable p] (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
      (m : ℕ) (hm : finrank ℚ M ≤ m) :
      let L := if p then (⊥ : IntermediateField ℚ ℂ) else M
      FiniteDimensional ℚ L ∧ finrank ℚ L ≤ if p then 1 else m := by
    by_cases hp : p
    · rw [_root_.ite_eq_left hp]
      exact ⟨by infer_instance, by simp [hp]⟩
    · rw [_root_.ite_eq_right hp]
      exact ⟨by infer_instance,by rwa [_root_.ite_eq_right hp]⟩
  have mul (K L : IntermediateField ℚ ℂ) (m n : ℕ)
      (k : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ m)
      (l : FiniteDimensional ℚ L ∧ finrank ℚ L ≤ n) :
      0 < finrank ℚ ↥(K ⊔ L) ∧ finrank ℚ ↥(K ⊔ L) ≤ m*n := by
    have := k.1
    have := l.1
    exact ⟨Module.finrank_pos,(finrank_sup_le _ _).trans (Nat.mul_le_mul k.2 l.2)⟩
  unfold solution target
  exact mul _ _ _ _ (step _ H _ finrank_H.le) (step _ _ _ h2)

namespace Setup

variable {F : EC ℚ} (d : Setup F)

private lemma need (b) (n : ℕ) (hn : n • d.cls b = 0) : target b ∣ n := by
  rw [← map_nsmul,d.cls_zero] at hn
  have h5 : 5 ∣ (n:ℤ) ∨ 5 ∣ b.1 := by
    apply (Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_or_dvd
    simpa using hn.1
  have h2 : 2 ∣ (n:ℤ) ∨ ∀ j, 2 ∣ b.2 j - b.2 0 := by
    refine or_iff_not_imp_left.mpr (fun h j => Or.resolve_left ?_ h)
    apply (Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_or_dvd
    simpa [mul_sub] using hn.2 j
  unfold target
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ?_
  · split_ifs <;> decide
  · split
    · exact one_dvd n
    · rename_i h; exact_mod_cast h5.resolve_right h
  · split
    · exact one_dvd n
    · rename_i h; exact_mod_cast h2.resolve_right h

private lemma split_both (b) (K : Type) [Field K] [CharZero K]
    (ht : 5 ∣ b.1 ∨ Nonempty (H →ₐ[ℚ] K))
    (hq : Binary.level b.2 ∨ ∃ u : K, u^2 = 11) :
    (A F).galResH1 (GalAbs.lift ℚ K) (d.cls b) = 0 := by
  refine d.split (K := K) b (GalAbs.lift ℚ K) (writes _ _ _ _ ?_ ?_)
  · exact ht.imp_right fun ⟨i⟩ => cycl_split _ _ i
  · exact hq.imp_right fun ⟨u,hu⟩ => square_split _ _ u hu

public lemma solution_split (b) :
    (A F).galResH1 (GalAbs.lift ℚ (solution H b)) (d.cls b) = 0 := by
  refine d.split_both b (solution H b) ?_ ?_
  · by_cases h : 5 ∣ b.1
    · exact .inl h
    · have le : H ≤ solution H b := by
        unfold solution; rw [_root_.ite_eq_right h]; exact le_sup_left
      exact .inr ⟨IntermediateField.inclusion le⟩
  · by_cases h : ∀ j, 2 ∣ b.2 j - b.2 0
    · exact .inl h
    · have le : ℚ⟮root⟯ ≤ solution H b := by
        unfold solution; rw [_root_.ite_eq_right h]; exact le_sup_right
      exact .inr ⟨⟨root,le (mem_adjoin_simple_self ℚ root)⟩,Subtype.ext sq⟩

public lemma degree (b) : 0 < finrank ℚ (solution H b) := (bounds b).1

private lemma annihilated (b) (L : Type) [Field L] [CharZero L]
    (h : (A F).galResH1 (GalAbs.lift ℚ L) (d.cls b) = 0) :
    finrank ℚ L • d.cls b = 0 :=
  congrArg Subtype.val (norm _ (d.visible b) L h)

public lemma period (b) (n : ℕ) :
    n • d.cls b = 0 ↔ finrank ℚ (solution H b) ∣ n := by
  have hz := d.annihilated b _ (d.solution_split b)
  constructor
  · intro hn
    rw [le_antisymm (bounds b).2 (Nat.le_of_dvd (degree b) (d.need b _ hz))]
    exact d.need b n hn
  · rintro ⟨m,rfl⟩
    rw [mul_comm,mul_smul,hz,smul_zero]

public lemma index (b) (L : Type) [Field L] [CharZero L]
    (h : (A F).galResH1 (GalAbs.lift ℚ L) (d.cls b) = 0) :
    finrank ℚ (solution H b) ∣ finrank ℚ L :=
  (d.period b _).mp (d.annihilated b L h)

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
