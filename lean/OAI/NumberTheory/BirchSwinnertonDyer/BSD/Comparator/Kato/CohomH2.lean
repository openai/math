module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes

/-!
# Cochains for the determinant comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec.Kato Common _root_.CochainComplex CochainComplex
open Nat (Primes)

section Differential
open CRep
variable {n : ℕ} {G : Type} [Group G]

private lemma steps_succ (y : Fin (n+2) → G) (j : Fin (n+1)) :
    steps (y ∘ j.succ.succAbove) = Fin.contractNth j (·*·) (steps y) := by
  funext k
  rcases lt_trichotomy k.val j.val with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    dsimp only [steps, Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_of_lt h),
      Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.succ_lt_succ h)]
    rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    dsimp only [steps, Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.lt_succ_of_le h.le),
      Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_le_succ h.ge)]
    rw [mul_assoc, ← Fin.succ_castSucc, inv_mul_cancel_left]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    dsimp only [steps, Function.comp_apply]
    rw [Fin.succAbove_of_le_castSucc _ _ (by exact h),
      Fin.succAbove_of_le_castSucc _ _ (by exact Nat.succ_le_succ h.le)]
    rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] {R : Type} [CommRing R] (M : CRep R G)

abbrev action : G → M → M := fun g x => M.ρ g x

lemma differential (f : M.Cochain n) (x) :
    M.d n f x = δ (action M) f x := by
  rw [d_apply, Simplex.δ, Fin.sum_univ_succ, δ]
  apply congrArg₂ (·+·)
  · rw [Fin.succAbove_zero]
    have ht : steps (walk 1 x ∘ Fin.succ) = x ∘ Fin.succ :=
      congrArg (fun w => w ∘ Fin.succ) (steps_walk 1 x)
    have h0 : walk 1 x ((0 : Fin (n+1)).succ) = (x 0)⁻¹ := by
      rw [walk, Fin.cons_succ, walk_head, mul_one]
    rw [ht, Function.comp_apply, h0, inv_inv, Fin.val_zero, pow_zero, one_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [steps_succ, steps_walk, Function.comp_apply, Fin.succ_succAbove_zero,
      walk_head, inv_one, map_one, Module.End.one_apply, Fin.val_succ]

end Differential

abbrev globalQ (S : Finset Primes) : Global placesQ S where
  G := GalS ℚ S
  π := GalS.proj ℚ S
  quotient := GalRam.isQuotientMap_proj _ _
  ker := (GalRam.proj_ker _ _).trans (GalRam.subgroup_eq _ _)
  arch := GalS.loc S (.canon ℚ) (.infinite ratInf)
  arch_apply g hg := by
    obtain rfl := (ratInf.local_eq_or g).resolve_left hg
    exact congrArg (GalS.proj ℚ S) IPlace.ratInf_conj

variable {S : Finset Primes} {R : Type} [CommRing R]
    (M : CRep R (GalS ℚ S))

section Plus
open mappingFiber

abbrev real := M.loc (.canon ℚ) (.infinite ratInf)
abbrev atReal := M.locAt (.canon ℚ) (.infinite ratInf)

abbrev Pair (n : ℕ) := M.Cochain (n+1) × (real M).Cochain n

abbrev pairEquiv (n : ℕ) :
    Pair M n ≃ₗ[R] M.plusComplex.X ↑(n+1) :=
  (termEquiv (atReal M) ↑(n+1) ↑n rfl).symm

lemma pair_d (n : ℕ) (w : Pair M n) :
    M.plusComplex.d ↑(n+1) ↑(n+2) (pairEquiv M n w) =
    pairEquiv M (n+1) (M.d (n+1) w.1, (atReal M).f ↑(n+1) w.1 - (real M).d n w.2) := by
  have h := d_pair (atReal M) ↑(n+1) ↑(n+2) ↑n rfl rfl w.1 w.2
  rw [M.cochains_d, (real M).cochains_d] at h
  exact h

lemma cycle_iff (n : ℕ) (w : Pair M n) :
    M.plusComplex.d ↑(n+1) ↑(n+2) (pairEquiv M n w) = 0 ↔
    PlusCycle (action M) (globalQ S).arch w := by
  rw [pair_d, (pairEquiv M (n+1)).map_eq_zero_iff, Prod.mk_eq_zero, sub_eq_zero]
  rw [ContinuousMap.ext_iff, ContinuousMap.ext_iff]
  simp only [differential]
  rfl

lemma boundary_iff (n : ℕ) (w : Pair M (n+1)) :
    (∃ x, M.plusComplex.d ↑(n+1) ↑(n+2) x = pairEquiv M (n+1) w) ↔
    PlusBoundary (action M) (globalQ S).arch w := by
  rw [(pairEquiv M n).surjective.exists, Prod.exists]
  unfold PlusBoundary
  refine exists_congr fun f => exists_congr fun z => ?_
  rw [pair_d, (pairEquiv M (n+1)).injective.eq_iff, eq_comm, Prod.ext_iff,
    ContinuousMap.ext_iff, ContinuousMap.ext_iff]
  simp only [ContinuousMap.sub_apply, differential]
  rfl

lemma plus_exact (n : ℕ) (hn : Subsingleton (M.plusH ↑(n+2))) (w : Pair M (n+1))
    (hw : PlusCycle (action M) (globalQ S).arch w) :
    PlusBoundary (action M) (globalQ S).arch w :=
  (boundary_iff M n w).mp ((M.plusComplex.cls_eq_zero_iff' ↑(n+2) ↑(n+1) rfl _
    ((cycle_iff M _ w).mpr hw)).mp (Subsingleton.elim _ _))

end Plus


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
