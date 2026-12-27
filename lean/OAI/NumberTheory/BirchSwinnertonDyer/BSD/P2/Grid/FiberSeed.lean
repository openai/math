module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon

/-!
## Coordinates and Hilbert polynomial, for use on a special fibre
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

noncomputable section

local notation "𝕂" => AlgebraicClosure ℚ

open PowerSeries

variable (P : Pencil)

def assemble (n : ℕ) : (P.HMon n → 𝕂) →ₗ[𝕂] P.USec :=
  P.uEquiv.symm.toLinearMap.comp (P.inflate n)

def row (n : ℕ) : P.USec →ₗ[𝕂] (P.HMon n → 𝕂) :=
  LinearMap.pi (fun i ↦ (Finsupp.lapply i.val).comp P.uEquiv.toLinearMap)

lemma row_apply (n : ℕ) (s : P.USec) (i : P.HMon n) : row P n s i = s.uni i.val := rfl

variable {P} {n m : ℕ} {s t : P.USec}

lemma uni_assemble (a : P.HMon n → 𝕂) : (assemble P n a).uni = P.inflate n a :=
  P.uEquiv.apply_symm_apply _

lemma row_assemble (a : P.HMon n → 𝕂) : row P n (assemble P n a) = a := by
  ext; rw [row_apply, uni_assemble, P.inflate_hMon]

lemma pure_assemble (a : P.HMon n → 𝕂) : (assemble P n a).Pure (fun _ ↦ n) := by
  rw [← Sec.pure_uni_iff, uni_assemble]; exact P.pure_inflate _ _

lemma assemble_row (hs : s.Pure (fun _ ↦ n)) : assemble P n (row P n s) = s := by
  apply Sec.uni_injective
  rw [uni_assemble]
  exact P.inflate_of_pure n ((s.pure_uni_iff _).mpr hs)

lemma assemble_eq_sum (a : P.HMon n → 𝕂) :
    assemble P n a = ∑ i, a i • P.uMon i.val := by
  apply Sec.uni_injective
  simp [uni_assemble, Pencil.inflate, Finsupp.smul_single]

lemma uMon_pure (i : P.HMon n) : (P.uMon i.val).Pure (fun _ ↦ n) := by
  simpa only [i.property] using P.pure_uMon i.val

lemma pure_mul (hs : s.Pure (fun _ ↦ n)) (ht : t.Pure (fun _ ↦ m)) :
    (s*t).Pure (fun _ ↦ n+m) := hs.mul ht

lemma pure_pow (hs : s.Pure (fun _ ↦ n)) (k : ℕ) : (s^k).Pure (fun _ ↦ k*n) := hs.pow k

variable (P)

def seedBase := ∑ g, P.start g
def seedGenus := seedBase P + 1 - P.deg

lemma hilbert (h : seedBase P ≤ n) :
    Fintype.card (P.HMon n) + seedGenus P = n*P.deg + 1 := by
  classical
  have hh : Fintype.card (P.HMon n) + seedBase P = n*P.deg + P.deg := by
    rw [P.card_hMon, seedBase, ← Finset.sum_add_distrib]
    trans ∑ _ : P.Gen, (n+1)
    · apply Finset.sum_congr rfl; intro g hg
      have hs : P.start g ≤ seedBase P :=
        Finset.single_le_sum (f := P.start) (fun _ _ ↦ Nat.zero_le _) hg
      exact Nat.sub_add_cancel (by omega)
    · rw [← Nat.succ_mul, Nat.mul_comm]
      simp [PencilData.deg]
  have hd : P.deg ≤ seedBase P + 1 := by
    have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ 1)
      (g := fun g ↦ P.start g + (if g = P.unit then 1 else 0)) (by
        intro g _
        split
        · omega
        · rename_i h
          have : P.start g ≠ 0 := mt (P.good.start_eq_zero g).mp h
          omega)
    simpa [PencilData.deg, seedBase, Finset.sum_add_distrib] using this
  unfold seedGenus; omega

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
