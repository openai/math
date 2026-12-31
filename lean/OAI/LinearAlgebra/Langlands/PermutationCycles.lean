module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Presentations of permutations by cycles (including singleton cycles) -/

public section

namespace OAI.LinearAlgebra.Langlands
open Equiv Function
variable {ι : Type*}

/-- Complete cycle data (lengths `d` and representatives `x`) for `σ`. -/
structure PermCycles (σ : Perm ι) {J : Type*} (d : J → ℕ) (x : J → ι) : Prop where
  pos (j) : 0 < d j
  turn (j) : (σ ^ d j) (x j) = x j
  bijective : Bijective (fun p : Σ j, Fin (d j) ↦ (σ ^ p.2.val) (x p.1))

theorem exists_permCycles (σ : Perm ι) [Finite ι] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (x : Fin n → ι), PermCycles σ d x := by
  let s := Perm.SameCycle.setoid σ
  obtain ⟨n, e⟩ := Finite.exists_equiv_fin (Quotient s)
  obtain ⟨e⟩ := e
  let x j := (e.symm j).out
  have hx j : Quotient.mk s (x j) = e.symm j := Quotient.out_eq _
  have pos j : 0 < minimalPeriod σ (x j) := by
    apply IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    unfold IsPeriodicPt IsFixedPt
    rw [← Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  refine ⟨_, fun j ↦ minimalPeriod σ (x j), x, pos,
    fun j ↦ by rw [Perm.coe_pow, iterate_minimalPeriod], ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ h
    change (σ ^ k.val) (x j) = (σ ^ k'.val) (x j') at h
    have : σ.SameCycle (x j) (x j') := by simpa using h.sameCycle σ
    obtain rfl : j = j' := e.symm.injective ((hx j).symm.trans ((Quotient.sound this).trans (hx j')))
    rw [Perm.coe_pow, Perm.coe_pow] at h
    obtain rfl : k = k' :=
      Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod k.isLt k'.isLt).mp h)
    rfl
  · intro i
    let j := e (Quotient.mk s i)
    have : σ.SameCycle (x j) i := Quotient.exact ((hx j).trans (e.symm_apply_apply _))
    obtain ⟨k, h⟩ := this.exists_nat_pow_eq
    refine ⟨⟨j, ⟨k % _, Nat.mod_lt _ (pos j)⟩⟩, ?_⟩
    simpa only [Perm.coe_pow, iterate_mod_minimalPeriod_eq] using h

end OAI.LinearAlgebra.Langlands
