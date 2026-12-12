module

import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Measurement

/-!
# Two-level flag
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Availability Matrix
variable [M : World] [Arith M]

abbrev Spot (I : Type) := Submodule (★ ℂ) (I → ★ ℂ)
variable {L n : ℕ} {I J : Type}

def binary (L n : ℕ) (S : Spot I) : ModuleFlag (★ ℂ) I :=
  fun j => if j ≤ L then ⊤ else if j ≤ (L:ℤ)+n then S else ⊥

theorem fp (L n : ℕ) (S : Spot I) : Peak L n (binary L n S) := by
  unfold binary
  refine ⟨⟨fun i j h => ?_, ite_eq_left (by omega), ?_⟩, ite_eq_left le_rfl⟩
  · split_ifs <;> first | exact le_top | exact bot_le | rfl | omega
  · exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))

open OAI.NumberTheory.PadicHodge in
theorem ht_binary [Fintype I] (L n : ℕ) (S : Spot I) :
    ht (binary L n S) = L * (Fintype.card I : ℤ) + n * Module.finrank (★ ℂ) S := by
  have a := fp L n S
  rw [ht, a.fits.finite.formula a.full a.fits.hi (by omega), hdim_top, Module.finrank_fintype_fun_eq_card]
  congr 1
  rw [Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Icc_eq_sum_Ico_add _ (by omega), a.fits.hi, inf_bot_eq, hdim_bot,add_zero]
  have card : (Finset.Ico (L : ℤ) (L+n)).card = n := by simp
  push_cast
  rw [Finset.sum_congr rfl (g := fun _ => hdim S) ?_, Finset.sum_const,card,nsmul_eq_mul]
  · rfl
  intro i hi
  rw [Finset.mem_Ico] at hi
  rw [top_inf_eq,binary,ite_eq_right (by omega),ite_eq_left (by omega)]

variable [Fintype I] {S : Spot I} {T : Spot J} {f : Matrix J I (★ ℂ)}

theorem binary_out {F : ModuleFlag (★ ℂ) J} (g : Peak L n F) (h : ∀ x ∈ S, f *ᵥ x ∈ F (L+n)) :
    Maps (binary L n S) F f := by
  intro i x hx
  rw [binary] at hx
  split_ifs at hx with a b
  · exact g.fits.anti a (by rw [g.full]; trivial)
  · exact g.fits.anti b (h _ hx)
  · rw [show x = 0 from hx,mulVec_zero]; exact (F i).zero_mem

theorem binary_in {F : ModuleFlag (★ ℂ) I} (g : Peak L n F) (h : ∀ x ∈ F (L+1), f *ᵥ x ∈ T) :
    Maps F (binary L n T) f := by
  intro i x hx
  rw [binary]
  split_ifs with a b
  · trivial
  · exact h _ (g.fits.anti (by omega) hx)
  · rw [g.fits.bot (by omega)] at hx
    rw [show x = 0 from hx,mulVec_zero]
    exact Submodule.zero_mem _

theorem binary_maps (h : ∀ x ∈ S, f *ᵥ x ∈ T) :
    Maps (binary L n S) (binary L n T) f := by
  apply binary_out (fp ..)
  intro x hx
  rw [binary]
  split_ifs
  · trivial
  · exact h _ hx
  · omega

omit [Fintype I] in
theorem jump_fits {i : ℤ} (h : |i| ≤ L) : Fits L (ModuleFlag.jump i : ModuleFlag (★ ℂ) I) :=
  ⟨(ModuleFlag.jump_good i).1,
    by rw [ModuleFlag.jump, ite_eq_left (by rw [abs_le] at h; omega)],
    by rw [ModuleFlag.jump, ite_eq_right (by rw [abs_le] at h; omega)]⟩

theorem jump_out {F : ModuleFlag (★ ℂ) J} (g : Fits L F) : Maps (ModuleFlag.jump (-L)) F f := by
  intro i x hx
  rw [ModuleFlag.jump] at hx
  split at hx
  next h => exact g.anti h (by rw [g.lo]; trivial)
  rw [show x = 0 from hx,mulVec_zero]; exact (F i).zero_mem

theorem jump_in {F : ModuleFlag (★ ℂ) I} (g : Fits L F) : Maps F (ModuleFlag.jump L) f := by
  intro i x hx
  rw [ModuleFlag.jump]
  split
  · trivial
  · rw [g.bot (by omega)] at hx
    rw [show x = 0 from hx,mulVec_zero]
    exact Submodule.zero_mem _

theorem jump_maps {d} : Maps (ModuleFlag.jump d) (ModuleFlag.jump d) f := by
  intro i x hx
  rw [ModuleFlag.jump] at *
  split
  · trivial
  · rw [ite_eq_right (by assumption)] at hx
    rw [show x = 0 from hx,mulVec_zero]
    exact Submodule.zero_mem _

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
