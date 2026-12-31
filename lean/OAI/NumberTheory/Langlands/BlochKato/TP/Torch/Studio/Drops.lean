module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Finite and infinite drops for ink

`single` and `shift` proofs are from `../../../../Tensor/HeightProof/Units`.
Here we need sign control on the finite places, and work with Pin width
rather than stages. The strategy is very similar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Langlands

open _root_.NumberField
open scoped Classical

open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

lemma drop_finite (v : FinPlace K) :
    ∃ x : K, x ≠ 0 ∧ v.toPlace.abv x < 1 ∧
      ∀ w : FinPlace K, w ≠ v → w.toPlace.abv x = 1 := by
  let I : (Ideal (𝓞 K))⁰ := ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩
  let n := Fintype.card (ClassGroup (𝓞 K))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hp : (v.asIdeal ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (I^n).2).mp
    change ClassGroup.mk0 (I^n) = _
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨⟨x,hx⟩⟩ := hp
  change v.asIdeal^n = Ideal.span {x} at hx
  have ne : x ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hx
    exact pow_ne_zero n v.ne_bot hx
  have iff (w : FinPlace K) : w.toPlace.abv x < 1 ↔ v.asIdeal ≤ w.asIdeal := by
    rw [w.abv_int_lt_one_iff, ← Ideal.span_singleton_le_iff_mem, ← hx,
      Ideal.IsPrime.pow_le_iff hn]
  refine ⟨x,RingOfIntegers.coe_ne_zero_iff.mpr ne,(iff v).mpr le_rfl,
    fun w h => (w.abv_int_le_one x).eq_or_lt.resolve_right fun lt =>
      h (IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isMaximal.ne_top ((iff w).mp lt)).symm)⟩

lemma drop_infinite (v : InfinitePlace K) :
    ∃ x : K, x ≠ 0 ∧
      (∀ w : FinPlace K, Real.log (w.toPlace.abv x) = 0) ∧
      ∀ w : InfinitePlace K, w ≠ v → Real.log (w.toPlace.abv x) ≤ -1 := by
  obtain ⟨u,h⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let x := algebraMap (𝓞 K) K u
  have hx : x ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
  have finite (w : FinPlace K) : w.toPlace.abv x = 1 := by
    apply (w.abv_int_le_one u).eq_or_lt.resolve_right
    intro h
    exact (w.isMaximal.ne_top)
      (w.asIdeal.eq_top_of_isUnit_mem ((w.abv_int_lt_one_iff _).mp h) u.isUnit)
  obtain ⟨n,hn⟩ := exists_nat_ge ((Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace K => -1 / Real.log (w.toPlace.abv x)))
  refine ⟨x^n,pow_ne_zero _ hx, fun w => by simp [finite],fun w hw => ?_⟩
  rw [map_pow,Real.log_pow]
  apply ((div_le_iff_of_neg (show Real.log (w.toPlace.abv x) < 0 from h w hw))).mp
  exact le_trans (Finset.le_sup' (f := fun w : InfinitePlace K => -1 / Real.log (w.toPlace.abv x))
    (Finset.mem_univ _)) hn



end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
