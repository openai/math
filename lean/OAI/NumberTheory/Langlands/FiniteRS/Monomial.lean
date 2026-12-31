module

public import OAI.NumberTheory.Langlands.MerRegular
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Monomial criterion for rational meromorphic functions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Polynomial IntermediateField

private theorem specialize_eq (s : ℂ) {f Q : Mer} (hf : f ∈ Mer.Reg s) (hQ : Q ∈ Mer.Reg s)
    {p q : ℂ[X]} (h : f * aeval Q q = aeval Q p) :
    f s * q.eval (Q s) = p.eval (Q s) := by
  let a : Mer.Reg s := ⟨f, hf⟩
  let b : Mer.Reg s := ⟨Q, hQ⟩
  have h' : a * aeval b q = aeval b p := by
    apply Subtype.ext
    change (Mer.Reg s).val (a * aeval b q) = (Mer.Reg s).val (aeval b p)
    rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply]
    exact h
  replace h' := congrArg (Mer.eval s) h'
  rw [map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply] at h'
  exact h'

private theorem pure_pow (p : ℂ[X]) (h : ∀ a : ℂ, p.IsRoot a → a = 0) :
    ∃ c : ℂ, ∃ m : ℕ, p = C c * X ^ m := by
  have hm : p.roots.map (fun x => X - C x) = p.roots.map (fun _ => X) :=
    Multiset.map_congr rfl fun x hx => by
      rw [h x (isRoot_of_mem_roots hx), map_zero, sub_zero]
  have := (IsAlgClosed.splits p).eq_prod_roots
  rw [hm, Multiset.map_const', Multiset.prod_replicate] at this
  exact ⟨_, _, this⟩

private theorem reduced {f Q : Mer} (hf : f ≠ 0) (h : f ∈ ℂ⟮Q⟯) :
    ∃ p q : ℂ[X], aeval Q q ≠ 0 ∧ f * aeval Q q = aeval Q p ∧
      ∀ a, p.IsRoot a → ¬q.IsRoot a := by
  let S : Set ℂ[X] := {q | aeval Q q ≠ 0 ∧ ∃ p : ℂ[X], f * aeval Q q = aeval Q p}
  have hS : S.Nonempty := by
    obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff ℂ f).mp h
    have hn : aeval Q q ≠ 0 := fun h => hf (by rw [e, h, div_zero])
    exact ⟨q, hn, p, (eq_div_iff hn).mp e⟩
  obtain ⟨q, ⟨hn, p, e⟩, hm⟩ := (measure Polynomial.natDegree).wf.has_min S hS
  refine ⟨p, q, hn, e, fun a hp hq => ?_⟩
  have hq0 : q ≠ 0 := fun h => hn (by rw [h, map_zero])
  obtain ⟨p', rfl⟩ := dvd_iff_isRoot.mpr hp
  obtain ⟨q', rfl⟩ := dvd_iff_isRoot.mpr hq
  rw [map_mul, map_mul, mul_left_comm] at e
  rw [map_mul, mul_ne_zero_iff] at hn
  apply hm q' ⟨hn.2, p', mul_left_cancel₀ hn.1 e⟩
  change q'.natDegree < ((X - C a) * q').natDegree
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hq0
  rw [natDegree_mul h₁ h₂, natDegree_X_sub_C]
  omega

private theorem monomial {f Q : Mer}
    (hf : ∀ s, f s ≠ 0) (hQ : ∀ s, Q s ≠ 0)
    (hs : ∀ a : ℂ, a ≠ 0 → ∃ s, Q s = a) (h : f ∈ ℂ⟮Q⟯) :
    ∃ c : ℂ, ∃ d : ℤ, f = Mer.const c * Q ^ d := by
  have hf0 : f ≠ 0 := fun h => hf 0 (by rw [h]; rfl)
  have hQ0 : Q ≠ 0 := fun h => hQ 0 (by rw [h]; rfl)
  obtain ⟨p, q, hn, e, hr⟩ := reduced hf0 h
  have hh (a : ℂ) (ha : a ≠ 0) : ¬p.IsRoot a ∧ ¬q.IsRoot a := by
    obtain ⟨s, rfl⟩ := hs a ha
    have ee := specialize_eq s (Mer.mem_Reg_of_ne_zero (hf s))
      (Mer.mem_Reg_of_ne_zero (hQ s)) e
    have iff' : p.IsRoot (Q s) ↔ q.IsRoot (Q s) := by
      rw [IsRoot, IsRoot, ← ee, mul_eq_zero, or_iff_right (hf s)]
    exact ⟨fun hp => hr _ hp (iff'.mp hp), fun hq => hr _ (iff'.mpr hq) hq⟩
  obtain ⟨c, k, rfl⟩ := pure_pow p fun a hp => not_ne_iff.mp fun ha => (hh a ha).1 hp
  obtain ⟨b, j, rfl⟩ := pure_pow q fun a hq => not_ne_iff.mp fun ha => (hh a ha).2 hq
  refine ⟨c / b, (k : ℤ) - j, ?_⟩
  rw [(eq_div_iff hn).mpr e, map_div₀, zpow_sub₀ hQ0, zpow_natCast, zpow_natCast,
    div_mul_div_comm]
  simp only [map_mul, aeval_C, map_pow, aeval_X]
  rfl

/-- A rational function of a surjective nonvanishing generator with trivial divisor
is a monomial. -/
theorem exists_monomial (Q f : MerUnits)
    (hf : ∀ s, f.ord s = 0) (hQ : ∀ s, Q s ≠ 0)
    (hs : ∀ a : ℂ, a ≠ 0 → ∃ s, Q s = a) (h : f.val ∈ ℂ⟮Q.val⟯) :
    ∃ d : ℤ, ∃ c : ℂˣ, f = MerUnits.const c * Q ^ d := by
  obtain ⟨c, d, e⟩ := monomial (f := f.val) (Q := Q.val)
    (fun s => (f.ord_eq_zero_iff s).mp (hf s)) hQ hs h
  have hc : c ≠ 0 := fun h => f.val_ne_zero (by rw [e, h, map_zero, zero_mul])
  refine ⟨d, Units.mk0 c hc, MerUnits.val_injective ?_⟩
  rw [map_mul, map_zpow, MerUnits.val_const]
  exact e

end OAI.NumberTheory.Langlands.FiniteRS
