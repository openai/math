module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# Dyadic degree
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

private theorem descend_neg (d : ℕ) [NeZero d] (τ : GalAbs ℚ) (n : ℕ)
    (h : ∀ P : refE.pts Qa, n • P = 0 → τ^2 • P = -P)
    (P : (E d).pts Qa) (hP : n • P = 0) :
    τ^2 • P = -P := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (d:Qa) (show 0 < 2 by decide)
  have ut : τ u ^ 2 = u ^ 2 := by rw [← map_pow, hu, map_natCast]
  have ut' : (τ^2).toAlgHom u = u := by
    rw [sq]
    change τ (τ u) = u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ut with e|e
    · rw [e, e]
    rw [e, map_neg, e, neg_neg]
  have eq : u^4 * (↑(1:ℕ):Qa)^2 = d^2 := by rw [show 4=2*2 from rfl, pow_mul, hu]; simp
  obtain ⟨P, rfl⟩ := (twist 1 d u eq).surjective P
  rw [← map_nsmul] at hP
  have neg := h P ((twist 1 d u eq).injective (by rw [hP, map_zero]))
  rw [GS.smul_pts] at *
  rw [map_twist, neg, map_neg]
  simp [ut']

theorem degree_at_two (d : ℕ) [NeZero d] : (E d).degree evenPrime = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Primes, p.val ≠ 2 := ⟨⟨3, by decide⟩, by decide⟩
  obtain ⟨τ, hτ, hg, hb⟩ := negative_cycle p hp
  have neg (n : ℕ) (P : refE.pts Qa) (hP : p.val^n • P = 0) : τ^2 • P = -P := by
    have ne := pow_ne_zero n p.prop.ne_zero
    obtain ⟨u, rfl⟩ := (tor_range ne P).mpr hP
    rw [gal_tor ne, skew_pos hg, ← gRed_beta, hb]
    simp
  have t (x : (E d).Tp p) : (E d).ρT p (τ^2) x = -x := by
    apply Tate.ext
    intro n
    rw [GS.ρT_apply_apply, Tate.neg_apply]
    exact descend_neg d τ _ (neg n) _ (x.pow_smul n)
  have v (x : (E d).Vp p) : (E d).ρV p (τ^2) x = -x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a x => rw [GS.ρV_tmul, t, TensorProduct.tmul_neg]
    | add x y h k => rw [map_add, h, k, neg_add]
  have bot : inertiaSpace ((E d).ρV p) (ratPlace evenPrime).inertia = ⊥ := by
    refine bot_unique fun x h => ?_
    have hx := (mem_inertiaSpace ..).mp h _ ((ratPlace evenPrime).inertia.pow_mem hτ 2)
    rw [v] at hx
    have hx2 : (2:ℚ_[p]) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hx
    exact (smul_eq_zero.mp hx2).resolve_left two_ne_zero
  rw [(E d).degree_eq_finrank (show p ≠ evenPrime by rintro rfl; exact hp rfl), bot, finrank_bot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
