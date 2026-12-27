module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Splitting and silent primes
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII BSD.Common

open Polynomial in
lemma via_hensel (p : ℕ) [Fact p.Prime] (n b c : ℤ)
    (hd : c ∣ b^2 - n) (hlt : ‖(c : ℚ_[p])‖ < ‖2*(b : ℚ_[p])‖^2) : IsSquare (n : ℚ_[p]) := by
  have h : ‖(b : ℚ_[p])^2-n‖ < ‖2*(b : ℚ_[p])‖^2 := by
    apply lt_of_le_of_lt _ hlt
    obtain ⟨k,hk⟩ := hd
    replace hk : (b : ℚ_[p])^2-n = c*k := by exact_mod_cast hk
    rw [hk, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one k)
  let f : Polynomial ℤ_[p] := X^2 - C (n : ℤ_[p])
  have hf : ‖aeval (b : ℤ_[p]) f‖ < ‖aeval (b : ℤ_[p]) (derivative f)‖ ^ 2 := by
    have cn (z : ℤ_[p]) : ‖z‖ = ‖(z : ℚ_[p])‖ := rfl
    have ea : (aeval (b : ℤ_[p]) f : ℚ_[p]) = (b : ℚ_[p])^2 - n := by simp [f]
    have ed : (aeval (b : ℤ_[p]) (derivative f) : ℚ_[p]) = 2*(b : ℚ_[p]) := by
      simp [f]
      norm_num
    rwa [cn, cn, ea, ed]
  obtain ⟨z,hz,-⟩ := hensels_lemma hf
  have he : z^2 = n := by simpa [f, sub_eq_zero] using hz
  refine ⟨z, ?_⟩
  simpa [sq] using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) he.symm

lemma dyadic (n : ℤ) (h : n%8=1) : IsSquare (n : ℚ_[2]) := by
  apply via_hensel 2 n 1 8 (by omega)
  have norm : ‖(2 : ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  push_cast
  rw [mul_one, show (8 : ℚ_[2]) = 2^3 by norm_num, norm_pow, norm]
  norm_num

lemma odd_square (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : ¬p ∣ n)
    (h : IsSquare (n : ZMod p)) : IsSquare (n : ℚ_[p]) := by
  obtain ⟨a,ha⟩ := h
  have hb : (a.val : ZMod p)^2 = n := by rw [ha,ZMod.natCast_zmod_val,sq]
  have hu : ¬p ∣ a.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← hb, sq, mul_self_eq_zero] at hn
    exact (ZMod.natCast_eq_zero_iff ..).not.mp hn
  rw [← Int.cast_natCast]
  apply via_hensel p n a.val p
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hb
  · have h2 : ‖(2 : ℚ_[p])‖ = 1 := by
      simpa using Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp)
    have h1 : ‖(a.val : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hu)
    rw [Int.cast_natCast, Int.cast_natCast, norm_mul, h1, mul_one,h2,one_pow]
    exact Padic.norm_p_lt_one

local instance special_prime : Fact (Nat.Prime 2297) := ⟨prime_2297⟩

lemma special_square (p : Nat.Primes) (hp : p ∈ spots) : IsSquare (p.val : ℚ_[2297]) := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  have ne : p.val ≠ 2297 := by
    intro e
    apply Special.reducible
    rw [← e]
    exact hp.2
  apply odd_square _ _ (by decide)
    ((Nat.prime_dvd_prime_iff_eq prime_2297 p.prop).not.mpr ne.symm)
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide) (ne_two p hp)]
  simpa using square_discr ne hp.2

lemma silent {K : Type} [Field K] [CharZero K] [Algebra ℚ K] (σ : GalAbs K)
    (hσ : orderOf (perm _ σ) = 5) (x : J.pts K) (hx : (2 : ℕ) • x = 0) :
    x = 0 := by
  classical
  let i := algebraMap K (AlgebraicClosure K)
  let g := i.comp (algebraMap ℚ K)
  let y : ntors (J.pt g) 2 := ntors.map 2 (J.map i rfl) ⟨x,hx⟩
  let s := J.descent.sign g y
  obtain ⟨hc,hs⟩ := five_cycle hσ
  have mv b : perm _ σ b ≠ b := Equiv.Perm.mem_support.mp (by rw [hs]; exact Finset.mem_univ _)
  have he b c : s c = s b := by
    obtain ⟨n,h⟩ := hc.sameCycle (mv b) (mv c)
    rw [← map_zpow] at h
    rw [← h]
    let τ := (σ^n).toRingEquiv.toRingHom
    have ht : τ.comp g = g := Subsingleton.elim _ _
    have hy : ntors.map 2 (J.map τ ht) y = y :=
      Subtype.ext (J.map_map_eq (RingHom.ext fun a => (σ^n).commutes a) x)
    have := J.descent.sign_map τ ht y b
    rw [hy] at this
    exact this
  apply J.toGS.map_injective_ff (ff_field i) rfl
  rw [map_zero]
  suffices y = 0 from congrArg Subtype.val this
  apply J.descent.sign_injective g
  rw [map_zero]
  funext b
  have sum : ∑ c, s c = 0 := (J.descent.sign_image g _).mp ⟨y,rfl⟩
  rw [Fintype.sum_congr _ (fun _ => s b) (he b)] at sum
  simpa [Branch.card, show (5 : ZMod 2) = 1 by decide] using sum

lemma silent_two : ∀ x : J.pts ℚ_[2], (2 : ℕ) • x = 0 → x = 0 :=
  silent _ ((order_local (by decide : 2 ≠ 2297)).mpr mod_two)

lemma access {F : Type} [Field F] [NumberField F] [Places F] [Algebra ℚ F] (h : InTower F) :
    Room J F where
  arch v := by
    cases v
    exact ⟨(tower.val.toRingHom.comp h.some).toRatAlgHom⟩
  doors v := by
    by_cases h2 : v.p.val = 2
    · left
      obtain rfl : v = ratPlace two := Subtype.ext h2
      obtain ⟨i⟩ := split h ℚ_[2] (fun p hp => by
        simpa using dyadic p.val (by have := hp.1; omega))
      exact ⟨i.toRatAlgHom⟩
    by_cases he : v.p.val = 2297
    · left
      obtain rfl : v = ratPlace special := Subtype.ext he
      obtain ⟨i⟩ := split h ℚ_[2297] special_square
      exact ⟨i.toRatAlgHom⟩
    right
    refine ⟨J.goodAt v h2 he, h2, ?_⟩
    by_cases hp : v.p ∈ spots
    · left
      have : Fact v.p.val.Prime := ⟨v.p.prop⟩
      apply silent (localFrob _)
      exact (order_local he).mpr hp.2
    · exact Or.inr (unram h v.p hp h2)

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
