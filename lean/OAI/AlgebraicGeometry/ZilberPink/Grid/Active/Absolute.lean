module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.Volume
import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.Upper
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Absolute hot block test.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open Arena CuspComparison Theta StateSpace Filter
open scoped Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

variable (e : Engine)
abbrev mux (j : ℕ) (x : ComplexState e.arena .unit Unit) :=
  StateSpace.act (Matrix.diagonal (fun _ => tick (j:ℤ))) x

def charge (j : ℕ) (K : Region) (a : e.arena (Labels (K.all Duo))) : ℝ :=
  displacement id a ((mux e j (activation e)).restrict (K.all Duo)) +
    displacement id a ((mux e j (activation e).conj).restrict (K.all Duo)) +
    displacement id a (zeroStep e (K.all Duo))

private lemma shifted (j : ℕ) (B : DigitBand Duo) (x : ComplexState e.arena .unit Unit)
    (τ : ℂ) (D : ℝ)
    (q : (glass e).Quiet 1 (x.restrict B) (pod τ) 2 D) :
    (glass e).Quiet 1 ((mux e j x).restrict (later B j))
      (pod τ ∘ (slide B j).symm) 2 D := by
  intro Q _ w sw hw
  rw [mux, restrict_ticks (fun _ => (j:ℤ)), (law e).toneRun]
  convert q Q w sw hw using 3
  simp [slide, Function.comp_def]

/-- Absolute hot-block test for negative bands C.
The error term depends on shear displacements to the shifted activations and to the
literal step, all on some arbitrarily large band K. -/
theorem absolute :
    ∃ P : ℕ, ∀ (e : Engine) (j : ℕ) (β : ℝ) (_ : 0 ≤ β)
      (_ : j * Real.log 2 ≤ 2 * e.k^β)
      (C : Region) (_ : C.hi ≤ 0)
      (_ : (-(C.lo:ℝ) + C.len) * Real.log 2 ≤ (1 - β) * Real.log e.k),
      ∀ N₀, ∃ K : Region, radial N₀ ≤ K.all Duo ∧ ∃ h : C.all Duo ≤ K.all Duo,
      ∀ a : e.arena (Labels (K.all Duo)), Lower 0 a →
        width (Labels (C.all Duo)) - e.arena.length (DigitBand.crop h a) ≤
          √(Real.log e.k) * (P + 8 * charge e j K a) := by
  obtain ⟨_,b,hb⟩ := intensity
  obtain ⟨P,hP⟩ := exists_nat_ge (4 * (4*b 2 + 16 + 3*fuzz + 16 + 10 + 320))
  refine ⟨P,?_⟩
  intro e j β hβ v C hi cl N₀
  let m := (-C.lo).toNat
  have hc : C.lo = -(m:ℤ) := by have := C.le; unfold m; omega
  have mt : (m:ℝ) = -(C.lo:ℝ) := by rw [hc]; push_cast; ring
  let M : ℝ := ((Digit.val ^ m:ℕ):ℝ)
  let N : ℝ := ((Digit.val ^ C.len:ℕ):ℝ)

  have b2 : (Digit.val:ℝ) = 2 := by norm_num [show Digit.val = 2 from rfl]
  have m1 : 1 ≤ M := by unfold M; rw [Nat.cast_pow,b2]; exact one_le_pow₀ (by norm_num)
  have n1 : 1 ≤ N := by unfold N; rw [Nat.cast_pow,b2]; exact one_le_pow₀ (by norm_num)
  have m0 := zero_lt_one.trans_le m1
  have n0 := zero_lt_one.trans_le n1
  have k0 : 0 < e.k := zero_lt_one.trans_le e.fuel.k_one
  have p1 : 1 ≤ e.k^β := Real.one_le_rpow e.fuel.k_one hβ
  have room : M * N * e.k^β ≤ e.k := by
    rw [← Real.log_le_log_iff (by positivity) k0,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul m0.ne' n0.ne', Real.log_rpow k0]
    simp only [M,N,Nat.cast_pow,b2,Real.log_pow,mt]
    linarith only [cl]
  have mk := (le_mul_of_one_le_right (by positivity : 0 ≤ M * N) p1).trans room
  have last : 64 * (M * N / e.k) * (3 - Real.log (sVol j)) ≤ 320 := by
    rw [sVol,tick_nat,b2,Real.log_inv,Real.log_pow,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ k0]
    linarith only [room,mk,mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ M*N)]
  obtain ⟨r,⟨plus,neg⟩,hr⟩ := (((hb e).2.2 2).and (eventually_ge_atTop (j+m+N₀))).exists
  let K := (Region.radius r).shift (j:ℤ)
  let B := radial r (ι := Duo)

  have loK : K.lo = -(r:ℤ) + j := rfl
  have hiK : K.hi = r + (j:ℤ) := rfl
  have h : C.all Duo ≤ K.all Duo :=
    fun _ => ⟨show K.lo ≤ C.lo by omega,show C.hi ≤ K.hi by omega⟩
  have hL : Straddles (later B j) :=
    fun _ => ⟨show K.lo ≤ -(0:ℕ) by omega, show 0 ≤ K.hi by omega⟩
  have nK : radial N₀ ≤ K.all Duo :=
    fun _ => ⟨show K.lo ≤ -(N₀:ℤ) by omega, show (N₀:ℤ) ≤ K.hi by omega⟩
  refine ⟨K,nK,h,fun a ha => ?_⟩
  have q := sounding e (Straddles.radial' (Nat.zero_le r)) hL ha
    (caps_restrict ..).lower (caps_restrict ..).lower
    (shifted e j B (activation e) Complex.I (b 2) plus)
    (shifted e j B (activation e).conj (-Complex.I) (b 2) neg)
  have nle : Real.log N ≤ Real.log e.k := Real.log_le_log n0
    ((le_mul_of_one_le_left n0.le m1).trans mk)
  have cz : 0 ≤ charge e j K a := by unfold charge Arena.displacement; positivity
  apply (hot h hc e hi ha sv_pos sv_le q mk).trans
  rw [show Fintype.card Duo = 2 by simp [Duo],Nat.cast_ofNat,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt nle) (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have calc1 (b f d p x y z : ℝ) (hp : 4 * (4*b + 16 + 3*f + 16 + 10 + 320) ≤ p)
      (hd : d ≤ 320) :
      2 * (2 * ((2*b+2*x+f)+(2*b+2*y+f)+(2*8+2*z+f)+16+10+d)) ≤ p + 8*(x+y+z) := by
    linarith only [hp,hd]
  exact calc1 _ _ _ _ _ _ _ hP last

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
