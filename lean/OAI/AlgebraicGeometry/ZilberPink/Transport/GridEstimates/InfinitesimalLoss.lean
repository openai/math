module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
Infinitesimal tint loss.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

open Adapter Exterior

private lemma ideal : Budgeted (fun p : ℕ × ℕ ↦ AnnularComparison.idealConst p.1 p.2) := by
  unfold AnnularComparison.idealConst
  fun_prop (disch := positivity)

private theorem low_loss :
    ∀ᵂ M, ∀ {n : Ix} {R : ★ Region} {D P : ★ ℕ} {B : ★ BlaschkeData} {J k η : ★ ℝ},
      Standard n.card → Standard D → Standard P →
      Limited (☆B.dark / k) → Huge k → Tiny η → Limited J →
      Tiny ☆(TensorBand.tintLoss ⟨n,R⟩ B D P k η J) := by
  eventually M =>
  intro n R D P B J k η std sd sp db hk tiny j
  have sr : Standard ☆(TensorBand.rank ⟨n,R⟩) := by
    convert std.mul (standard_ofNat 2)
    transfer
    simp [TensorBand.rank, AllReal, Nat.card_eq_fintype_card]
  have c := ‡(Budgeted.binary ideal) _ _ sr sp
  have c' := (SafeBill.limited c).div_huge hk.log.sqrt
  convert (j.mul_tiny c').add
    (((Limited.ofNat 8).mul (sd.limited.add .one)).mul_tiny (tiny.mul_limited db)) using 1
  transfer
  unfold TensorBand.tintLoss AnnularComparison.idealFrac
  push_cast
  ring

private lemma view_result [M : World] [Arith M]
    {v δ loss r : ★ ℝ} (vp : 0 ≤ v) (vl : Limited v)
    (low : Tiny loss) (tiny : Tiny r) (pos : 0 < st δ) :
    ∀ y : ★ ℝ, 0 ≤ y →
      sSqrt 2 * v ≤ sSqrt (((1 - r)^2)⁻¹ * y) + loss →
      2*v^2 ≤ y + δ := by
  intro y yp low'
  by_contra! h
  have d := pos_of_st_pos pos
  have yl := ((Limited.ofNat 2).mul (vl.pow 2)).of_le yp (by linarith)
  have dl := limited_of_st_ne_zero pos.ne'
  let a := ((1 - r)^2)⁻¹
  have a1 : st a = 1 := by
    rw [st_inv, (Limited.one.sub tiny.limited).st_pow, Limited.one.st_sub tiny.limited,
        tiny.st_zero, st_one]
    norm_num
  have al := limited_of_st_ne_zero (show st a ≠ 0 by simp [a1])
  have t := Limited.ofNat (M:=M) 2
  have p := (t.sqrt.mul vl).st_mono (((al.mul yl).sqrt).add low.limited) low'
  rw [t.sqrt.st_mul vl, t.st_sqrt, st_ofNat, (al.mul yl).sqrt.st_add low.limited,
      low.st_zero, add_zero, (al.mul yl).st_sqrt, al.st_mul yl, a1, one_mul] at p
  have sq := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (st_nonneg vp)) p 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (st_nonneg yp)] at sq
  have q := (yl.add dl).st_mono (t.mul (vl.pow 2)) h.le
  rw [yl.st_add dl, t.st_mul (vl.pow 2), st_ofNat, vl.st_pow] at q
  linarith

theorem sight :
    ∀ᵂ M, ∀ {n : Ix} {R : ★ Region} {k η J T δ : ★ ℝ} {w : horn n R},
      Standard n.card → Huge k → Tiny η → Limited J → Limited T →
      Limited (bellVol n R k J T) → 0 < st δ →
      BoundedSlices w k → ☆(Sight ⟨n,R⟩ (k := k) η J T w δ) := by
  eventually M =>
  intro n R k η J T δ w std hk tiny j t vl pos shines
  have vp : 0 ≤ bellVol n R k J T := by transfer; exact Real.sqrt_nonneg _
  let proved (x : ★ Circle) :=
    ☆(∃ (B : BlaschkeData) (D P : ℕ), Nonempty (TensorBand.SliceFrame w B x D P) ∧
      ∀ y : ℝ, 0 ≤ y →
      √2 * Adapter.volume ⟨n,R⟩ J T k ≤ √(inflation B.cp * y) +
        TensorBand.tintLoss ⟨n,R⟩ B D P k η (J+T) →
      2*(Adapter.volume ⟨n,R⟩ J T k)^2 ≤ y + δ)
  have ok (x : ★ Circle) : proved x := by
    obtain ⟨B,D,P,sd,sp,cp,db,tint⟩ := shines x
    have low := ‡low_loss (R:=R) std sd sp db hk tiny (j.add t)
    have q := view_result vp vl low cp pos
    unfold proved
    transfer [q,tint]
    exact ⟨_,_,_,tint,q⟩
  unfold proved at ok
  transfer [ok]
  exact ok

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
