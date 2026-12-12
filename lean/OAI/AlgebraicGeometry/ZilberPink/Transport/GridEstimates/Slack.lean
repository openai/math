module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
Selecting slack.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

open Adapter Exterior Filter _root_.Topology

theorem fee_std :
    ∀ᵂ M, ∀ {N : ★ ℕ}, Standard N → Standard ☆(Adapter.Pool.fee N) := by
  have b : Budgeted Adapter.Pool.fee := by
    unfold Adapter.Pool.fee
    fun_prop
  eventually M =>
  intro N h
  exact ‡b N h

theorem speed_tiny :
    ∀ᵂ M, ∀ {N : ★ ℕ} {η : ★ ℝ}, Standard N → Tiny η →
      Tiny ☆(Adapter.Pool.fee N * η * √2) := by
  eventually M =>
  intro N η s t
  have f := ‡fee_std s
  convert (f.limited.mul_tiny t).mul_limited (Limited.ofNat 2).sqrt using 1
  transfer; rw [Nat.cast_ofNat]

private lemma slack {t A τ : ℝ} (t0 : 0 ≤ t) (a : 0 ≤ A) (h : t*A < τ) :
    ∃ d > 0, (t*A)^2 + 2*d + 2*((4*A + 4*d)*d) < τ^2 := by
  have c : Continuous (fun d => (t*A)^2 + 2*d + 2*((4*A + 4*d)*d)) := by fun_prop
  apply Filter.Eventually.exists (f := 𝓝[>] 0)
  apply Filter.Eventually.and self_mem_nhdsWithin
  apply (c.continuousWithinAt (x := 0)).tendsto.eventually (p := fun y => y < τ^2)
  apply gt_mem_nhds
  simpa using pow_lt_pow_left₀ h (mul_nonneg t0 a) (by decide : (2:ℕ) ≠ 0)

lemma quarter_st [M : Nonstandard.World] [Arith M] {δ : ★ ℝ} (hp : 0 < st δ) :
    0 < st (δ/4) := by
  rw [(limited_of_st_ne_zero hp.ne').st_div, st_ofNat]
  · positivity
  · intro h; simpa using h.st_zero

theorem rest :
    ∀ᵂ M, ∀ {N : ★ ℕ} {η A J T τ : ★ ℝ} {t : ★ unitInterval},
      Standard N → Tiny η → 0 ≤ A → Limited A →
      0 ≤ J → 0 ≤ T → 0 < ☆(t : ℝ) → Limited τ →
      st ☆(t : ℝ) * st A < st τ →
      ∃ δ : ★ ℝ, 0 < st δ ∧ ☆(Rest N η J T A δ t τ) := by
  eventually M =>
  intro N η A J T τ t std tiny a0 a j T0 t0 lt s
  obtain ⟨d,d0,h⟩ := slack (st_nonneg t0.le) (st_nonneg a0) s
  obtain ⟨δ,l,rfl⟩ := exists_st (M:=M) d
  refine ⟨δ,d0,?_⟩
  have ep := pos_of_st_pos d0
  have u := pos_of_st_pos ((mul_nonneg (st_nonneg t0.le) (st_nonneg a0)).trans_lt s)
  have v := ‡speed_tiny std tiny
  have speed := v.limited.lt_of_st_lt (limited_of_st_ne_zero (quarter_st d0).ne')
    (v.st_zero.trans_lt (quarter_st d0))

  have t1 := Limited.one.of_le t0.le (by transfer; exact t.2.2)
  have two := Limited.ofNat (M:=M) 2
  have four := Limited.ofNat (M:=M) 4
  have b := (four.mul a).add (four.mul l)
  have b' := ((t1.mul a).pow 2).add (two.mul l)
  have room := (b'.add (two.mul (b.mul l))).lt_of_st_lt (lt.pow 2) (by
    rw [b'.st_add (two.mul (b.mul l)), ((t1.mul a).pow 2).st_add (two.mul l),
      two.st_mul (b.mul l), b.st_mul l, (four.mul a).st_add (four.mul l),
      (t1.mul a).st_pow, t1.st_mul a, two.st_mul l, four.st_mul a, four.st_mul l, lt.st_pow,
      st_ofNat, st_ofNat]; exact h)
  transfer [room, ep, u, speed, j, T0, a0, t0]
  push_cast at *
  exact ⟨j, T0, a0, speed.le, ep, t0, room.le, u.le⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
