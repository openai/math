module

public import OAI.ArithmeticGeometry.Langlands.LAND.RecoveredGap
public import OAI.ArithmeticGeometry.Langlands.LAND.RecoveredCall
public import OAI.NumberTheory.Langlands.Charts.Volume.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.ExistAPI
import OAI.NumberTheory.Langlands.LMSStable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic

/-! # Gaussian upper bridge for a shop -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


open ArithmeticIntersections.Sep

lemma gentle : Coupon.Gentle normalCall := by
  intro a b c ha _ hc hab t
  have z := abs_normalCall_sub_le (b+c) b t
  rw [add_sub_cancel_left, abs_of_nonneg hc, abs_le] at z
  exact (normalCall_mono ha hab t).trans (by linarith)

variable [Fork.Kit] [Charts.Volume.SharpAPI.{0}]

private lemma sharp {C : Ac.{0}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
    (hb : V.W.Bounded) (r : V.Realization) : r.Sharp := by
  obtain ⟨r',hr⟩ := Charts.Volume.SharpAPI.sharp V hb
  intro A x y e h₁ h₂ ε hε
  filter_upwards [hr x y e h₁ h₂ ε hε] with k hk
  intro t
  rw [← r.shift, gap_same r r', r'.shift]
  exact hk t

theorem dyad (conv : LMS.ConvolutionAPI.{0})
    {F B : Type} [Field F] [CharZero F] {a : Assay F B} {p : B → ℕ+}
    {S₀ : Sheet F} {G : S₀.Sym a p} (r : G.volume.Realization)
    {N : Fabric a.C} (T : LMS N.C) (e : T.Embedding (N.pull r.S)) (hp : T.Pure)
    (lift : ∀ (W : Row N.C) (y : a.Page p (N.drop W)), y.Small →
      ∃ w : T W, N.view (e w) = r.point y)
    {h : ℝ} (hh : 0 < h) :
    Coupon.DyadBound N r h (Set.Ici 0) normalCall := by
  intro Z x y hx hy i hxy hyx t ht ε he
  have hr : rk (r.point y) = rk (r.point x) := by
    have h₁ := rk_mono ((r.S.stable_iso _ _ i).mp (r.witness _ hyx.1))
    have h₂ := rk_mono ((r.S.stable_iso _ _ i).mp (r.witness _ hxy.1))
    rw [r.S.rk_act] at h₁ h₂
    exact le_antisymm h₁ h₂
  have hd : 0 < h*(ε/2) := by positivity
  filter_upwards [sharp G.bounded r y x i hyx hxy _ hd,
    realized_call_bound r e ((conv T).mpr hp) x y (lift Z x hx) (lift Z y hy) hr
      (mul_nonneg hh.le ht) hd] with k hk hcall
  rw [show h*√(2^k)*t = √(2^k)*(h*t) by ring]
  apply le_trans (hk _)
  apply le_trans (add_le_add hcall le_rfl)
  have m := normalCall_mul hh.le (dist (r.point x) (r.point y) / h) t
  rw [mul_div_cancel₀ _ hh.ne'] at m
  rw [m]
  exact le_of_eq (by ring)

end OAI.ArithmeticGeometry.Langlands.LAND
