module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Inlet
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Reprice
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat

/-!
# Air price

Aligning FIN depths. On the air edge, root finite depth d can be
high but fixed; we charge root at infinity exactly the tariff.
With that fee the funding test reduces to transferring a stamp on
the finite pins only.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open CMP

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

theorem drip_cold (Q : FIN.Route) (x) :
    -drip K x Q.cold = slipway Q.S x Q.D Q.D := by
  have : jet Q.cold = ink Q.S Q.D Q.D := by
    ext
    rw [jet_apply, FIN.Route.cold, FIN.blanket_apply, ink_self, dye_apply]
  unfold slipway
  rw [← this]
  rfl

theorem drip_day (Q : FIN.Route) (h : archPin ∈ Q.S) (x) :
    -drip K x Q.day = slipway Q.S x Q.D 0 := by
  have : jet Q.day = ink Q.S Q.D 0 := by
    ext v
    rw [jet_apply, ink_apply]
    by_cases hv : v.rational = archPin
    · rw [hv, Q.day_arch h]; simp
    rw [Q.day_ne hv, FIN.Route.cold, FIN.blanket_apply, ite_eq_right hv]
  unfold slipway
  rw [← this]
  rfl


theorem air_net (S : Finset (Place ℚ)) (x y) (d fee D : ℝ) :
    slipway S x d (-fee) - slipway S y D 0 - tack K x (dye S fee)
      = tack K y (dye (S.erase archPin) D) - tack K x (dye (S.erase archPin) (d+fee)) := by
  have h (t) : dye (S.erase archPin) t = ink S t 0 := by
    unfold ink
    simp [dye]
  have e : ink S (d+fee) 0 = ink S d (-fee) + dye S fee := by
    rw [← ink_self, ← ink_add, neg_add_cancel]
  rw [h,h,e,map_add]
  unfold slipway
  abel

variable {K} {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]

theorem Air.eligible {a : Seam K} {l c C} (h : Air a l c C)
    (S : ENV.Shader p I) (hC : 0 < C) :
    S.Eligible l (l+1/25) (c/4) (2*c) 0 C C :=
  .inl ⟨rfl,h.far, by
    rw [← inv_mul_lt_iff₀ (Real.exp_pos _),← Real.exp_neg]
    exact h.near, by simpa⟩


theorem radius_le (S : ENV.Shader p I) {r a b} (h : 0 ≤ r) (ha : a ≤ r) (hb : b ≤ r) :
    S.radius a b ≤ r := by
  unfold ENV.Shader.radius
  split_ifs <;> exact max_le (max_le h (by assumption)) (by assumption)


open ENV

variable {R : Type} [Ring R] {X : Warp R (Paint K)}
    {S : Shader p I} {T : ENV.Staff X I} (O : Coat S T)
    {x y : ℕ} (D : Finset (Place ℚ))

theorem Air.price {a : Seam K} {l c C} (h : Air a l c C)
    (ne : x ≠ y) (hc : 0 < c) (hC : 0 < C)
    {t : Bed (Pole K) (Seam K) ℝ} (loom : ∀ m, ((T.patch x (2*c) 0).F m).Loom t (shortRoad K))
    (chord : ∀ m, ((T.patch x (2*c) 0).F m).Chord)
    (nn : 0 ≤ O.c) {d} (hd : 0 ≤ d) :
    ∀ᶠ r in atTop, O.Price D x y a (2*c) 0 C C l (l+1/25) (c/4)
        (slipway D x d (-(O.c*(c/4))) - slipway D y r 0) := by
  let b := c/4
  have hb : 0 < b := by unfold b; positivity
  let f := O.c*b
  let cost := (d+f)/b
  have cost_nn : 0 ≤ cost := div_nonneg (add_nonneg hd (mul_nonneg nn hb.le)) hb.le
  have eqn : cost * b = d + f := div_mul_cancel₀ _ hb.ne'
  let U := D.erase archPin
  filter_upwards [eventually_ge_atTop (transferFee U cost * (Real.exp (l+1/25) * b))]
    with r hr
  exact {
    ne := ne
    sash := h.sash hc
    pos := hb
    eligible := h.eligible S hC
    oars := Oars.left.neg.sub Oars.right.neg
    grants := fun m => by
      change Fabric.Grants _ _ (_ - tack K x (dye D f))
      rw [air_net, ← eqn]
      exact (chord m).grantsStampY (loom m) ne (h.sash hc) U cost_nn hr
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
