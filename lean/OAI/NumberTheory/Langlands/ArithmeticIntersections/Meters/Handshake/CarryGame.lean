module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Handshake.CarryCross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI

/-!
# Switching from one reading to another in a seam
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
variable (c : LocalScene p N) (a : Apt N)

namespace Handshake

open Set Real MeasureTheory

def along (g : Plane → ℝ) (t : ℝ) := fun q : Plane => g q + t*q.im

lemma between {g : Plane → ℝ} (hg : 0 ≤ g) (H : ℝ) (q) :
    max (along g (H/2) q) (H*q.im) ∈ uIcc (along g H q) (along g 0 q) := by
  unfold along
  rw [mem_uIcc]
  have : 0 ≤ g q := hg q
  grind

variable [VerticalSystem] [Pricing] [Nonempty X] [LocalScene.RecordIncrement]
variable {Z : Type} [Finite Z] [Nonempty Z]

/-- The seam between x and y can be priced as cheaply as the seam
between x's, up to a small error. The games certifying x and y must agree
on their bill formula. -/
theorem cross (J K : Game p X Unit)
    (j : J.Valid) (k : K.Valid) (same : J.bill = K.bill)
    {x y : ℝ → State c.D.data X} {g h : Plane → ℝ} (g0 : 0 ≤ g) (h0 : 0 ≤ h)
    (xok : ∀ t, J.Play c a (x t) (along g t) (along h t) (along g t))
    (yok : ∀ t, K.Play c a (y t) (along g t) (along h t) (along g t))
    (low : c.D.record (0,0) id ≤ x 0) (f : X → Z)
    {u : ℝ} (switch : ∀ t, y t ≤ x t ⊔ c.D.record (a.atTime t u) f)
    {H : ℝ} (height : 0 < H) :
    (x 0 ⊔ y H).val.price ≤
      (x 0 ⊔ x H).val.price + ((u^2/H * log (Nat.card Z) : ℝ) : EReal) := by
  let tag := c.D.record (0,H) (id : X → X)
  let s := (x (H/2) ⊔ tag) ⊔ x 0
  let plus := c.D.record (a.atTime (H/2) u) f
  have add : (s ⊔ plus).val ≤ _ :=
    carry c a f height u (low.trans le_sup_right)
      (le_sup_right.trans le_sup_left)
  have move := ((yok (H/2)).sup (K.center c a H)).between (yok H) k
    ((yok 0).integrable k)
    (ae_of_all _ (between g0 H)) (ae_of_all _ (between h0 H)) (ae_of_all _ (between g0 H))
  have top := mul_le_mul_right move (x 0).val
  rw [Probe.mul_shift, ← State.val_sup, ← State.val_sup] at top
  have get : x 0 ⊔ (y (H/2) ⊔ tag) ≤ s ⊔ plus :=
    sup_le (le_sup_right.trans le_sup_left) (sup_le
      ((switch _).trans (sup_le_sup (le_sup_left.trans le_sup_left) le_rfl))
      ((le_sup_right.trans le_sup_left).trans le_sup_left))
  have finish := Probe.price_mono
    (top.trans (Probe.shift_mono ((State.val_mono get).trans add) le_rfl))
  have start := (((xok (H/2)).sup (J.center c a H)).sup (xok 0)).price j
  rw [Probe.price_shift, Probe.price_shift, start, same] at finish
  rw [sup_comm (x 0) (x H), ((xok H).sup (xok 0)).price j, same]
  exact finish.trans_eq (by rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring)

end Handshake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
