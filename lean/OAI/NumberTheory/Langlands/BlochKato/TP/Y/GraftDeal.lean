module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Graft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.UnaryWard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sparks
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas

/-!
# Passive estimate at full phase modulus

In a chip the two actors cancel. Thus there is a low coupon
with a passive fee. View the passive axis instead as an active
unary axis; apply unary ward with another fresh axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

namespace Fare

variable (p : Fare)

def bill (n : ℝ) := 20 * (p.H^32 * p.T) * n

theorem bill_pos {n} (hn : 0 < n) : 0 < p.bill n :=
  mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos p.Hpos _) p.Tpos)) hn

theorem bill_high {n} (hn : 0 < n) :
    10 * (30 * p.loss) ≤ (p.bill n / (n*p.m))^2 := by
  rw [bill, mul_comm n p.m, mul_div_mul_right _ _ hn.ne',
    mul_div_assoc, mul_pow]
  rw [loss, ← mul_assoc 10 30]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem chips_price (v : ℝ) :
    ((v*p.price + v*p.price)+(v*p.price + v*p.price)) + 192*v/p.H = 320*v/p.H := by
  rw [price]
  ring

end Fare

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

open Cap hiding Cost

omit [Division] [TorsionData] [Code.Phases] in
theorem dew_zero {D : Costs K} {z} (hz : w.b z = 1) (hd : D.1 z = 0) : Dew w D z := by
  rw [Dew,Chart.wide,Chart.gw_inl,hd,map_zero,add_zero]
  exact hz

omit [Division] [TorsionData] [Code.Phases] in
theorem dew_other (rend : Studio.Rendered w.b) (D : Costs K) (z : ℕ) :
    ∃ x, z ≠ x ∧ Dew w D x := by
  obtain ⟨k,hk⟩ := exists_supported D
  obtain ⟨x,one,hx⟩ := rend.one.exists_gt (k+z)
  exact ⟨x,by omega,dew_zero one (by_contradiction (fun h => by have := hk.1 x h; omega))⟩

variable [RadAPI] [Quartic] [Package] [ActorLaws]
variable [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
variable {n r : ℕ} [NeZero n] [NeZero r] {D : Costs K} {z : ℕ} {q : V}

namespace Yard

variable (yard : Yard W c μ) (p : Fare) (hr : p.m = r)
  (fresh : Dew w D z) (hit : Paint h r q)
include yard hr fresh hit

theorem chip_discount (η : J n) (v : Place ℚ) {x : twig W D (n*r)}
    (hx : W.B.Bounded D p.T x.val) :
    W.E.Force ((Chart.little K).vol w D*p.price + (Chart.little K).vol w D*p.price) fun a =>
      (Shape.sharp W.B).Discount D (tack K z v) 0 (30*p.loss)
        (a • (chip W D z q (dvd_refl _) η x).val) 0 := by
  obtain ⟨t,meas,tiny,rep⟩ := hx
  obtain ⟨g,rfl,rfl,U⟩ := exists_unlit fresh q
  have hc := W.excellent.radial.closed
  let d := dvd_refl (n*r)

  have picks (f : Fiber r (n*r)) :
      (stall W (ice W) g f).Picks W.E f.point D 0 (Color.intOf W.B.quiet (n*r) t)
        (shoot W D g.z g.w f d x).val := by
    rw [rep]
    have h := ((still_iff U.u U.v).mp (yard.shoot_ok fresh hit f d x)).2
    simp only [Cue.tip_self] at h
    exact h
  have h₁ := yard.ice_blank U hit (budFiber r η) v
  have h₂ := yard.ice_blank U hit (budFiber r (0 : J n)) v
  have cost := (h₁.deal hc p hr tiny meas (picks _)).and
    (h₂.deal hc p hr tiny meas (picks _))
  rw [h₁.sunny,h₂.sunny] at cost
  refine cost.imp fun a ⟨one,two⟩ => ?_
  have pay := Shape.Discount.sub (Shape.sharp_regular hc)
    le_rfl (tack_nonneg ..) (sq_nonneg _) one two
  rw [sub_self] at pay
  rw [chip, LinearMap.sub_apply, Submodule.coe_sub, smul_sub]
  exact pay

theorem graft_deal (rend : Studio.Rendered w.b) (ward : UnaryWard (Chart.little K) w W.B W.E (n*r))
    {x : twins W D (n*r)}
    (hx : W.B.Bounded D p.T x.1.val) (hy : W.B.Bounded D p.T x.2.val) :
    W.E.Force (320*(Chart.little K).vol w D/p.H) fun a =>
      W.B.Gauge D (100*p.H*(100*p.H*p.bill n))
        (a • (graft W D z q (dvd_refl (n*r)) x).val) := by
  obtain ⟨y,ne,other⟩ := dew_other rend D z
  let u := dock false
  let v := berth u
  have spare := spare_badge w D y other u
  have both := (yard.chip_discount p hr fresh hit (1,0) v hx).and
    (yard.chip_discount p hr fresh hit (0,1) v hy)
  have hc := W.excellent.radial.closed
  refine (both.bind ?_).mono (p.chips_price _).le
  intro a hd

  have nn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let d := dvd_refl (n*r)
  let b := a • (graft W D z q d x).val
  have disc : (Shape.sharp W.B).Discount D (tack K z v) 0 ((p.bill n / (↑(n*r):ℝ))^2) b 0 := by
    have reg := Shape.sharp_regular hc
    have sum := hd.1.add reg le_rfl (tack_nonneg ..)
      (mul_nonneg (by norm_num) (sq_nonneg _)) hd.2
    rw [add_zero, ← smul_add] at sum
    rw [Nat.cast_mul, ← hr]
    exact sum.mono reg (tack_nonneg ..) le_rfl (p.bill_high nn)

  have pay := ward z y ne _ _ _ spare _ _
    (badge_nonneg K u zero_le_one) (badge_nonneg K v zero_le_one)
    (badge_inf K (berth_ne u) zero_le_one zero_le_one)
    ((width_badge ..).trans fresh.symm)
    p.H _ (by linarith only [p.big]) (p.bill_pos nn)
    b ((Budget.mem_slot hc).mp ((leaf W D _).smul_mem (W.E.of a) (graft W D z q d x).property))
  simp only [poi_badge, one_smul] at pay
  refine (pay (disc.of_blank (Shape.unary_regular hc (tack_nonneg ..))
    (tack_nonneg ..) (tack_nonneg ..) (sq_nonneg _))).imp fun c gauge => ?_
  rw [mul_smul]
  exact gauge

end Yard

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
