module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Cell

/-!
# Swapping separation lengths
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open MeasureTheory Plane Item

/-- The trailing endpoint of a contraction against an opposed base pair. -/
structure Pair (m : Hub J K) (e : Axis) (g : Lot J) (A : Shape J) where
  b : Plane m A
  B : Shape J
  col : Col m B
  z : Mat A B K
  opp : Opp e g b (span col z)
  mass : 0 < g.size m A

namespace Pair

variable {e : Axis} {g : Lot J} (P : Pair m e g A) {s t : ℝ} (hs : 0 < s) (h : s ≤ t)

def price (s : ℝ) (x) := R e s x (span P.col P.z)

@[instance_reducible]
def probe : Probe m e t A where
  normer := tariff A.card s
  col := P.B
  deck := P.col.deck.atPos (pos e s)
  mat := P.z
  hd := hs.trans_le h
  plain := (m.plain_atPos _).mpr P.col.plain
  near := (P.col.near.atPos _).mono (Set.singleton_subset_iff.mpr (by
    rcases h.eq_or_lt with rfl|h
    · exact right_mem_segment ..
    · exact pos_mem_segment _ hs h))

theorem climb {v u : ℝ} (hv : 0 < v) (k : v ≤ u) (hsv : s ≤ v) :
    (P.probe hs h).toTester.Climb (P.probe hv k).toTester := by
  intro d hd n B F x
  have z := m.w_move (n:=n + tariff A.card s) F (P.col.deck.atPos (pos e s))
    hd (pos e (v-s)) x P.z
  rw [Deck.atPos_atPos,norm_pos_vec,abs_of_nonneg (sub_nonneg.mpr hsv),
      add_assoc, ← pos_add, ← tariff_add, add_sub_cancel] at z
  exact z

theorem eval (x) : (P.probe hs h).eval x =
    rate e A.card s x (span P.col P.z) ^ (s/t) := by
  induction x
  rw [Probe.eval_span,rate_span hs,m.w_rpow _ _ hs (hs.trans_le h)]; rfl

theorem cost (y : Item (P.probe hs h)) : y.worth = P.price s y.val ^ (s/t) := by
  rw [worth,eval, ← ENNReal.toReal_rpow]; rfl

theorem cost_eq (y : Item (P.probe hs le_rfl)) : y.worth = P.price s y.val := by
  simpa [hs.ne'] using P.cost hs le_rfl y

variable {x : Plane m A}

def good (hx : Good e g x) : Item (P.probe hs h) := ⟨x, by
  rw [eval]; exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hs.le (hs.le.trans h))
    (hx.finite_row P.opp.right hs P.mass)⟩

variable (hx : Good e g x)

@[instance_reducible]
def deal : Contract (P.probe hs h) :=
  ⟨P.good hs h hx,P.good hs h P.opp.left, by
    rw [cost,price, show (P.good hs h P.opp.left).val = P.b from rfl,P.opp.one P.mass hs,one_rpow]⟩

theorem liquid : (P.deal hs h hx).Liquid := by
  apply Contract.liquid
  intro p hp
  have k := lt_min hs (div_pos (hs.trans_le h) (by linarith : 0 < p))
  exact ⟨_,_,P.deal k (min_le_right ..) hx,P.climb _ _ _ _ (min_le_left ..),
    rfl,rfl,le_rfl⟩

theorem premium_eval (v) :
    premium (P.deal hs le_rfl hx).fee (v/s) = P.price s (P.b ⊔ shift v x) - 1 := by
  rw [Contract.premium_rule,cost_eq,Item.sup,resize_pos _ (exp_pos _),log_exp,
    mul_div_cancel₀ _ hs.ne']; rfl

theorem linked (hst : s < t) :
    1 + P.price s x ≤ P.price s (P.b ⊔ x) +
      (P.deal (hs.trans hst) le_rfl hx).credit (t/s) := by
  have ht := hs.trans hst
  have k := Contract.couple (Z:=P.deal hs le_rfl hx) ((one_lt_div hs).mpr hst) rfl
    (P.liquid ht le_rfl hx) (P.liquid hs hst.le hx) rfl rfl rfl rfl
    (P.climb _ _ _ _ hst.le) (P.climb _ _ _ _ le_rfl) (P.col.near.atPos _)
  rw [cost_eq,cost,price, ← rpow_mul R_nonneg, show s/t*(t/s) = 1 by field_simp, rpow_one] at k
  exact k

theorem two (hst : s < t) :
    P.price s x ≤ (P.deal (hs.trans hst) le_rfl hx).credit (t/s) := by
  have hp := (one_lt_div hs).mpr hst
  have ht := hs.trans hst
  let X := P.deal ht le_rfl hx
  let Y := P.deal hs le_rfl hx
  have tail := Y.profile.expires hp (P.liquid hs le_rfl hx hp)
  rw [← zero_add (X.credit _)]
  refine ge_of_tendsto' ((tail.comp tendsto_exp_atTop).add_const _) fun a => ?_
  dsimp only [Function.comp_apply]
  let v := -a*s
  let X' := P.deal ht le_rfl (hx.shift v)
  have c : X'.credit (t/s) = exp (-a) * X.credit (t/s) := by
    rw [show -a = t/s * (v/t) by unfold v; field_simp]
    exact (Contract.scaled (X':=X') (P.liquid ht le_rfl hx hp) rfl _ (Item.ext (by
      rw [resize_pos _ (exp_pos _),log_exp,mul_div_cancel₀ _ ht.ne']; rfl))).2
  have vs : v/s = -a := mul_div_cancel_right₀ _ hs.ne'
  have j := P.premium_eval hs hx v
  rw [vs,premium_eq,neg_neg] at j
  have k := P.linked hs (hx.shift v) hst
  rw [show P.price s (shift v x) = exp (-a) * P.price s x by
      rw [price,R,rate_shift hs,fire_coe,vs,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (exp_pos _).le]; rfl] at k
  exact le_of_mul_le_mul_left (by rw [mul_add,j,← c]; linarith) (exp_pos (-a))

end Pair
end BSD.H.Row.Exchange


namespace BSD.H.Row

open MeasureTheory Plane Flat Exchange Real

/-- Two-length inequality (“swap”). -/
public theorem Opp.swap {J K : Type} [Field K] {A : Shape J} {m : Hub J K}
    {e : Axis} {g : Lot J} {x b z : Plane m A} {t : ℝ}
    (ho : Opp e g b z) (ha : 0 < g.size m A) (hx : Good e g x) (ht : 0 < t) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 ≤ w) ∧
      Integrable (fun w => w) μ ∧
      (∀ p : ℝ, 1 < p → Integrable (fun w => w ^ p) μ) ∧
      (∀ v, R e t (b ⊔ Plane.shift v x) z = ∫ w, max (Real.exp (v/t) * w) 1 ∂μ) ∧
      ∀ s : ℝ, 0 < s → s < t → R e s x z ≤ ∫ w, w ^ (t/s) ∂μ := by
  induction z
  rename_i B F y
  let P : Exchange.Pair m e g A := ⟨b,B,F,y,ho,ha⟩
  let X := P.deal ht le_rfl hx
  have hX : X.Liquid := P.liquid ht le_rfl hx
  obtain ⟨μ,hμ⟩ := X.profile.sell one_lt_two (hX one_lt_two)
  refine ⟨μ,hμ.prob,hμ.nonneg,hμ.mean,fun p hp => (hμ.moment_eq hp (hX hp)).1,?_,?_⟩
  · intro v
    have k := P.premium_eval ht hx v
    change premium X.fee _ = _ at k
    rw [premium,hμ.price, ← integral_const_mul] at k
    simp only [mul_max_of_nonneg _ _ (exp_pos _).le, ← exp_add,
      add_neg_cancel,exp_zero] at k
    exact (sub_left_inj.mp k).symm
  · intro s hs hst
    have hp := (one_lt_div hs).mpr hst
    exact (P.two hs hx hst).trans_eq (hμ.moment_eq hp (hX hp)).2

end BSD.H.Row

end OAI.NumberTheory.BirchSwinnertonDyer
