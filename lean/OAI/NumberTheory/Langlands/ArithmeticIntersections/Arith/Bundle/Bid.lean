module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Bidding on coherent subobjects

A "bid" at a coherent subobject is Euler characteristic at a given
width, minus charges at the generic cut. Its unrestricted optimum
is given by HN for the tilted degree. Similarly with an upper
saturated constraint, via cut capacity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B : R.Bundle)

def bid (J : CutTilt A.Cut) (v : ℝ) (U : Sb A.obj) : ℝ :=
  R.chi v U.obj - J.charge (A.fiber U)

variable (J : CutTilt A.Cut)

theorem rk_fiber_sub (U : Sb A.obj) : rk (A.fiber U) = R.rk U.obj := A.rank_fiber U

theorem bid_add (v t : ℝ) (U : Sb A.obj) :
    A.bid J (v + t) U = A.bid J v U + t * rk (A.fiber U) := by
  rw [bid, R.chi_add, bid, rk_fiber_sub]
  ring

theorem charge_pull_map (f : Mor B.gen A.gen) (X : B.Cut) :
    (J.refMap f.pull).charge X = J.charge (f.push X) := by
  induction J with
  | nil => rfl
  | cons p J ih => simp only [CutTilt.refMap_cons, CutTilt.charge_cons, ih, Mor.gap_gc]

theorem bid_push (f : Mor B.obj A.obj) (U : Sb B.obj) (v : ℝ) :
    A.bid J v (f.push U) =
      B.bid (J.refMap (B.map A f).pull) v U - R.chi v (U ⊓ f.ker).obj := by
  rw [bid, bid, R.chi_push, B.fiber_push, charge_pull_map A B]; ring

theorem bid_mono_push {f : Mor B.obj A.obj} (hf : f.Monic) (U : Sb B.obj) (v : ℝ) :
    A.bid J v (f.push U) =
      B.bid (J.refMap (B.map A f).pull) v U := by
  rw [bid_push, hf.ker, inf_bot_eq, R.chi_bot, sub_zero]

variable [Coherent R]

theorem bid_super (v : ℝ) (U V : Sb A.obj) :
    A.bid J v U + A.bid J v V ≤ A.bid J v (U ⊔ V) + A.bid J v (U ⊓ V) := by
  have h := J.charges.supermod (A.fiber U) (A.fiber V)
  simp only [CutTilt.charges_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [bid, bid, bid, bid, fiber_sup, fiber_inf]
  linarith only [h, R.chi_sup_add_chi_inf v U V]

theorem bid_exchange (v t : ℝ) (U V : Sb A.obj) :
    A.bid J v U + A.bid J (v+t) V + t * gap (A.fiber U) (A.fiber V) ≤
      A.bid J (v+t) (U ⊔ V) + A.bid J v (U ⊓ V) := by
  rw [bid_add, bid_add, gap, fiber_sup]
  linarith only [A.bid_super J v U V,
    congrArg (t * ·) (rk_sup_add_rk_inf (A.fiber U) (A.fiber V))]

theorem bid_le_reward (v : ℝ) (U : Sb A.obj) :
    (A.bid J v U : EReal) ≤ (A.degree + J.charges).reward v (A.fiber U) := by
  rw [Degree.add_charges_reward, Degree.reward, degree_apply, rk_fiber_sub, bid,
    sub_eq_add_neg, chi, EReal.coe_add, EReal.coe_add]
  gcongr
  exact A.deg_le_d_fiber U

theorem bid_le_capacity (v : ℝ) (U : Sb A.obj) {X : A.Cut} (h : A.fiber U ≤ X) :
    A.bid J v U ≤ (A.degree + J.charges).capacity X v :=
  EReal.coe_le_coe_iff.mp ((A.bid_le_reward J v U).trans (Degree.reward_le_capacity _ _ h))

theorem bid_sat (v : ℝ) {Y : A.Cut} (hy : A.Rational Y) :
    (A.bid J v (A.sat Y) : EReal) = (A.degree + J.charges).reward v Y := by
  rw [Degree.add_charges_reward, Degree.reward, degree_apply, hy.d_eq, bid, chi, hy.fiber_sat,
    sub_eq_add_neg, EReal.coe_add, EReal.coe_add, ← A.rk_fiber_sub, hy.fiber_sat]

/-- Optimize with a generic upper bound. -/
theorem exists_bid (v : ℝ) (X : A.Cut) :
    ∃ U : Sb A.obj,
      A.fiber U = (A.degree + J.charges).topOpt ⊥ X v ∧ A.fiber U ≤ X ∧
      A.bid J v U = (A.degree + J.charges).capacity X v := by
  let Y := (A.degree + J.charges).topOpt ⊥ X v
  obtain ⟨⟨_, h⟩, e⟩ := (A.degree + J.charges).topOpt_mem (bot_le (a := X)) v
  rw [Degree.optVal_bot] at e
  have hy : A.Rational Y := by
    rw [← d_ne_bot, ← degree_apply, Ne, ← A.degree.add_charges_eq_bot J,
      ← Degree.reward_eq_bot (v := v), e]
    simp
  exact ⟨_, hy.fiber_sat, hy.fiber_sat.trans_le h,
    EReal.coe_eq_coe_iff.mp ((A.bid_sat J v hy).trans e)⟩

theorem exists_winner (v : ℝ) {U : Sb A.obj} (hu : A.IsSat (A.fiber U) U) :
    ∃ V ≤ U, A.fiber V = (A.degree + J.charges).topOpt ⊥ (A.fiber U) v ∧
      ∀ W ≤ U, A.bid J v W ≤ A.bid J v V := by
  obtain ⟨V, hy, h, e⟩ := A.exists_bid J v (A.fiber U)
  exact ⟨V, hu.le_iff.mpr h, hy, fun W hw => (A.bid_le_capacity J v W (hu.le_iff.mp hw)).trans_eq
    e.symm⟩

/-- Approximate optimality in a coherent interval. -/
def NearBest (v : ℝ) (U V : Sb A.obj) (ε : ℝ) : Prop :=
  V ≤ U ∧ ∀ W ≤ U, A.bid J v W ≤ A.bid J v V + ε

variable {A J} {v t d e : ℝ} {U V W : Sb A.obj}

omit [Coherent R] in
theorem nearBest_mono_push {f : Mor B.obj A.obj} (hf : f.Monic) {V : Sb B.obj}
    (h : B.NearBest (J.refMap (B.map A f).pull) v ⊤ V e) :
    A.NearBest J v f.range (f.push V) e := by
  refine ⟨f.push_le_range _, fun W hw => ?_⟩
  have := h.2 (f.pull W) le_top
  rwa [← A.bid_mono_push B J hf, ← A.bid_mono_push B J hf, Mor.push_pull, inf_eq_left.mpr hw] at this

theorem NearBest.gap_bound (hv : A.NearBest J v U V d) (hw : A.NearBest J (v+t) U W e) :
    t * gap (A.fiber V) (A.fiber W) ≤ d + e := by
  linarith only [A.bid_exchange J v t V W,
    hw.2 _ (sup_le hv.1 hw.1), hv.2 (V ⊓ W) (inf_le_of_left_le hv.1)]

theorem NearBest.sandwich {V' : Sb A.obj} (hv : A.NearBest J v U V d)
    (ht : 0 ≤ t) (hw : A.NearBest J (v+t) U W e)
    (hv' : A.NearBest J (v+t+t) U V' d) :
    t * dist (A.fiber W) (A.fiber V) ≤
      2*(d+e) + t * dist (A.fiber V') (A.fiber V) := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist]
  have := (gap_triangle (A.fiber W) (A.fiber V') (A.fiber V)).trans
    (add_le_add le_rfl (le_add_of_nonneg_right (gap_nonneg (A.fiber V) (A.fiber V'))))
  linarith only [hv.gap_bound hw, hw.gap_bound hv', mul_le_mul_of_nonneg_left this ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
