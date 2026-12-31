module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Carrying a bid through an imperfect projection

Suppose an evaluation map sends a large part of a neutral subobject
of the source into the desired coherent subobject in the target.
The source pays charges for projecting into the target, including a
charge for the very fact of projecting (the fee).

A winning source bid projects close to the generic cut of a
near-winner in the target. This needs only a capacity bound on the
target, not a coverage hypothesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac NNReal

variable {R : Arith} (A B : R.Bundle)

def plusFee (J : CutTilt A.Cut) (t : ℝ≥0) : CutTilt A.Cut :=
  (t, ⊥) :: J

variable (J : CutTilt A.Cut) (t : ℝ≥0)

theorem charge_plusFee (X : A.Cut) :
    (A.plusFee J t).charge X = t * rk X + J.charge X := by
  simp [plusFee, gap, Sb.rk_bot]

theorem bid_plusFee (r : ℝ) (U : Sb A.obj) :
    A.bid (A.plusFee J t) r U = A.bid J (r - t) U := by
  rw [bid, bid, charge_plusFee, rk_fiber_sub, chi, chi]
  ring

private theorem fee_gap (ht : (1 : ℝ) ≤ t) {x y : A.Cut} (h : x ≤ y) :
    dist y x ≤ (A.plusFee J t).charge y - (A.plusFee J t).charge x := by
  have mono := J.charge_sub_le x y
  rw [gap_eq_zero.mpr h, mul_zero] at mono
  rw [dist_comm, dist_eq_rdist, rdist_of_le h, charge_plusFee, charge_plusFee]
  have p : 0 ≤ rk y - rk x := sub_nonneg.mpr (rk_mono h)
  linarith only [mono, mul_le_mul_of_nonneg_right ht p]

private theorem chi_compare (r : ℝ) (f : Mor B.obj A.obj) (K : Sb B.obj) (V : Sb A.obj) :
    R.chi r (K ⊓ f.pull V).obj =
      R.chi r K.obj + R.chi r V.obj - R.chi r (f.push K ⊔ V).obj := by
  have h := R.chi_sup_add_chi_inf r (f.push K) V
  rw [← Mor.push_inf_pull, R.chi_push, R.chi_push, inf_assoc,
    inf_eq_right.mpr (f.ker_le_pull V)] at h
  linarith only [h]

/-- Bridging lemma. -/
theorem bridge_bid {r d e : ℝ} (hr : 0 ≤ r) (ht : (1 : ℝ) ≤ t)
    (f : Mor B.obj A.obj) (U : Sb A.obj) (n K Z : Sb B.obj)
    (hker : ∀ P ≤ f.ker, R.chi r P.obj ≤ 0)
    (hn : NeutralObj n.obj)
    (hK : K ≤ n)
    (hfit : f.push K ≤ U)
    (hd : R.chi r n.obj ≤ R.chi r K.obj + d)
    (he : ∀ V ≤ U, R.chi r V.obj ≤ R.chi r K.obj + e)
    (hz : Z ≤ n)
    (hwin : ∀ P ≤ n, B.bid ((A.plusFee J t).refMap (B.map A f).pull) r P ≤
      B.bid ((A.plusFee J t).refMap (B.map A f).pull) r Z) :
    ∃ W, A.NearBest J (r-t) U W (d+e) ∧
      dist ((B.map A f).push (B.fiber Z)) (A.fiber W) ≤ d+e := by
  let pay := A.plusFee J t
  let entry (P : Sb B.obj) := R.chi r P.obj - pay.charge (A.fiber (f.push P))
  have ee (P : Sb B.obj) :
      entry P = B.bid (pay.refMap (B.map A f).pull) r P := by
    rw [bid, charge_pull_map A B, ← B.fiber_push]
  have test (V : Sb A.obj) (hv : V ≤ U) : A.bid J (r-t) V ≤ entry Z + e := by
    let P := K ⊓ f.pull V
    have hi : entry P ≤ entry Z := by
      rw [ee, ee]
      exact hwin _ (inf_le_of_left_le hK)
    have hip := he _ (sup_le hfit hv)
    have mono : pay.charge (A.fiber (f.push P)) ≤ pay.charge (A.fiber V) :=
      sub_nonneg.mp (dist_nonneg.trans (fee_gap A J t ht (A.monotone_fiber
        (Mor.push_le_iff.mpr inf_le_right))))
    rw [← bid_plusFee, bid]
    have hc : R.chi r V.obj ≤ R.chi r P.obj + e := by
      rw [chi_compare]
      linarith only [hip]
    exact (sub_le_sub hc mono).trans ((add_sub_right_comm ..).le.trans (add_le_add hi le_rfl))

  let W := f.push (Z ⊓ K)
  have hw : W ≤ U := (f.push_mono inf_le_right).trans hfit
  have bound :
      entry Z + dist (A.fiber (f.push Z)) (A.fiber W) ≤ A.bid J (r-t) W + d := by
    have hi : R.chi r Z.obj ≤ R.chi r W.obj + d := by
      have hnk := hn.chi_le hr (sup_le hz hK)
      rw [R.chi_push]
      linarith only [hd, R.chi_sup_add_chi_inf r Z K, hnk,
        hker (Z ⊓ K ⊓ f.ker) inf_le_right]
    have gap := fee_gap A J t ht (x := A.fiber W) (y := A.fiber (f.push Z))
      (A.monotone_fiber (f.push_mono inf_le_left))
    rw [← bid_plusFee, bid]
    dsimp only [entry, pay]
    linarith only [gap, hi]
  refine ⟨W, ⟨hw, fun V hv => ?_⟩, ?_⟩
  · linarith only [test V hv, bound, dist_nonneg (x := A.fiber (f.push Z)) (y := A.fiber W)]
  · rw [← B.fiber_push]
    linarith only [test W hw, bound]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
