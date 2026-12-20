module
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

private theorem sq_slack {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z x y a : K} (hz : 0 ≤ z) (h : z ≤ x+y) (ha : 0 < a) :
    z^2 ≤ x^2 + a * z^2 + a⁻¹ * y^2 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add, ←mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne']
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha.le hz),
    sq_nonneg (a*z - y), mul_nonneg ha.le (sq_nonneg (x-z))]

theorem d_sq_slack (X Y Z : V.Flag) {a : G.R} (ha : 0 < a) :
    X.d Z ^ 2 ≤ Y.d Z ^ 2 + a * (X.d Z)^2 + a⁻¹ * (X.d Y)^2 := by
  apply sq_slack (X.d_nonneg Z) _ ha
  rw [add_comm]
  exact X.d_triangle Y Z

theorem d_sq_tri (X Y Z : V.Flag) :
    X.d Z ^ 2 ≤ 2* (X.d Y)^2 + 2*(Y.d Z)^2 := by
  exact (pow_le_pow_left₀ (X.d_nonneg Z) (X.d_triangle Y Z) 2).trans
    (by linarith only [sq_nonneg (X.d Y - Y.d Z)])

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

def gap (F H : I → V.Flag) := ravg fun i => (F i).d (H i) ^ 2

@[legal] theorem legal_gap : Legal (@gap G kx C) := by unfold gap; legal

theorem gap_comm (F H : I → V.Flag) : gap F H = gap H F := by
  simp only [gap, Flag.d_comm]

theorem gap_nonneg (F H : I → V.Flag) (lF : Legal F := by legal) (lH : Legal H := by legal) :
    0 ≤ gap F H := by
  unfold gap; focus_sum; exact fun _ => sq_nonneg _

@[simp] theorem gap_self (F : I → V.Flag) : gap F F = 0 := by simp [gap]

theorem gap_tri (F H A : I → V.Flag) (lF : Legal F := by legal) (lH : Legal H := by legal)
    (lA : Legal A := by legal) :
    gap F A ≤ 2 * gap F H + 2 * gap H A := by
  unfold gap; focus_sum; intro; exact d_sq_tri ..

theorem gap_slack (F H A : I → V.Flag) {a : G.R} (ha : 0 < a)
    (lF : Legal F := by legal) (lH : Legal H := by legal) (lA : Legal A := by legal) :
    gap F A ≤ gap H A + a * gap F A + a⁻¹ * gap F H := by
  unfold gap; focus_sum; intro; exact d_sq_slack _ _ _ ha

theorem variance_nonneg (F : I → V.Flag) (lF : Legal F := by legal) :
    0 ≤ variance F := by
  unfold variance; focus_sum; intro; focus_sum; exact fun _ => sq_nonneg _

theorem variance_slack (F H : I → V.Flag) {a : G.R} (ha : 0 < a)
    (lF : Legal F := by legal) (lH : Legal H := by legal) :
    variance F ≤ variance H + a * variance F + a⁻¹ * (2*gap F H + 2*gap F H) := by
  unfold variance gap
  -- lift two terms to outer/inner ravg
  let f (i : I) := (F i).d (H i) ^ 2
  have eq : ravg f = ravg fun _ : I => ravg f := by simp
  nth_rw 2 [eq]
  focus_sum; intro i
  unfold f
  focus_sum; intro j
  refine (sq_slack (x := (H i).d (H j)) ((F i).d_nonneg (F j))
    (y := (F i).d (H i) + (F j).d (H j)) ?_ ha).trans ?_
  · linarith only [(F i).d_triangle (H i) (F j), (H i).d_triangle (H j) (F j), (H j).d_comm (F j)]
  · gcongr
    change _ ≤ 2*f i + 2*f j
    unfold f; linarith only [sq_nonneg ((F i).d (H i) - (F j).d (H j))]

/-- Exact midpoint update. -/
def gossip (g : HPerm I) (F : I → V.Flag) (i : I) : V.Flag :=
  (F i).mid (F (g i))

@[legal] theorem legal_gossip : Legal (@gossip G kx C) := by unfold gossip; legal

theorem gap_gossip (g : HPerm I) (F A : I → V.Flag)
    (lF : Legal F := by legal) (lA : Legal A := by legal) :
    gap (gossip g F) A ≤
      (gap F A + gap (fun i => F (g i)) A) / 2 - gap F (fun i => F (g i)) / 4 := by
  unfold gap gossip; focus_sum; intro; exact Flag.d_mid_sq ..

theorem gossip_fixed (g : HPerm I) (F : I → V.Flag) (X : V.Flag)
    (lF : Legal F := by legal) :
    ravg (fun i => X.d (gossip g F i)^2) ≤ ravg (fun i => X.d (F i)^2)
      - gap F (fun i => F (g i)) / 4 := by
  have h := gap_gossip g F (fun _ => X)
  unfold gap at *
  rw [ravg_equiv g (fun i => (F i).d X ^ 2), add_self_div_two] at h
  simpa only [Flag.d_comm] using h

/-- One-step variance decrease at least half the mean squared edge distance for
this permutation. -/
theorem variance_gossip (g : HPerm I) (F : I → V.Flag)
    (lF : Legal F := by legal) :
    variance (gossip g F) ≤ variance F - gap F (fun i => F (g i)) / 2 := by
  unfold variance
  calc
    _ ≤ ravg (fun i => ravg (fun j => (gossip g F i).d (F j) ^ 2)) -
        gap F (fun i => F (g i)) / 4 := by
      focus_sum; intro; exact gossip_fixed g F _
    _ ≤ _ := by
      rw [ravg_swap _]
      focus_sum; intro i
      have h := gossip_fixed g F (F i)
      simp only [Flag.d_comm] at h ⊢
      linarith only [h]

end OAI.NumberTheory.EllipticRank.SAM
