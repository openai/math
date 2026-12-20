module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Disk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Disk
variable {g : Scale} {T : Type} [AddCommGroup T]

/-- A curve with stationary increments. -/
structure Curve (V : Disk g) (T : Type) [AddCommGroup T] where
  x : T → V.Pt
  rod (a b h) : V.d (x (a+h)) (x (b+h)) = V.d (x a) (x b)

namespace Curve
variable {V : Disk g} (X Y : V.Curve T)

/-- Stationarity of squared distance *differences* across frames. -/
def Compatible :=
  ∀ a b e f h,
    V.d (X.x (a+h)) (Y.x (b+h)) ^ 2 - V.d (X.x (e+h)) (Y.x (f+h)) ^ 2 =
      V.d (X.x a) (Y.x b) ^ 2 - V.d (X.x e) (Y.x f) ^ 2

def e (r : T) := V.d (X.x 0) (X.x r) ^ 2

/-- Midpoint defect (in squared-length units). -/
def step (r : T) := X.e r - X.e (r+r) / 4
def nudge := V.d (X.x 0) (Y.x 0)

def hump (r : T) := V.mid (X.x (-r)) (X.x r)

@[cash_rule rhs] theorem e_nn (r) : 0 ≤ X.e r := sq_nonneg ..
@[cash_rule rhs] theorem nudge_nn : 0 ≤ X.nudge Y := V.nn ..

theorem e_left (r) : V.d (X.x (-r)) (X.x 0) ^ 2 = X.e r := by
  rw [← X.rod _ _ r, neg_add_cancel,zero_add]; rfl

theorem step_loss (r) : X.step r = V.loss (X.x (-r)) (X.x 0) (X.x r) := by
  unfold step loss
  rw [X.e_left, ← X.rod (-r) r r, neg_add_cancel]
  unfold e
  ring

@[cash_rule rhs] theorem step_nn (r) : 0 ≤ X.step r := by
  rw [step_loss]; cash

/-- Defect cost change when just replacing center point. -/
def kick (r) :=
  X.step r - V.loss (X.x (-r)) (Y.x 0) (X.x r)

namespace Compatible
variable {X Y} (h : X.Compatible Y)
include h

theorem affine (r) :
    V.d (X.x (-r)) (Y.x (-r)) ^ 2 + V.d (X.x r) (Y.x r) ^ 2 =
    2 * X.nudge Y ^ 2 := by
  have k := h (-r) (-r) 0 0 r
  rw [neg_add_cancel,zero_add] at k
  unfold nudge; cash

omit h in
private theorem off (a) :
    |(X.e a + Y.e a) - (V.d (X.x a) (Y.x 0) ^ 2 + V.d (X.x 0) (Y.x a) ^ 2)| ≤
      X.nudge Y ^ 2 + V.d (X.x a) (Y.x a) ^ 2 := by
  unfold nudge e
  have : 0 ≤ (V.d (X.x 0) (Y.x 0) - V.d (X.x a) (Y.x a)) ^ 2 := sq_nonneg _
  dcash [V.quad (X.x 0) (Y.x 0) (X.x a) (Y.x a), V.quad (X.x 0) (Y.x 0) (Y.x a) (X.x a)]

/-- Kick per endpoint predicts the edge drop, up to the movement squared. -/
theorem kicks (r) :
    |(X.e r - Y.e r) - 2 * X.kick Y r| ≤ 2 * X.nudge Y ^ 2 := by
  have k := h (-r) 0 0 (-r) r
  rw [neg_add_cancel,zero_add] at k
  unfold kick; rw [step_loss]
  have a := off (X:=X) (Y:=Y) (-r)
  have b := off (X:=X) (Y:=Y) r
  have c := X.e_left r
  have d := Y.e_left r
  have t := h.affine r
  unfold loss
  unfold e at *
  simp only [Disk.comm] at *
  cash

theorem slope (r) {s : g.R} (sp : 0 ≤ s) (sep : X.step r ≤ s^2) :
    X.e r - Y.e r ≤ 4*s*X.nudge Y + 2*s^2 := by
  have d : X.nudge Y ≤ V.d (Y.x 0) (X.hump r) + s := by
    unfold nudge hump; rw [step_loss] at sep
    dcash [V.loss_ge (X.x (-r)) (X.x 0) (X.x r),
      V.triangle (X.x 0) (V.mid (X.x (-r)) (X.x r)) (Y.x 0)]
  have u := h.kicks r
  unfold kick at u
  unfold hump at d
  cash [V.loss_ge (X.x (-r)) (Y.x 0) (X.x r),X.nudge Y - V.d (Y.x 0) (V.mid (X.x (-r)) (X.x r))]

end Compatible

/-- One lazy smoothing gate, taking each point of X
partway towards the midpoint for its neighbors at ±r. -/
structure Lazy (r : T) (t : g.R) : Prop where
  compatible : X.Compatible Y
  light : 2*t ≤ 1
  gate (a) : V.Seg t (X.x a) (V.mid (X.x (-r+a)) (X.x (r+a))) (Y.x a)

def miss (r) := V.d (X.x 0) (X.hump r)

@[cash_rule rhs] theorem miss_nn (r) : 0 ≤ X.miss r := V.nn ..

theorem miss_sq (r) : X.miss r ^ 2 ≤ X.step r := by
  rw [step_loss]; exact V.loss_ge ..

namespace Lazy
variable {X Y} {r : T} {t : g.R} (p : X.Lazy Y r t)
include p

theorem here : V.Seg t (X.x 0) (X.hump r) (Y.x 0) := by
  unfold hump; simpa only [add_zero] using p.gate 0

theorem movement : X.nudge Y = t * X.miss r := p.here.starts

theorem e_nonincrease (a) : Y.e a ≤ X.e a := by
  have d := (p.gate 0).dist (p.gate a)
  simp only [add_zero] at d
  have m := V.mid_dist (X.x (-r)) (X.x r) (X.x (-r+a)) (X.x (r+a))
  have b (k) : V.d (X.x k) (X.x (k+a)) = V.d (X.x 0) (X.x a) := by
    rw [← X.rod 0 a k,zero_add,add_comm]
  rw [b,b] at m
  unfold e; cash [p.here.left]

theorem kick : t * X.step r + t * (1-t) * (X.miss r)^2 ≤ X.kick Y r := by
  unfold Curve.kick miss; rw [step_loss]
  have h : V.loss (X.x (-r)) (X.hump r) (X.x r) = 0 := V.loss_mid ..
  unfold loss at *
  dcash [p.here.cn (X.x (-r)),p.here.cn (X.x r)]

theorem drop : 2*t*X.step r + 2*t*(1-2*t) * (X.miss r)^2 ≤ X.e r - Y.e r := by
  cash [p.kick,p.compatible.kicks r,p.movement]

theorem cleaner : Y.step r ≤ X.step r := by
  have m : V.d (Y.x 0) (X.hump r) ≤ (1-t) * X.miss r := by
    unfold miss; cash [p.light,p.here.cn (X.hump r)]
  have a : V.d (X.x (-r)) (Y.x (-r)) + V.d (X.x r) (Y.x r) ≤ 2 * X.nudge Y := by
    cash only [p.compatible.affine r,V.d (X.x (-r)) (Y.x (-r)) - V.d (X.x r) (Y.x r)]
  have h := V.loss_move _ (Y.x 0) _ _ _ a
  have k := p.kick
  unfold Curve.kick at k
  unfold hump at m
  rw [Y.step_loss]
  cash only [k,m,h,p.movement,p.here.left,X.miss_sq r]

end Lazy
end Curve
end Disk
end OAI.NumberTheory.RankCircuits.Ramp
