module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Movie

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Drift.Movie
open ScaleSeq Igneous Disk Curve
set_option synthInstance.maxSize 4096
variable {V : Disk scl} {T : Type} [AddCommGroup T]
variable (q : Movie V T) (k : ℕˢ) (hk : k < kTop)
include hk

theorem e_pre (r) {i j} (le : i ≤ j) (b : j ≤ kTop) :
    q.e (slot (k+1)+j) r ≤ q.e (slot (k+1)+i) r := by
  refine slides le (mod_below mod_top b)
    (fun x => q.e (slot (k+1)+x) r) (by legal) ?_
  intro x _ h; rw [← add_assoc]
  rcases q.prelude k hk x (h.trans_le b) with ⟨_,u⟩|⟨_,u⟩ <;> exact u.e_nonincrease _

theorem fine :
    q.energy (slot (k+1)+kTop) 0 ≤ q.energy (slot (k+1)) (k+1) := by
  let f (j) := q.energy (slot (k+1)+j) (k+1-j)
  suffices f kTop ≤ f 0 by
    unfold f at this
    rwa [show k+1-kTop = 0 by standardize with hk; omega,add_zero,show k+1-0 = k+1 by cash] at this
  refine Legal.descend (by unfold f; legal) mod_top ?_
  intro j hj; unfold f
  rw [← add_assoc]
  rcases q.prelude k hk j hj with ⟨l,u⟩|⟨l,u⟩
  · rw [show k+1-(j+1) = k-j by cash, show k+1-j = k-j+1 by cash]
    have d := u.drop
    have h : k-j ≤ kTop := by cash
    rw [← q.step_eq _ _ h] at d
    have d' : q.step (slot (k+1)+j) (k-j) ≤
        q.e (slot (k+1)+j) (k-j) - q.e (slot (k+1)+j+1) (k-j) := by
      unfold e; cash only [d]
    have e := q.energy_step (slot (k+1)+j) _ h
    unfold energy at *
    cash only [e,d']
  · rw [show k+1-(j+1) = k+1-j by cash]
    unfold energy
    exact mul_le_mul_of_nonneg_right (u.e_nonincrease _) (sq_nonneg _)

omit hk in
private theorem fine_to_raw (a b c r K : ℕˢ)
    (h : r < K) (w : K ≤ kTop)
    (l : q.e b 0 ≤ q.e a 0)
    (t : q.e c K ≤ q.e b K) :
    q.step b r ≤ q.gap a K + q.e a K - q.e c K := by
  apply le_of_mul_le_mul_right _ (pow_pos (shrink_pos K) 2)
  have h' : r ≤ K := h.le
  have m : q.step b r * shrinkBy K ^ 2 ≤ q.step b r * shrinkBy r ^ 2 := by
    gcongr
    · exact q.step_nn _ _ (h'.trans w)
    · cash
    · exact shrink_anti h'
  rw [← q.energy_step b r (h'.trans w)] at m
  have fine : q.energy b 0 ≤ q.energy a 0 := mul_le_mul_of_nonneg_right l (sq_nonneg _)
  have low := q.energy_anti b (by cash : 0 ≤ r) (h'.trans w)
  have high := q.energy_anti b (show r+1 ≤ K by cash) w
  have d : q.e c K * shrinkBy K ^ 2 ≤ q.energy b K := mul_le_mul_of_nonneg_right t (sq_nonneg _)
  cash only [m,fine,low,high,d,q.gap_eq a K]

omit hk in
theorem has_root (a : scl.R) (h : 0 ≤ a) : ∃ z : scl.R, 0 ≤ z ∧ z^2 = a :=
  ⟨a.sqrt,a.sqrt_props.1,a.sqrt_props.2.trans (max_eq_left h)⟩

theorem small_prelude (s : scl.R) (sp : 0 ≤ s)
    (budget : q.bag (slot (k+1)) (k+1) ≤ s^2) :
    q.nudge (slot (k+1)) (slot (k+1)+kTop) ≤ s * R^7 := by
  let K := k+1
  let a := slot K
  let c := a+kTop
  have w : K ≤ kTop := by cash
  have low (r j) (hj : j ≤ kTop) : q.e (a+j) r ≤ q.e a r := by
    nth_rw 2 [← add_zero a]; exact q.e_pre k hk _ (by cash) hj
  have d := low K kTop le_rfl
  obtain ⟨z,p,m⟩ := has_root (q.gap a K + q.e a K - q.e c K)
    (by cash [q.gap_nn a K w])
  have move (j) (hj : j < kTop) : q.nudge (a+j) (a+j+1) ≤ z := by
    rcases q.prelude k hk j hj with ⟨_,u⟩|⟨_,u⟩
    · have h : k-j < K := by cash
      have g := q.fine_to_raw a (a+j) c _ _ h w (low _ _ hj.le)
        (q.e_pre k hk _ hj.le le_rfl)
      rw [q.step_eq _ _ (h.le.trans w)] at g
      unfold nudge
      cash only [m,p,g,u.movement,(q.frame (a+j)).miss_sq (q.tap (k-j))]

    · unfold nudge
      have b : (q.frame (a+j)).step 0 = 0 := by
        simp [Curve.step, Curve.e,V.self]
      cash only [u.movement,p,b,(q.frame (a+j)).miss_sq 0]
  have path := pay mod_top (fun j => q.nudge a (a+j)) (by legal) (-z)
    (fun j h => by rw [← add_assoc]; cash only [q.nudge_triangle a (a+j) (a+j+1),move j h])
  rw [add_zero,nudge_self] at path
  have rate := q.slope a c K w sp ((q.bag_step a K).trans budget)
  have b : z^2 ≤ q.gap a K + (4*s*q.nudge a c + 2*s^2) := by cash only [m,rate]
  have rk : scl.res kTop ≤ R/10 := by rtrop [bounds]
  have y : z ≤ 4*s*R^6 := by
    have mv : q.nudge a c ≤ z * R^6 / 10 := by
      have rk2 : scl.res kTop ≤ R^6/10 := by rtrop [bounds]
      cash only [rk2,p,path]
    have zz : z^2 ≤ 3*(s*R^6)^2 + s*R^6*z := by
      cash (expand:=16) only [mv,b,p,sp,budget,q.bag_gap a K,show 2 ≤ 2 * R^12 by rtrop [bounds]]
    cash only [zz,p,sp,z - s*R^6]
  cash only [path,p,y,sp,rk]

end Drift.Movie
end OAI.NumberTheory.RankCircuits.Ramp
