module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.MBd

/-!
# Smoothing between opposite time signs

Estimate by a Sylvester bound, gaining one derivative per commutator
with time momentum. We need localization to disjoint cones as exact
support, not just principal symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Cross

set_option autoImplicit false

noncomputable section
section
open scoped FilterAll
open Micro RM Ultra
open RM.MatOp (diag_mul_get mul_diag_get)

abbrev Key := CIdx × WaveIx
abbrev Op := COp WaveIx WaveIx

variable [JointAPI]

lemma sense_eq : senseOp = MatOp.diag (fun p : Key => (p.2.1.val : ℂ)) := by
  joint_norm
  exact cjoint_right (fun s _ _ => s.val)

def cross (X : Op) := senseOp ⊚ X - X ⊚ senseOp

lemma cross_get (X : Op) (q p : Key) :
    (cross X).get q p = ((q.2.1.val : ℂ) - p.2.1.val) * X.get q p := by
  rw [cross, sense_eq, MatOp.sub_get, diag_mul_get, mul_diag_get]
  ring

lemma sense_bound (w : Wt Key) : MBd w w senseOp 1 := by
  rw [sense_eq]
  exact MBd.diag zero_le_one fun _ => by rw [Complex.norm_real, Real.norm_eq_abs, Sense.abs_val,
    one_mul, mul_one]

section
variable [Period]

/- Use a modified weight majorizing frequency everywhere, and
exactly signed temporal frequency (up to the constant 8) on the
good region. This lets us apply a global Sylvester inequality. -/

def center (p : Key) := 8 * p.2.1.val * tau p.1.1
def speed : Wt Key := ⟨fun p => max (lam p.1) (center p), fun _ =>
  (lam_pos _).trans_le (le_max_left ..)⟩

def Fast (p : Key) := lam p.1 ≤ center p
def Sharp (X : Op) := ∀ q p, X.get q p ≠ 0 → Fast q ∧ Fast p

omit [JointAPI] in
lemma speed_le : full (1/2) ≤ speed.rpow (1/2) :=
  fun p => Real.rpow_le_rpow (lam_pos _).le (le_max_left ..) (by norm_num)

end

variable [RoughAPI]
section
variable [HPeriod] [UIdx]

omit [JointAPI] in
lemma ad_get (X : Op) (q p : Key) :
    (timeProbe.ad X).get q p = ((tau p.1.1 : ℂ) - tau q.1.1) * X.get q p := by
  rw [Probe.ad, timeProbe, Probe.op_omegaProbe, omegaOp_time, frameOp_zero, MatOp.smul_mul,
    MatOp.mul_smul, MatOp.sub_get, MatOp.smul_get, MatOp.smul_get, diag_mul_get, mul_diag_get]
  simp only [smul_eq_mul]
  linear_combination ((tau q.1.1 : ℂ) - tau p.1.1) * X.get q p * Complex.I_sq

omit [JointAPI] in
lemma Sharp.ad {X : Op} (hx : Sharp X) : Sharp (timeProbe.ad X) := by
  intro q p h
  rw [ad_get, mul_ne_zero_iff] at h
  exact hx q p h.2

/-- If q,p have opposite signs, `speed q + speed p` gives the
difference of temporal frequencies (times a row factor) on the
support. If not, the cross-term vanishes anyway. -/
lemma step {X : Op} (hx : Sharp X) {s t c : ℝ}
    (hy : MBd (full (s+1/2)) (full (t-1/2)) (cross (timeProbe.ad X)) c) :
    MBd (full s) (full t) (cross X) (4*c) := by
  have eqn (q p : Key) :
      ((speed q : ℂ) + speed p) * (cross X).get q p =
        ((-8 : ℝ) • (senseOp ⊚ cross (timeProbe.ad X))).get q p := by
    rw [cross_get, MatOp.smul_get, sense_eq, diag_mul_get, cross_get, ad_get,
      Complex.real_smul]
    by_cases h : X.get q p = 0
    · simp [h]
    obtain ⟨a,b⟩ := hx q p h
    change lam q.1 ≤ _ at a
    change lam p.1 ≤ _ at b
    change ((max (lam q.1) (center q) : ℝ) + ((max (lam p.1) (center p) : ℝ) : ℂ)) * _ = _
    rw [max_eq_right a, max_eq_right b]
    unfold center
    cases q.2.1 <;> cases p.2.1 <;> simp only [Sense.val] <;> push_cast <;> ring
  have z := (((sense_bound _).mul hy).rsmul _).sylvester _ _ eqn
  norm_num at z
  rw [show 4*c = 8*c/2 by ring]
  refine z.wmono ?_ ?_
  · rw [SobWt.add, div_le_iff_le_mul]
    gcongr
    exact speed_le
  · conv_lhs => rw [← sub_add_cancel t (1/2), SobWt.add]
    gcongr
    exact speed_le

end

lemma iterate [HPeriod] {A : Hy ℝ} {X : Hy Op} (n : ℕ)
    (hx : Rough .base A 0 .F .F X) (hs : Ev (Sharp X)) :
    Shift .base A (-n) .F .F (cross X) := by
  induction n generalizing X with
  | zero =>
    have h : Shift .base 1 0 .F .F senseOp := by
      refine ⟨fun t => ?_⟩
      rw [add_zero]
      exact RMB.of_mbd (.of_forall (sense_bound _))
    have h₁ := h.mul hx.shift
    have h₂ := hx.shift.mul h
    simp only [zero_add, one_mul, mul_one] at h₁ h₂
    rw [Nat.cast_zero, neg_zero]
    exact h₁.sub h₂
  | succ n ih =>
    refine ⟨fun t => ?_⟩
    have h := hx.ad (valid_omegaProbe .time)
    rw [Probe.gain_omegaProbe, sub_zero] at h
    obtain ⟨c,hc,hA⟩ := (ih h (hs.mono Sharp.ad)).omb
      (show (t - 1/2) + -n ≤ (t + -↑(n+1)) + 1/2 by push_cast; linarith only)
    refine ⟨4*c, filter_all _ => step ¡hs ¡hc, ?_⟩
    simpa only [one_mul] using ((Budget.base.of_bound (Bound.const 4)).mul hA)

/-! ## Application: both ends of B are in the cones; Π−B is block diagonal -/

section
omit [RoughAPI]
section
variable [Period]

lemma fast_of_cone {q p : Key} (h : (coneCut 0.02).get q p ≠ 0) : Fast p := by
  joint_norm at h
  obtain ⟨_, _, _, k, _, hk⟩ := cjoint_support _ h
  simp only [ne_eq, ite_eq_right_iff] at hk
  have u : coneOK 0.02 p.2.1 p.1.1 (waveFreq (S3.deg p.1.2) k) := by tauto
  have l : slam p.1.2 ≤ 2 * waveFreq (S3.deg p.1.2) k := by
    unfold slam
    exact_mod_cast (show S3.deg p.1.2 + 1 ≤ 2 * waveFreq (S3.deg p.1.2) k by unfold waveFreq; omega)
  let t := p.2.1.val * tau p.1.1
  have b : slam p.1.2 ≤ 3 * t := by
    linarith only [l, (abs_le.mp u).1, slam_pos p.1.2]
  have e : t^2 = tau p.1.1 ^ 2 := by
    unfold t
    rw [mul_pow, ← sq_abs p.2.1.val, Sense.abs_val, one_pow, one_mul]
  unfold Fast center
  rw [mul_assoc]
  change lam p.1 ≤ 8 * t
  apply le_of_sq_le_sq _ (by linarith only [b, slam_pos p.1.2])
  rw [lam_sq, ← e]
  nlinarith only [sq_nonneg t, pow_le_pow_left₀ (slam_pos _).le b 2]

lemma sharp_of_cone {X : Op} (d : X† = X) (h : X ⊚ coneCut 0.02 = X) : Sharp X := by
  have k {q p : Key} (a : X.get q p ≠ 0) : Fast p := by
    by_contra hf
    have z : (coneCut 0.02).col p = 0 :=
      funext fun _ => not_ne_iff.mp (fun g => hf (fast_of_cone g))
    rw [← h, MatOp.mul_get, z, map_zero, Pi.zero_apply] at a
    exact a rfl
  intro q p a
  refine ⟨k (q := p) ?_, k a⟩
  rw [← d, MatOp.dag_get] at a
  exact fun g => a (by rw [g, map_zero])

end

def Block (X : Op) := senseOp ⊚ X = X ⊚ senseOp

omit [JointAPI] in
lemma Block.sub {X Y} (hx : Block X) (hy : Block Y) : Block (X - Y) := by
  unfold Block; rw [MatOp.mul_sub, MatOp.sub_mul, hx, hy]

lemma Block.mul {X Y} (hx : Block X) (hy : Block Y) : Block (X ⊚ Y) := by
  unfold Block at *
  rw [sense_eq] at *
  rw [← MatOp.diag_mul_assoc, hx, MatOp.mul_diag_assoc, hy, MatOp.mul_assoc_diag]

lemma Block.csp (f) : Block (csp f) := by
  unfold Block
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _

lemma Block.of_sense {X : Op}
    (hp : X ⊚ senseCut .pos = senseCut .pos ⊚ X)
    (hn : X ⊚ senseCut .neg = senseCut .neg ⊚ X) : Block X := by
  have e : senseOp = senseCut .pos - senseCut .neg := by
    joint_norm
    exact cjoint_congr fun s _ _ _ _ => by cases s <;> simp [Sense.val]
  unfold Block
  rw [e, MatOp.mul_sub, MatOp.sub_mul, hp, hn]

omit [JointAPI] in
lemma add_cross {X} (hx : Block X) (Y : Op) : cross (X + Y) = cross Y := by
  unfold cross; rw [MatOp.mul_add, MatOp.add_mul, hx, add_sub_add_left_eq_sub]

end

variable [Request] [Design] [Scene] [Kit] [KitBasic] [KitCost]

lemma gain (t : ℝ) : Shift .base kitSize t .F .F (cross opB) := by
  obtain ⟨n,h⟩ := exists_nat_gt (-t)
  exact (iterate n KitCost.b (filter_all _ =>
    sharp_of_cone ¡KitBasic.b_dag ¡KitBasic.b_cone)).order (neg_le.mp h.le)

public theorem makeKitCross : KitCross where
  b := gain
  pi t := by
    apply (gain t).congr
    change Ev (cross opB = cross opPi)
    filter_upwards [KitBasic.pi_eq, KitBasic.h_sense .pos, KitBasic.h_sense .neg] with _ e hp hn
    have w : Block wideCut := .csp _
    have h : Block wideShift :=
      w.mul (((Block.of_sense hp hn).sub (.csp _)).mul w)
    rw [e, add_cross ((show Block opD from .csp _).sub h)]

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Cross.makeKitCross

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Cross
