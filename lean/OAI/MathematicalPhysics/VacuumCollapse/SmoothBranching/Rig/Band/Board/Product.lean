module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board.Needle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Strings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Passage product estimates

Uniform estimates for the virtual multiplier along either peeling
half. The product decays like inverse-square, by comparison with
the hop velocity of a shadow full solution. We deduce uniform
Lipschitz estimates with the same weight; hence logarithmic
ratios have summable tails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open Hb _root_.Filter _root_.Set Recur Real
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-- Raw longitudinal recurrence residual with positive-time orientation
on an edge supplied in staying order. -/
def defect (r : Roll) (s : End) (x y : Q) := (pick s y x).1 - r.u (join s x y)

variable {p : Board} {r : Roll} {s : End} {x y : Q} {z z' : Edge}

namespace On
variable (h : p.On r)
include h

theorem multiplier_half (s) (hz : p.Local z) : 1/2 ≤ multiplier r s z := by
  cases s
  · exact h.m_half hz
  · exact (one_div_le (by norm_num) (inv_pos.mpr (h.m_pos hz))).mpr (by simpa using h.m_two hz)

theorem multiplier_pos (s) (hz : p.Local z) : 0 < multiplier r s z :=
  lt_of_lt_of_le (by norm_num) (h.multiplier_half s hz)

theorem tiny_angle (s) (hz : p.Local z) : ‖(send r s z).2‖ ≤ p.γ := by
  cases s
  · exact h.send_bd hz
  · exact h.rcv_bd hz

theorem longitudinal {x' y'} (hz : p.Local (join s x y)) (hz' : p.Local (join s x' y'))
    (d : defect r s x y = 0) :
    |α (recv r s (join s x y)) (y'-y) -
      multiplier r s (join s x y) * α (send r s (join s x y)) (x'-x)| ≤
      2*(|defect r s x' y'| + p.K * ‖join s x' y' - join s x y‖^2) := by
  have a :
      |(pick s y' x').1 - (pick s y x).1 - r.d (join s x y) (join s x' y' - join s x y)| ≤
       |defect r s x' y'| + p.K * ‖join s x' y' - join s x y‖^2 := by
    refine le_trans (b := |defect r s x' y'| + |r.u _ - r.u _ - r.d _ _|)
      ?_ (add_le_add le_rfl (h.taylor hz' hz))
    unfold defect at *
    rw [sub_eq_zero.mp d]
    simp only [sub_sub]
    exact abs_sub_le _ _ _
  rw [h.formula hz,add_comm,←sub_sub] at a
  cases s
  · exact a.trans (le_mul_of_one_le_left ((abs_nonneg _).trans a) (by norm_num))
  · have b {m v w e : ℝ} (hm : 1/2 ≤ m) (g : |w - m*v| ≤ e) :
        |v - m⁻¹*w| ≤ 2*e := by
      have hn : 0 < m := by rarith [hm]
      rw [abs_sub_comm]
      refine (mul_le_mul_iff_right₀ hn).mp ?_
      rw [←abs_of_pos hn, ←abs_mul]
      rw [abs_of_pos hn,mul_sub,mul_inv_cancel_left₀ hn.ne']
      rarith [g,hm*((abs_nonneg _).trans g)]
    exact b (h.m_half hz) a

end On

theorem log_gap {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |log a - log b| * c ≤ |a-b| := by
  have g {a b} (ha : c ≤ a) (hb : c ≤ b) (hle : b ≤ a) :
      |log a - log b| * c ≤ |a-b| := by
    have ha' := hc.trans_le ha
    have hb' := hc.trans_le hb
    refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb' hle)),←log_div ha'.ne' hb'.ne']
    exact (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos ha' hb')) hb'.le).trans
      (by rw [sub_mul,div_mul_cancel₀ _ hb'.ne',one_mul]; exact le_abs_self _)
  rcases le_total b a with h|h
  · exact g ha hb h
  · rw [abs_sub_comm,abs_sub_comm a]
    exact g hb ha h

theorem On.log_mul_lip (h : p.On r) (s) (hz : p.Local z) (hz' : p.Local z') :
    |log (multiplier r s z) - log (multiplier r s z')| ≤ 2*p.K * ‖z-z'‖ := by
  have g : |log (r.m z) - log (r.m z')| ≤ 2*p.K * ‖z-z'‖ := by
    rarith [(log_gap (by norm_num) (h.m_half hz) (h.m_half hz')).trans (h.m_lip hz hz')]
  cases s
  · exact g
  · simpa only [multiplier,pick,log_inv,←neg_sub',abs_neg]

def W (n) := weight n ^ 2

theorem W_pos (n) : 0 < W n := pow_pos (weight_pos n) _
@[simp] theorem W_zero : W 0 = 1 := by simp [W,weight]

theorem W_anti : Antitone W := by
  intro m n h
  unfold W weight
  gcongr

theorem W_succ (n) : W n ≤ 4*W (n+1) := by
  rw [show (4:ℝ) = 2^2 by norm_num,W,W,←mul_pow]
  refine pow_le_pow_left₀ (weight_pos _).le ?_ _
  rw [weight,weight,←one_div,←div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rarith [Nat.cast_nonneg (α := ℝ) n]

variable {q c : Track} {k : ℤ}

theorem Tail.defect (h : p.Tail r s k q) (n) :
    defect r s (spot s k q n) (spot s k q (n+1)) = 0 := by
  apply sub_eq_zero.mpr
  cases s
  · have g := h.fst (n+1)
    rw [←h.next] at g
    exact eq_sub_of_add_eq' (congrArg Prod.fst g.symm)
  · exact eq_sub_of_add_eq' (congrArg Prod.fst (h.fst n).symm)

def dv (s k c n) := spot s k c (n+1) - spot s k c n
def speed (r s k c n) := |α (point r s k c n) (dv s k c n)|

namespace Trail
variable (h : p.Trail r s k q c)
include h

theorem center : p.Tail r s k c := by
  refine Trail.orbit (c := c) { h with
    sol := h.full.mono (subset_univ _)
    close := fun n => ?_
    closer := fun _ => ?_ }
  · rw [sub_self,norm_zero]
    have := p.height0
    have := p.fade_pos n
    positivity
  · simp only [sub_self,abs_zero]
    exact div_nonneg p.height0.le (by norm_num)

theorem dv_le (n) : ‖dv s k c n‖ ≤ p.S.C * |(dv s k c n).1| :=
  h.full_lip h.full h.full ..

theorem speed_bounds (n) :
    |(dv s k c n).1|/2 ≤ speed r s k c n ∧ speed r s k c n ≤ 2*|(dv s k c n).1| := by
  have he := dot_le (x := (point r s k c n).2) (h.tiny_angle s (h.center.loc n))
    ((norm_snd_le _).trans (h.dv_le n))
  unfold speed
  rw [α_apply]
  have e := abs_abs_sub_abs_le_abs_sub ((dv s k c n).1 - (point r s k c n).2 ⬝ᵥ (dv s k c n).2)
    (dv s k c n).1
  rw [sub_right_comm,sub_self,zero_sub,abs_neg] at e
  constructor <;> rarith [abs_le.mp (e.trans he),p.soft1 * abs_nonneg (dv s k c n).1,
    abs_nonneg (dv s k c n).1]

theorem step_bounds (n) :
    p.lb * (clock s k c n * clock s k c (n+1)) ≤ |(dv s k c n).1| ∧
    |(dv s k c n).1| ≤ p.ub * (clock s k c n * clock s k c (n+1)) := by
  have a := h.moves.step n ((abs_of_pos (h.pos n)).trans_le (h.bd n))
  have hn := (mul_pos p.lb0 (mul_pos (h.pos n) (h.pos (n+1)))).trans_le a.1
  rw [dv,Prod.fst_sub,abs_sub_comm,←abs_signed_sub s,spot,spot,←clock,←clock,abs_of_pos hn]
  exact a

theorem dv_diff (n) :
    |speed r s k c (n+1) - multiplier r s (pair s k c n) * speed r s k c n| ≤
      2*p.K * ‖pair s k c (n+1) - pair s k c n‖^2 := by
  have a := h.longitudinal (h.center.loc n) (h.center.loc (n+1)) (h.center.defect n)
  rw [h.center.defect (n+1),abs_zero,zero_add,←pair,h.center.next,←mul_assoc 2] at a
  unfold speed
  rw [←abs_of_pos (h.multiplier_pos s (h.center.loc n)),←abs_mul]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans a

end Trail

theorem sum_W : Summable W := by
  unfold W weight
  simpa [inv_pow] using (summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))

theorem exists_cloth (p : Board) : ∃ C : ℝ, 0 < C ∧ ∀ n, p.fade n ≤ C*W n := by
  obtain ⟨B,hB⟩ := (p.fade_pow 2).bddAbove_range
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right ..),fun n => ?_⟩
  rw [W,weight,inv_pow,←div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact (hB (mem_range_self n)).trans (le_max_left ..)

/-- Constants depend on the subcone. -/
structure Zone (p : Board) where
  s : End
  a : ℝ
  pos : 0 < a

namespace Zone

variable (b : Zone p)

def box : Set Q := {x | x ∈ p.cone b.s ∧ b.a < signed b.s x.1}

def floor := ((b.a/2)⁻¹ + p.ub)⁻¹
def cap (_ : Zone p) := 2*p.height + p.lb⁻¹

theorem floor_pos : 0 < b.floor :=
  inv_pos.mpr (add_pos (inv_pos.mpr (half_pos b.pos)) p.ub0)
theorem cap_pos : 0 < b.cap :=
  add_pos (mul_pos (by norm_num) p.height0) (inv_pos.mpr p.lb0)

def low := p.lb*b.floor^2/8
def high := 2*p.ub*b.cap^2

theorem low_pos : 0 < b.low := by
  unfold low
  have := p.lb0
  have := b.floor_pos
  positivity

theorem high_pos : 0 < b.high := by
  unfold high
  have := p.ub0
  have := b.cap_pos
  positivity

structure Run (r : Roll) (x : Q) : Prop extends p.Runs r b.s x where
  above : b.a < signed b.s x.1

theorem run (h : p.Good r) (hx : x ∈ b.box) : b.Run r x := ⟨h.runs hx.1,hx.2⟩

structure Shadow (r : Roll) (x : Q) (c : Track) : Prop
    extends p.Trail r b.s 0 (p.path r b.s x) c where
  above : b.a/2 ≤ clock b.s 0 c 0

abbrev time (c : Track) := clock b.s 0 c
abbrev vel (r c) := speed r b.s 0 c

variable {b}

theorem Run.shadow (h : b.Run r x) : ∃ c, b.Shadow r x c :=
  let ⟨c,g,e⟩ := h.trail
  ⟨c,g,by rw [clock_zero]; rarith [e,h.above]⟩

namespace Shadow
variable (h : b.Shadow r x c)
include h

theorem lower (n) : b.floor * weight n ≤ b.time c n := by
  rw [weight,←div_eq_mul_inv,div_le_iff₀' (by positivity)]
  refine le_trans ?_ (h.moves.envelopes h.init h.high n).1
  unfold floor
  have := h.init
  have := p.ub0
  have := b.pos
  gcongr
  exact h.above

theorem mono_next (n) : clock b.s 0 c (n+1) ≤ clock b.s 0 c n := by
  have g := (h.moves.step n ((abs_of_pos (h.pos n)).trans_le (h.bd n))).1
  exact sub_nonneg.mp ((mul_pos p.lb0 (mul_pos (h.pos n) (h.pos (n+1)))).le.trans g)

theorem vel_high (n) : b.vel r c n ≤ b.high * W n := by
  have g := mul_le_mul (h.upper n) ((h.mono_next n).trans (h.upper n)) (h.pos _).le
    ((h.pos n).le.trans (h.upper n))
  unfold vel high W cap
  rarith [p.ub0*g,(h.speed_bounds n).2,(h.step_bounds n).2]

theorem vel_low (n) : b.low * W n ≤ b.vel r c n := by
  have g := mul_le_mul ((h.lower (n+1)).trans (h.mono_next n)) (h.lower (n+1))
    (mul_pos b.floor_pos (weight_pos _)).le (h.pos _).le
  unfold time at g
  have a := W_succ n
  unfold W at a
  unfold vel low W
  rarith [p.lb0*g,(h.speed_bounds n).1,(h.step_bounds n).1,
    p.lb0 * sq_nonneg b.floor * a]

theorem dv_bd (n) : ‖dv b.s 0 c n‖ ≤ 2*p.S.C*b.high*W n := by
  have v := h.vel_high n
  unfold vel at v
  rarith [h.dv_le n,p.S.C0*(h.speed_bounds n).1,p.S.C0*v]

theorem pair_bd (n) : ‖pair b.s 0 c (n+1) - pair b.s 0 c n‖ ≤ 2*p.S.C*b.high*W n := by
  rw [pair,pair,join_sub]
  have := p.S.C0
  have := b.high_pos
  exact (join_bd ..).trans (max_le (h.dv_bd n) ((h.dv_bd (n+1)).trans
    (mul_le_mul_of_nonneg_left (W_anti n.le_succ) (by positivity))))

theorem vel_pos (n) : 0 < b.vel r c n :=
  (mul_pos b.low_pos (W_pos n)).trans_le (h.vel_low n)

theorem log_vel (n) :
    |(log (b.vel r c (n+1)) - log (b.vel r c n)) -
      log (multiplier r b.s (pair b.s 0 c n))| ≤
      8*p.K*(2*p.S.C*b.high)^2/b.low * W n := by
  let M := multiplier r b.s (pair b.s 0 c n)
  have m : 1/2 ≤ M := h.multiplier_half _ (h.center.loc n)
  rw [sub_sub,add_comm (log _),←log_mul (show 0 < M by rarith [m]).ne' (h.vel_pos n).ne']
  have a : b.low * W n/4 ≤ b.vel r c (n+1) := by
    rarith [b.low_pos*W_succ n,h.vel_low (n+1)]
  have e : b.low * W n/4 ≤ M*b.vel r c n := by rarith [m*h.vel_pos n,h.vel_low n,h.vel_pos n]
  have hz := div_pos (mul_pos b.low_pos (W_pos n)) (by norm_num : (0:ℝ) < 4)
  refine (mul_le_mul_iff_left₀ hz).mp ((log_gap hz a e).trans ((h.dv_diff n).trans ?_))
  have := p.K0
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.pair_bd n) 2)
    (by positivity)) ?_
  rarith [div_mul_cancel₀ (8*p.K*(2*p.S.C*b.high)^2) b.low_pos.ne' * (W n)^2]

end Shadow

theorem exists_error (b : Zone p) : ∃ C, 0 < C ∧ ∀ {r x c}, b.Shadow r x c →
    ∀ n, |(log (b.vel r c (n+1)) - log (b.vel r c n)) -
      log (p.mulN r b.s n x)| ≤ C * W n := by
  obtain ⟨A,a,av⟩ := p.exists_cloth
  have := p.height0
  have := p.S.C0
  have := p.K0
  have := b.high_pos
  have := b.low_pos
  let F := 16*p.S.C^2*p.height*A
  have f : 0 < F := by unfold F; positivity
  refine ⟨8*p.K*(2*p.S.C*b.high)^2/b.low + 2*p.K*F, by positivity, ?_⟩
  intro r x c h n
  have g (m) (hm : n ≤ m) : ‖p.posn r b.s m x - spot b.s 0 c m‖ ≤ F * W n := by
    rw [show F = _ from rfl,mul_assoc _ A]
    exact (h.close m).trans (mul_le_mul_of_nonneg_left ((av m).trans
      (mul_le_mul_of_nonneg_left (W_anti hm) a.le)) (by positivity))
  rw [add_mul]
  refine (abs_sub_le ..).trans (add_le_add (h.log_vel n) ?_)
  rw [abs_sub_comm,mul_assoc _ F]
  refine (h.log_mul_lip _ (h.orbit.loc n) (h.center.loc n)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [pair,pair,join_sub]
  exact (join_bd ..).trans (max_le (g _ le_rfl) (g _ n.le_succ))

theorem exists_log_gap (b : Zone p) : ∃ D, ∀ {r x}, b.Run r x →
    ∀ n, |log (p.M r b.s n x) - log (W n)| ≤ D := by
  obtain ⟨C,cp,e⟩ := b.exists_error
  refine ⟨C*(∑' n, W n) + log b.high - log b.low,?_⟩
  intro r x h n
  obtain ⟨c,g⟩ := h.shadow
  let f (n) := log (b.vel r c n) - log (p.M r b.s n x)
  have y : |f n - f 0| ≤ C*(∑' n, W n) := by
    rw [←Finset.sum_range_sub f]
    have e' (i) : |f (i+1) - f i| ≤ C*W i := by
      unfold f
      rw [p.M_succ,log_mul (h.M_pos i).ne' (h.mul_pos i).ne']
      convert e g i using 2
      abel
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => e' i)).trans ?_)
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_W.sum_le_tsum _ (fun i _ => (W_pos i).le)) cp.le
  have hi (i) := log_le_log (g.vel_pos i) (g.vel_high i)
  have lo (i) := log_le_log (mul_pos b.low_pos (W_pos i)) (g.vel_low i)
  simp only [log_mul b.high_pos.ne' (W_pos _).ne'] at hi
  simp only [log_mul b.low_pos.ne' (W_pos _).ne'] at lo
  simp only [f,p.M_zero,log_one] at y
  rw [abs_le]; constructor <;> rarith [hi n,hi 0,lo n,lo 0,abs_le.mp y,show log (W 0) = 0 by simp]

theorem product (b : Zone p) :
    ∃ C, 0 < C ∧ ∀ {r x}, b.Run r x →
      ∀ n, p.M r b.s n x ≤ C*W n ∧ W n ≤ C*p.M r b.s n x := by
  obtain ⟨D,f⟩ := b.exists_log_gap
  refine ⟨_,exp_pos D,?_⟩
  intro r x h n
  obtain ⟨a,c⟩ := abs_le.mp (f h n)
  rw [←exp_log (W_pos n), ←exp_log (h.M_pos n), ←exp_add, ←exp_add]
  constructor <;> exact exp_le_exp.mpr (by rarith [a,c])

end Zone

/-! ## Oriented stability -/

def slip (r : Roll) (s : End) (x y z : Q) :=
  (recv r s (join s x y)).2 - (send r s (join s y z)).2

def track (v : ℕ → Q) : Track := fun i => v i.natAbs

@[simp] theorem track_eq (s : End) (v) (n) : track v (s.reach 0 n) = v n := by
  cases s <;> simp [track,End.reach]

private theorem du_eq (r) {i : ℤ} (hi : ‖q i‖ ≤ p.ρ/2) (hj : ‖q (i+1)‖ ≤ p.ρ/2) :
    (p.ops r).du q i = (q (i+1)).1 - r.u (q i,(q (i+1)).2) := by
  have e := p.clipE_eq (edge_norm hi hj)
  rw [edge] at e
  rw [Ops.du]
  simp only [ops,e]
  abel

private theorem dx_eq (r) {I i} (hm : Recur.Inner I i)
    (hj : ‖q (i-1)‖ ≤ p.ρ/2) (hi : ‖q i‖ ≤ p.ρ/2) (hk : ‖q (i+1)‖ ≤ p.ρ/2) :
    (p.ops r).dx I q i = r.rcv (q (i-1),(q i).2) - r.send (q i,(q (i+1)).2) := by
  have e := p.clipE_eq (edge_norm hj (by rwa [sub_add_cancel]))
  rw [edge,sub_add_cancel] at e
  have e' := p.clipE_eq (edge_norm hi hk)
  rw [edge] at e'
  rw [Ops.dx,ite_eq_left hm]
  simp only [ops,e,e',p.clipX_eq ((norm_snd_le _).trans hi)]
  abel

def band (p : Board) (n m : ℕ) := exp (p.S.σ * |(m:ℝ) - n|)

theorem band_pos (p : Board) (n m) : 0 < p.band n m := exp_pos _
theorem band_eq (p : Board) (s : End) (n m) :
    p.band n m = w p.S.σ (s.reach 0 n) (s.reach 0 m) := by
  unfold band w steps
  cases s
  · simp [End.reach]
  · simp only [End.reach,zero_sub]
    push_cast
    rw [neg_sub_neg,abs_sub_comm]

@[simp] theorem band_self (p : Board) (n) : p.band n n = 1 := by simp [band]

theorem fade_band (p : Board) (n) : p.fade n * p.band n 0 = 1 := by
  rw [fade,band,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),
    ←exp_add,neg_mul,neg_add_cancel,exp_zero]

namespace Runs
variable (h : p.Runs r s x)
include h

theorem stable {v : ℕ → Q} (hv : ∀ m, ‖v m‖ ≤ p.ρ/2) {n B}
    (ha : |α (p.dir r s n x) (v n - p.posn r s n x)| ≤ B)
    (he : ‖v 0 - x‖ ≤ B*p.band n 0)
    (hd : ∀ m i, m ≤ i → i ≤ m+1 → |defect r s (v m) (v (m+1))| ≤ B*p.band n i)
    (hf : ∀ m, ‖slip r s (v m) (v (m+1)) (v (m+2))‖ ≤ B*p.band n (m+1)) :
    ∀ m, ‖v m - p.posn r s m x‖ ≤ 2*p.S.C*B*p.band n m := by
  let d := v n - p.posn r s n x
  let A := B + 2*p.γ*‖d‖
  have ab : B ≤ A :=
    le_add_of_nonneg_right (mul_nonneg (by have := p.γ0; positivity) (norm_nonneg _))
  have f : |(track v (s.reach 0 n)).1 - (p.path r s x (s.reach 0 n)).1| ≤ A := by
    rw [track_eq]
    change |d.1| ≤ _
    rw [←sub_add_cancel d.1 ((p.dir r s n x).2 ⬝ᵥ d.2)]
    exact (abs_add_le ..).trans
      (add_le_add ha (dot_le (h.tiny_angle s (h.loc n)) (norm_snd_le d)))
  have sol := h.sol s x
  have g (m) : ‖v m - p.posn r s m x‖ ≤ p.S.C*A*p.band n m := by
    rw [p.band_eq s,←track_eq s v m]
    refine (h.recurs.stability (Ops.ord_tail ..) (reach_mem s 0 n) p.S.σ_mem le_rfl f ?_ ?_ _
      (reach_mem ..)).1
    · intro i hi hj
      rw [sol.du hi hj,sub_zero,du_eq r (hv _) (hv _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ab w_pos.le)
      cases s
      · obtain ⟨l,rfl⟩ := (mem_tail_iff.mp hi).exists_reach
        rw [←up,track_eq,track_eq,←band_eq]
        exact hd l l le_rfl (by omega)
      · obtain ⟨l,hl⟩ := (mem_tail_iff.mp hj).exists_reach
        rw [hl,add_right_cancel (hl.trans (down 0 l).symm),track_eq,track_eq,←band_eq]
        exact hd l (l+1) (by omega) le_rfl
    · intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ab w_pos.le)
      by_cases hm : Recur.Inner (tail s 0) i
      · rw [sol.dx hi hm,sub_zero,dx_eq r hm (hv _) (hv _) (hv _)]
        obtain ⟨l,rfl⟩ := (mem_tail_iff.mp hi).exists_reach
        cases l with
        | zero => exact (((Ops.inner_tail hi).mp hm) (s.reach_zero 0)).elim
        | succ l =>
          cases s
          · rw [←up,sub_eq_of_eq_add (up 0 l),track_eq,track_eq,track_eq,←band_eq]
            exact hf l
          · rw [down,sub_eq_of_eq_add (down 0 (l+1)).symm,track_eq,track_eq,track_eq,←band_eq,
              norm_sub_rev]
            exact hf l
      · rw [Ops.dx_of_not_inner _ _ hm,Ops.dx_of_not_inner _ _ hm]
        rw [Ops.inner_tail hi,not_ne_iff] at hm
        subst i
        rw [p.band_eq s, End.reach_zero] at he
        rw [h.path_zero]
        exact (norm_snd_le (v 0 - x)).trans he
  have d0 := g n
  rw [p.band_eq s,w_self,mul_one] at d0
  change ‖d‖ ≤ _ at d0
  have a : p.S.C*A ≤ 2*p.S.C*B := by
    unfold A at *
    rarith [d0,p.soft1*norm_nonneg d,norm_nonneg d]
  exact fun m => (g m).trans (mul_le_mul_of_nonneg_right a (p.band_pos ..).le)

theorem clean (n) :
    defect r s (p.posn r s n x) (p.posn r s (n+1) x) = 0 := h.orbit.defect n

theorem smooth (n) :
    slip r s (p.posn r s n x) (p.posn r s (n+1) x) (p.posn r s (n+2) x) = 0 :=
  sub_eq_zero.mpr (congrArg Prod.snd (h.orbit.next n))

theorem tiny (n) : ‖p.posn r s n x‖ ≤ p.ρ/4 :=
  let ⟨_,g,_⟩ := h.trail
  g.small (reach_mem ..)

theorem two (g : p.Runs r s y) (n) :
    ‖p.posn r s n y - p.posn r s n x‖ ≤
      2*p.S.C * (|α (p.dir r s n x) (p.posn r s n y - p.posn r s n x)| +
        ‖y-x‖ * p.fade n) := by
  let a := |α (p.dir r s n x) (p.posn r s n y - p.posn r s n x)|
  let b := ‖y-x‖ * p.fade n
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (p.fade_pos _).le
  have nn (i) := mul_nonneg (add_nonneg ha hb) (p.band_pos n i).le
  refine (h.stable (v := fun i => p.posn r s i y) (n := n) (B := a + b)
    (fun i => g.orbit.spot_small i) (le_add_of_nonneg_right hb) ?_ ?_ ?_ n).trans (by
      rw [band_self,mul_one])
  · rw [g.posn_zero,add_mul,show b = ‖y-x‖*p.fade n from rfl,mul_assoc,p.fade_band,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg ha (p.band_pos ..).le)
  · intro m i _ _
    rw [g.clean,abs_zero]
    exact nn _
  · intro m
    rw [g.smooth,norm_zero]
    exact nn _

theorem diff_two [CellAPI] [TailAPI] [EndAPI] [TransferAPI] (n v) :
    ‖fderiv ℝ (p.posn r s n) x v‖ ≤
      2*p.S.C * (|α (p.dir r s n x) (fderiv ℝ (p.posn r s n) x v)| +
        ‖v‖ * p.fade n) := by
  have t := (h.cd_posn n).differentiableAt_one.hasFDerivAt.lim v
    (c := fun x : ℝ => x) (tendsto_atTop_mono le_abs_self tendsto_id)
  have ta := (((α (p.dir r s n x)).continuous.tendsto _).comp t).abs
  refine le_of_tendsto_of_tendsto t.norm ((ta.add_const _).const_mul _) ?_
  have ty : Tendsto (fun z : ℝ => x + z⁻¹ • v) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero : Tendsto _ _ (𝓝 (0:ℝ))).smul_const v).const_add x
  filter_upwards [eventually_gt_atTop 0,ty.eventually h.eventually] with z hz g
  rw [norm_smul_of_nonneg hz.le,Function.comp_apply,map_smul,smul_eq_mul,abs_mul,abs_of_pos hz]
  refine (mul_le_mul_of_nonneg_left (h.two g n) hz.le).trans ?_
  rw [add_sub_cancel_left,norm_smul_of_nonneg (inv_pos.mpr hz).le,mul_left_comm z,
    mul_add z,mul_assoc z⁻¹,mul_inv_cancel_left₀ hz.ne']

theorem α_bound (n v) : |α (p.dir r s n x) v| ≤ 2*‖v‖ := by
  rw [α_apply]
  refine (abs_sub ..).trans ((add_le_add (norm_fst_le v)
    (dot_le (h.tiny_angle _ (h.loc n)) (norm_snd_le v))).trans ?_)
  rarith [p.soft0*norm_nonneg v,norm_nonneg v]

end Runs

namespace Zone
variable (b : Zone p)

theorem op : IsOpen b.box :=
  (p.cone_open b.s).inter (isOpen_lt continuous_const (show Continuous (fun x : Q => signed b.s x.1) by
    cases b.s
    · exact continuous_fst
    · exact continuous_fst.neg))

theorem convex : Convex ℝ b.box :=
  (p.cone_convex _).inter (by
    cases b.s
    · exact (convex_Ioi _).linear_preimage (LinearMap.fst ..)
    · exact (convex_Ioi _).linear_preimage (-LinearMap.fst ..))

variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]

theorem posn_lip : ∃ C > 0, ∀ {r}, p.Good r → ∀ n, ∀ {x}, x ∈ b.box → ∀ {y}, y ∈ b.box →
    ‖p.posn r b.s n y - p.posn r b.s n x‖ ≤ C * W n * ‖y-x‖ := by
  obtain ⟨A,a,f⟩ := b.product
  obtain ⟨B,c,g⟩ := p.exists_cloth
  have := p.S.C0
  refine ⟨2*p.S.C*(2*A+B),by positivity,?_⟩
  intro r h n x hx y hy
  refine b.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((b.run h hz).cd_posn n).differentiableAt_one.hasFDerivAt.hasFDerivWithinAt)
    ?_ hx hy
  intro z hz
  have k := b.run h hz
  have := W_pos n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => (k.diff_two n v).trans ?_)
  rw [k.contact,abs_mul,abs_of_pos (k.M_pos n)]
  have e := mul_le_mul (f k n).1 (k.α_bound 0 v) (abs_nonneg _) (by positivity)
  rarith [p.S.C0*e,p.S.C0*norm_nonneg v*g n]

theorem log_lip : ∃ C > 0, ∀ {r}, p.Good r → ∀ n, ∀ {x}, x ∈ b.box → ∀ {y}, y ∈ b.box →
    |log (p.mulN r b.s n y) - log (p.mulN r b.s n x)| ≤ C * W n * ‖y-x‖ := by
  obtain ⟨A,a,f⟩ := b.posn_lip
  have := p.K0
  refine ⟨2*p.K*A,by positivity,?_⟩
  intro r h n x hx y hy
  rw [mul_assoc (2*p.K) A,mul_assoc (2*p.K)]
  refine (h.log_mul_lip _ ((b.run h hy).loc n) ((b.run h hx).loc n)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [edgeN,edgeN,join_sub]
  refine (join_bd ..).trans (max_le (f h _ hx hy) ((f h _ hx hy).trans ?_))
  gcongr
  exact W_anti n.le_succ

end Zone

theorem exists_zone (hx : x ∈ p.cone s) (hy : y ∈ p.cone s) :
    ∃ b : Zone p, s = b.s ∧ x ∈ b.box ∧ y ∈ b.box := by
  obtain ⟨a,ha,h⟩ := exists_between (lt_min (p.cone_pos hx) (p.cone_pos hy))
  exact ⟨⟨s,a,ha⟩,rfl,⟨hx,(lt_min_iff.mp h).1⟩,hy,(lt_min_iff.mp h).2⟩

variable {ι : Type} {l : Filter ι} {R : ι → Roll}

theorem Family.log_mulN (h : p.Family l R r) (hx : x ∈ p.cone s)
    {X} (t : Tendsto X l (𝓝 x)) (n) :
    Tendsto (fun i => log (p.mulN (R i) s n (X i))) l (𝓝 (log (p.mulN r s n x))) := by
  have g := h.good.runs hx
  have tm : Tendsto (fun i => (R i).m (p.edgeN (R i) s n (X i))) l
      (𝓝 (r.m (p.edgeN r s n x))) :=
    ((continuous_id.clm_apply (continuous_const (y := along))).tendsto _).comp
    (((h.leg _ (r.box_atEdge (g.loc n))).fderiv_right (m := 0) (by decide)).tendsto.comp
      (tendsto_id.prodMk (h.atEdge (h.edgeN s n t))))
  apply Tendsto.log _ (g.mul_pos n).ne'
  cases s
  · exact tm
  · exact tm.inv₀ (g.m_pos (g.loc n)).ne'

section
variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]

theorem Runs.series (h : p.Runs r s x) (g : p.Runs r s y) :
    HasSum (fun n => log (p.mulN r s n x) - log (p.mulN r s n y))
      (log (p.lamp r s x) - log (p.lamp r s y)) := by
  obtain ⟨b,rfl,hx,hy⟩ := exists_zone h.mem g.mem
  obtain ⟨C,_,e⟩ := b.log_lip
  have ht := ((sum_W.mul_left C).mul_right ‖x-y‖).of_norm_bounded
    (f := fun n => log (p.mulN r b.s n x) - log (p.mulN r b.s n y))
    (fun n => e h.toGood n hy hx)
  have t := h.log_ratio g
  simp only [M,log_prod (fun i _ => (h.mul_pos i).ne'),log_prod (fun i _ => (g.mul_pos i).ne'),
    ←Finset.sum_sub_distrib] at t
  exact tendsto_nhds_unique ht.hasSum.tendsto_sum_nat t ▸ ht.hasSum

theorem Family.log_ratio (h : p.Family l R r)
    (hx : x ∈ p.cone s) (hy : y ∈ p.cone s)
    {X Y} (tx : Tendsto X l (𝓝 x)) (ty : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => log (p.lamp (R i) s (X i)) - log (p.lamp (R i) s (Y i))) l
      (𝓝 (log (p.lamp r s x) - log (p.lamp r s y))) := by
  rw [←((h.good.runs hx).series (h.good.runs hy)).tsum_eq]
  obtain ⟨b,rfl,ax,ay⟩ := exists_zone hx hy
  obtain ⟨C,hc,e⟩ := b.log_lip
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun i n => log (p.mulN (R i) b.s n (X i)) - log (p.mulN (R i) b.s n (Y i)))
    ((sum_W.mul_left C).mul_right (‖x-y‖+1))
    (fun n => (h.log_mulN hx tx n).sub (h.log_mulN hy ty n)) ?_).congr' ?_
  · filter_upwards [h.ev, tx.eventually (b.op.eventually_mem ax), ty.eventually (b.op.eventually_mem ay),
      (tx.sub ty).norm.eventually (ge_mem_nhds (lt_add_one _))] with i g u v w n
    exact (e g n v u).trans (mul_le_mul_of_nonneg_left w (mul_pos hc (W_pos n)).le)
  · filter_upwards [h.runs hx tx,h.runs hy ty] with i a c using (a.series c).tsum_eq

theorem ratio_stable (p : Board) : p.RatioStable := by
  intro _ _ _ _ h s x X hx t
  have a := p.anchor_mem s
  have e := (h.log_ratio hx a t tendsto_const_nhds).rexp
  rw [exp_sub,exp_log (h.good.runs hx).lamp_pos,exp_log (h.good.runs a).lamp_pos] at e
  refine e.congr' ?_
  filter_upwards [h.runs hx t] with i g
  rw [exp_sub,exp_log g.lamp_pos,exp_log (g.toGood.runs a).lamp_pos]
  rfl

end

/-! ## Parallel increments

We compare a moving increment with an increment based at the limit
point. Sending this comparison through the half-path operator only uses
second-order convergence of the leg off the vertex. In particular this
doesn't need higher uniform bounds.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Par (l : Filter ι) (c : ι → ℝ) (A B : ι → E) (z : E) (w : ι → E) : Prop where
  left : Tendsto A l (𝓝 z)
  right : Tendsto B l (𝓝 z)
  fixed : Tendsto w l (𝓝 z)
  diff : ∃ v, Tendsto (fun i => c i • (B i - A i)) l (𝓝 v) ∧
    Tendsto (fun i => c i • (w i - z)) l (𝓝 v)

namespace Par
variable {c : ι → ℝ} {A B w : ι → E} {z : E}
variable (h : Par l c A B z w)
include h

theorem prod {A' B' w' : ι → F} {z' : F} (h' : Par l c A' B' z' w') :
    Par l c (fun i => (A i,A' i)) (fun i => (B i,B' i)) (z,z') (fun i => (w i,w' i)) :=
  let ⟨_,a,b⟩ := h.diff
  let ⟨_,a',b'⟩ := h'.diff
  ⟨h.left.prodMk_nhds h'.left, h.right.prodMk_nhds h'.right, h.fixed.prodMk_nhds h'.fixed,
   _,a.prodMk_nhds a',b.prodMk_nhds b'⟩

theorem map {f : ι → E → F} {g} (t : TendsCAt 1 l f g z) :
    Par l c (fun i => f i (A i)) (fun i => f i (B i)) (g z) (fun i => g (w i)) :=
  let ⟨_,a,b⟩ := h.diff
  ⟨t.tendsto_apply h.left,t.tendsto_apply h.right,t.contDiffAt.continuousAt.tendsto.comp h.fixed,
    _,t.tendsto_smul_sub h.left h.right a,t.contDiffAt.tendsCAt.tendsto_smul_sub
      tendsto_const_nhds h.fixed b⟩

theorem error : Tendsto (fun i => c i • ((B i - A i) - (w i - z))) l (𝓝 0) := by
  obtain ⟨_,a,b⟩ := h.diff
  simp_rw [smul_sub _ (B _ - A _)]
  simpa only [sub_self] using a.sub b

theorem residual (hz : z = 0) (ha : ∀ᶠ i in l, A i = 0) (hw : ∀ᶠ i in l, w i = 0) :
    Tendsto (fun i => c i • B i) l (𝓝 0) :=
  h.error.congr' ((ha.and hw).mono (fun _ e => by simp [hz,e.1,e.2]))

theorem replace {V} (t : Tendsto V l (𝓝 z))
    (e : Tendsto (fun i => c i • (B i - V i)) l (𝓝 0)) :
    Par l c A V z w := by
  obtain ⟨v,a,b⟩ := h.diff
  refine ⟨h.left,t,h.fixed,v,?_,b⟩
  rw [←sub_zero v]
  refine (a.sub e).congr fun i => ?_
  rw [←smul_sub]
  congr 1
  abel

theorem bounds :
    ∃ D > (0:ℝ), ∀ᶠ i in l, ‖c i‖*‖B i - A i‖ ≤ D ∧ ‖c i‖*‖w i-z‖ ≤ D := by
  obtain ⟨v,a,b⟩ := h.diff
  simp_rw [←norm_smul]
  have g := ge_mem_nhds (lt_add_one ‖v‖)
  exact ⟨_, by positivity, (a.norm.eventually g).and (b.norm.eventually g)⟩

end Par
end

structure Away (p : Board) (l : Filter ι) (R : ι → Roll) (r : Roll) : Prop
    extends p.Family l R r where
  puncture : TendsCOn 2 l (fun i => (R i).L) r.L ({z | z.1 ≠ r.z} ∩ r.box p.ρ)

theorem Runs.posn_ne (h : p.Runs r s x) (n) : p.posn r s n x ≠ 0 := by
  have o : p.OpenEnds (tail s 0) (p.path r s x) := by
    intro i hi he
    rw [Ops.inner_tail hi,not_ne_iff] at he
    rw [he,h.path_zero]
    exact p.cone_wide h.mem
  have pos : 0 < signed s (p.posn r s n x).1 :=
    (h.same_sign (Ops.ord_tail ..) (h.sol ..) o s (mem_tail ..) (reach_mem ..)).mp (by
      rw [h.path_zero]; exact p.cone_pos h.mem)
  intro e
  rw [e] at pos
  cases s <;> simp [signed] at pos

namespace Away
variable (h : p.Away l R r) (hx : x ∈ p.cone s)
include h hx

theorem near (n) :
    TendsCAt 2 l (fun i => (R i).L) r.L (r.atEdge (p.edgeN r s n x)) := by
  have g := h.good.runs hx
  refine h.puncture _ ⟨?_,r.box_atEdge (g.loc n)⟩
  change r.z + pick s (p.posn r s n x) _ ≠ r.z
  rw [Ne,add_eq_left]
  cases s <;> exact g.posn_ne _

omit hx in
theorem toEdge (z) : TendsCAt 1 l (fun i => (R i).atEdge) r.atEdge z :=
  (tendsCAt_const h.middle).add contDiffAt_id.tendsCAt

theorem sends (n) :
    TendsCAt 1 l (fun i => send (R i) s) (send r s) (p.edgeN r s n x) ∧
    TendsCAt 1 l (fun i => recv (R i) s) (recv r s) (p.edgeN r s n x) := by
  have a := (h.toEdge _).andThen (Strong.tends_launch (h.near hx n)
    (h.good.m_pos ((h.good.runs hx).loc n)).ne' (by decide))
  have b := (h.toEdge _).andThen (Strong.tends_land (h.near hx n) (by decide))
  cases s
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

theorem log_m (n) :
    TendsCAt 1 l (fun i z => log (multiplier (R i) s z)) (fun z => log (multiplier r s z))
      (p.edgeN r s n x) := by
  have a := (h.toEdge _).andThen (Strong.tends_lu (h.near hx n) (by decide))
  have b : TendsCAt 1 l (fun i => multiplier (R i) s) (multiplier r s) (p.edgeN r s n x) := by
    cases s
    · exact a
    · exact a.inv (h.good.m_pos ((h.good.runs hx).loc n)).ne'
  exact b.andThen (contDiffAt_log.mpr ((h.good.runs hx).mul_pos n).ne').tendsCAt

end Away

def row (r : Roll) (s : End) (q : (Q × Q) × Q) :=
  (defect r s q.1.1 q.1.2, slip r s q.1.1 q.1.2 q.2)
def triple (v : ℕ → Q) (n) := ((v n,v (n+1)),v (n+2))

theorem Runs.row_zero (h : p.Runs r s x) (n) :
    row r s (triple (fun m => p.posn r s m x) n) = 0 :=
  Prod.ext (h.clean n) (h.smooth n)

theorem Away.tends_row (h : p.Away l R r) (hx : x ∈ p.cone s) (n) :
    TendsCAt 1 l (fun i => row (R i) s) (row r s) (triple (fun m => p.posn r s m x) n) := by
  let F (q : (Q × Q) × Q) := join s q.1.1 q.1.2
  let G (q : (Q × Q) × Q) := join s q.1.2 q.2
  let H (q : (Q × Q) × Q) := (pick s q.1.2 q.1.1).1
  let q := triple (fun m => p.posn r s m x) n
  have tf : TendsCAt 1 l (fun _ => F) F q :=
    ((cd_join s).comp_contDiffAt q contDiffAt_fst).tendsCAt
  have tg : TendsCAt 1 l (fun _ => G) G q :=
    ((cd_join s).comp_contDiffAt q (contDiffAt_fst.snd.prodMk contDiffAt_snd)).tendsCAt
  have th : TendsCAt 1 l (fun _ => H) H q := by
    apply ContDiffAt.tendsCAt
    cases s
    · exact contDiffAt_fst.snd.fst
    · exact contDiffAt_fst.fst.fst
  have u := ((h.toEdge _).andThen ((h.near hx n).of_le (by decide))).sub (tendsCAt_const h.pos.fst_nhds)
  exact (th.sub (tf.andThen u)).prodMk
    ((tf.andThen (h.sends hx n).2).snd.sub (tg.andThen (h.sends hx (n+1)).1).snd)

namespace On
variable (h : p.On r)
include h

theorem momen (s) (hz : p.Local z) (hz' : p.Local z') :
    ‖(send r s z).2 - (send r s z').2‖ ≤ 4*p.K*‖z-z'‖ ∧
    ‖(recv r s z).2 - (recv r s z').2‖ ≤ 4*p.K*‖z-z'‖ := by
  have a := h.send_lip hz hz'
  have b : ‖r.rcv z - r.rcv z'‖ ≤ 4*p.K*‖z-z'‖ :=
    (h.rcv_lip hz hz').trans (by rarith [p.K0*norm_nonneg (z-z')])
  cases s
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

theorem u_lip (hz : p.Local z) (hz' : p.Local z') :
    |r.u z - r.u z'| ≤ 2*‖z-z'‖ := by
  have e := h.incr_lip hz hz'
  rw [sub_sub_sub_comm] at e
  have a : |z.1.1 - z'.1.1| ≤ ‖z-z'‖ := (norm_fst_le _).trans (norm_fst_le (z-z'))
  rw [abs_le]
  constructor <;> rarith [abs_le.mp e,abs_le.mp a,p.γ1*norm_nonneg (z-z')]

end On

theorem Runs.row_lip (h : p.Runs r s x) {v : ℕ → Q} (hv : ∀ m, ‖v m‖ ≤ p.ρ/2)
    (n) {D} (hd : ∀ m, n ≤ m → ‖v m - p.posn r s m x‖ ≤ D) :
    ‖row r s (triple v n)‖ ≤ 8*p.K*D := by
  let z (m) := join s (v m) (v (m+1))
  have l (m) : p.Local (z m) := p.local_of_le ((join_bd ..).trans (max_le (hv m) (hv _)))
  have d (m) (e : n ≤ m) : ‖z m - p.edgeN r s m x‖ ≤ D := by
    unfold z edgeN
    rw [join_sub]
    exact (join_bd ..).trans (max_le (hd m e) (hd _ (by omega)))
  rw [←sub_zero (row ..), ←h.row_zero n]
  refine max_le ?_ ?_
  · have a {x y : Q} (e : ‖x-y‖ ≤ D) : |x.1-y.1| ≤ D := (norm_fst_le (x-y)).trans e
    rw [Prod.fst_sub,row,row]
    dsimp only [triple,defect]
    rw [sub_sub_sub_comm]
    have e : |(pick s (v (n+1)) (v n)).1 -
        (pick s (p.posn r s (n+1) x) (p.posn r s n x)).1| ≤ D := by
      cases s
      · exact a (hd _ (by omega))
      · exact a (hd _ le_rfl)
    rw [Real.norm_eq_abs]
    refine (abs_sub ..).trans ((add_le_add e (h.u_lip (l n) (h.loc n))).trans ?_)
    have nn := (abs_nonneg _).trans e
    rarith [d n le_rfl,p.one*nn,nn]
  · rw [Prod.snd_sub,row,row]
    dsimp only [triple,slip]
    rw [sub_sub_sub_comm]
    refine (norm_sub_le ..).trans ((add_le_add (h.momen s (l n) (h.loc n)).2
      (h.momen s (l _) (h.loc _)).1).trans ?_)
    rarith [p.K0*d n le_rfl,p.K0*d _ n.le_succ]

theorem band_one (p : Board) (n m) : 1 ≤ p.band n m :=
  one_le_exp (mul_nonneg p.S.pos.le (abs_nonneg _))

/-- Approximate path comparison at node zero. -/
theorem Runs.compare (h : p.Runs r s x) {v : ℕ → Q} (hv : ∀ m, ‖v m‖ ≤ p.ρ/2)
    {B} (he : ‖v 0 - x‖ ≤ B) (hr : ∀ m, ‖row r s (triple v m)‖ ≤ B) (n) :
    ‖v n - p.posn r s n x‖ ≤ 2*p.S.C*(2*B)*p.band 0 n := by
  have b := (norm_nonneg _).trans he
  have d (i) : B ≤ 2*B*p.band 0 i := by rarith [b,p.band_one 0 i * b]
  refine h.stable hv ?_ (he.trans (d _))
    (fun m _ _ _ => (norm_fst_le _).trans ((hr m).trans (d _)))
    (fun m => (norm_snd_le _).trans ((hr m).trans (d _))) n
  rw [h.posn_zero]
  exact (h.α_bound ..).trans (mul_le_mul_of_nonneg_left he (by norm_num))

/-- Lifting convergence of increments through the log ratio. -/
theorem log_step [CellAPI] [TailAPI] [EndAPI] [TransferAPI]
    {A B : ι → Q} {b : Zone p} {c : ι → ℝ}
    (h : ∀ᶠ i in l, p.Good (R i)) (ha : ∀ᶠ i in l, A i ∈ b.box) (hb : ∀ᶠ i in l, B i ∈ b.box)
    {D} (hd : ∀ᶠ i in l, ‖c i‖*‖B i - A i‖ ≤ D) {g : ℕ → ℝ}
    (hg : ∀ n, Tendsto (fun i => c i •
      (log (p.mulN (R i) b.s n (B i)) - log (p.mulN (R i) b.s n (A i)))) l (𝓝 (g n))) :
    Tendsto (fun i => c i •
        (log (p.lamp (R i) b.s (B i)) - log (p.lamp (R i) b.s (A i))))
      l (𝓝 (∑' n, g n)) := by
  obtain ⟨C,hc,f⟩ := b.log_lip
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun i n => c i • (log (p.mulN (R i) b.s n (B i)) - log (p.mulN (R i) b.s n (A i))))
    ((sum_W.mul_left C).mul_right D) hg ?_).congr' ?_
  · filter_upwards [h,ha,hb,hd] with i hi ai bi di n
    rw [norm_smul,Real.norm_eq_abs (_ - _)]
    rarith [norm_nonneg (c i) * f hi n ai bi, hc*W_pos n*di]
  · filter_upwards [h,ha,hb] with i hi ai bi
    exact (((b.run hi bi).series (b.run hi ai).toRuns).const_smul _).tsum_eq

namespace Away

variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]
variable {c : ι → ℝ} {A B w : ι → Q}
variable (h : p.Away l R r) (hx : x ∈ p.cone s) (P : Par l c A B x w)
include h hx P

theorem parallel_posn (hc : ∀ᶠ i in l, 0 < c i) (n) :
    Par l c (fun i => p.posn (R i) s n (A i)) (fun i => p.posn (R i) s n (B i))
      (p.posn r s n x) (fun i => p.posn r s n (w i)) := by
  obtain ⟨b,rfl,bx,-⟩ := exists_zone hx hx
  let z m := p.posn r b.s m x
  let Wf m i := p.posn r b.s m (w i)
  let Ai m i := p.posn (R i) b.s m (A i)
  let v i m := Ai m i + (Wf m i - z m)
  have g := h.good.runs hx
  have wa := P.fixed.eventually (b.op.eventually_mem bx)
  have wg := (h.good.family l).runs hx P.fixed
  have ag := h.toFamily.runs hx P.left
  have q (m) : Par l c (Ai m) (fun i => v i m) (z m) (Wf m) := by
    have uw := P.map ((g.cd_posn m).tendsCAt (l := l))
    obtain ⟨_,_,d⟩ := uw.diff
    have a : Tendsto (Ai m) l (𝓝 (z m)) := h.toFamily.posn _ _ P.left
    have y : Tendsto (Wf m) l (𝓝 (z m)) := uw.fixed
    refine ⟨a,?_,y,_,d.congr (fun i => by simp [v,z,Wf]),d⟩
    simpa only [sub_self,add_zero] using a.add (y.sub_const (z m))
  refine (q n).replace (h.toFamily.posn _ _ P.right) ?_
  obtain ⟨C,ch,f⟩ := b.posn_lip
  obtain ⟨D,_,d⟩ := P.bounds
  have vd {i} (hw : w i ∈ b.box) (m) :
      ‖v i m - Ai m i‖ ≤ C*W m*‖w i-x‖ := by
    simpa only [v,add_sub_cancel_left] using f h.good m bx hw
  have sv : ∀ᶠ i in l, ∀ m, ‖v i m‖ ≤ p.ρ/2 := by
    have t : Tendsto (fun i => C*‖w i-x‖) l (𝓝 0) := by
      simpa using (P.fixed.sub_const x).norm.const_mul C
    filter_upwards [wa,ag,t.eventually (ge_mem_nhds (show 0 < p.ρ/4 by rarith [p.pos]))]
      with i hi ai ci m
    have y := vd hi m
    have z : ‖Ai m i‖ ≤ p.ρ/4 := ai.tiny m
    refine (norm_le_norm_sub_add ..).trans ((add_le_add y z).trans ?_)
    rarith [ci,ch*norm_nonneg (w i-x) * (show W m ≤ 1 by simpa using W_anti (Nat.zero_le m))]
  let rr i m := row (R i) b.s (triple (v i) m)
  have bd : ∀ᶠ i in l, ∀ m, ‖‖c i • rr i m‖‖ ≤ (8*p.K*C*D)*W m := by
    filter_upwards [wa,ag,sv,d] with i hi ai si di m
    have y : ‖rr i m‖ ≤ 8*p.K*(C*W m*‖w i-x‖) := by
      refine ai.row_lip si m (fun k hk => (vd hi k).trans ?_)
      gcongr
      exact W_anti hk
    rw [norm_norm,norm_smul]
    rarith [norm_nonneg (c i)*y,di.2 * ch * W_pos m * p.K0]
  have tr (m) : Tendsto (fun i => ‖c i • rr i m‖) l (𝓝 0) := by
    rw [←norm_zero (E := Q)]
    apply Tendsto.norm
    exact ((((q m).prod (q (m+1))).prod (q (m+2))).map (h.tends_row hx m)).residual
      (g.row_zero m) (ag.mono fun _ ai => ai.row_zero _) (wg.mono fun _ gi => gi.row_zero _)
  have te : Tendsto (fun i => ‖c i • (v i 0-B i)‖) l (𝓝 0) := by
    rw [←norm_zero (E := Q),←neg_zero (G := Q)]
    refine (P.error.neg).congr' ?_ |>.norm
    filter_upwards [ag] with i ai
    dsimp only [v,Ai,z,Wf]
    rw [ai.posn_zero,g.posn_zero,g.posn_zero,←smul_neg]
    congr 1
    abel
  let loss i := ‖c i • (v i 0 - B i)‖ + ∑' m, ‖c i • rr i m‖
  have bds := sum_W.mul_left (8*p.K*C*D)
  have lt : Tendsto loss l (𝓝 0) := by
    simpa using te.add (tendsto_tsum_of_dominated_convergence
      (f := fun i m => ‖c i • rr i m‖) bds tr bd)
  have tlt : Tendsto (fun i => 2*p.S.C*(2*loss i)*p.band 0 n) l (𝓝 0) := by
    simpa using ((lt.const_mul 2).const_mul (2*p.S.C)).mul_const (p.band 0 n)
  refine squeeze_zero_norm' ?_ tlt
  filter_upwards [hc, bd, h.toFamily.runs hx P.right, sv] with i ci di bi si
  have sm := bds.of_norm_bounded di
  rw [norm_smul_of_nonneg ci.le]
  refine (mul_le_mul_of_nonneg_left (bi.compare si (B := loss i / c i) ?_ ?_ n) ci.le).trans ?_
  · rw [le_div_iff₀' ci,←norm_smul_of_nonneg ci.le]
    exact le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))
  · intro m
    rw [le_div_iff₀' ci,←norm_smul_of_nonneg ci.le]
    exact (sm.le_tsum m (fun _ _ => norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rarith [div_mul_cancel₀ (loss i) ci.ne' * (p.S.C*p.band 0 n)]

variable (hc : ∀ᶠ i in l, 0 < c i)
include hc

theorem parallel_edge (n) :
    Par l c (fun i => p.edgeN (R i) s n (A i)) (fun i => p.edgeN (R i) s n (B i))
      (p.edgeN r s n x) (fun i => p.edgeN r s n (w i)) :=
  ((h.parallel_posn hx P hc n).prod (h.parallel_posn hx P hc (n+1))).map
    (cd_join s).contDiffAt.tendsCAt

theorem parallel_log :
    Par l c (fun i => log (p.lamp (R i) s (A i))) (fun i => log (p.lamp (R i) s (B i)))
      (log (p.lamp r s x)) (fun i => log (p.lamp r s (w i))) := by
  obtain ⟨b,rfl,bx,-⟩ := exists_zone hx hx
  have t : p.RatioStable := p.ratio_stable
  have nz := (h.good.runs hx).lamp_pos.ne'
  refine ⟨(t.lamp h.toFamily hx P.left).log nz,(t.lamp h.toFamily hx P.right).log nz,
    (t.lamp (h.good.family l) hx P.fixed).log nz,?_⟩
  choose g lft rgt using fun n => ((h.parallel_edge hx P hc n).map (h.log_m hx n)).diff
  obtain ⟨_,_,d⟩ := P.bounds
  refine ⟨∑' n, g n, log_step h.ev (P.left.eventually (b.op.eventually_mem bx))
    (P.right.eventually (b.op.eventually_mem bx)) (d.mono fun _ di => di.1) lft,
    log_step (.of_forall fun _ => h.good) (.of_forall fun _ => bx)
      (P.fixed.eventually (b.op.eventually_mem bx)) (d.mono fun _ di => di.2) rgt⟩

end Away

/-- Smooth, roll-independent conversion back to virtual momentum. -/
def shoot (p : Board) (z : ℝ × Phase) := exp z.1 • (p.c.cut.ofChart z.2).2

theorem cd_shoot (p : Board) : ContDiff ℝ ∞ p.shoot :=
  contDiff_fst.exp.smul ((p.cd_ofChart.comp contDiff_snd).snd)

variable [CellAPI] [EndAPI]

theorem Runs.shoot_eq (h : p.Runs r s x) :
    p.shoot (log (p.lamp r s x),p.dir r s 0 x) = p.needle r s x := by
  rw [shoot,exp_log h.lamp_pos]
  rfl

variable [TailAPI] [TransferAPI]

theorem Away.slope (h : p.Away l R r) {ε : ι → ℝ} (te : Tendsto ε l (𝓝 0))
    (he : ∀ᶠ i in l, 0 < ε i) {Y Vv y v} (hy : y ∈ p.dock.cone r s)
    (ty : Tendsto Y l (𝓝 y)) (tv : Tendsto Vv l (𝓝 v)) :
    Tendsto (fun i => (ε i)⁻¹ • (p.dock.kk (R i) s (Y i + ε i • Vv i) - p.dock.kk (R i) s (Y i)))
      l (𝓝 (fderiv ℝ (p.dock.kk r s) y v)) := by
  let c (i) := (ε i)⁻¹
  let yi i := y + ε i • Vv i
  let Yi i := Y i + ε i • Vv i
  have a : ∀ Z : ι → V 3, Tendsto Z l (𝓝 y) →
      Tendsto (fun i => Z i + ε i • Vv i) l (𝓝 y) ∧
        Tendsto (fun i => c i • ((Z i + ε i • Vv i) - Z i)) l (𝓝 v) :=
    fun Z tz => ⟨by simpa using tz.add (te.smul tv), tv.congr'
      (he.mono fun i hi => by simp [c,inv_smul_smul₀ hi.ne'])⟩
  have w := a _ tendsto_const_nhds
  have b : Par l c Y Yi y yi :=
    ⟨ty,(a Y ty).1,w.1,v,(a Y ty).2,w.2⟩
  have t : TendsCAt 1 l (fun i => p.locate (R i)) (p.locate r) y :=
    (p.good.coord.of_le (by decide)).contDiffAt.tendsCAt.sub (tendsCAt_const h.pos)
  have u := b.map t
  have hx : p.locate r y ∈ p.cone s := hy
  have hc : ∀ᶠ i in l, 0 < c i := he.mono fun _ => inv_pos.mpr
  have L := h.parallel_log hx u hc
  have T := (h.parallel_edge hx u hc 0).map (h.sends hx 0).1
  have d := ((L.prod T).map (p.cd_shoot.of_le (by decide)).contDiffAt.tendsCAt).error
  have j := ((h.good.sound s).cd hy).tendsCAt.tendsto_smul_sub tendsto_const_nhds w.1 w.2
  have g := d.add j
  rw [zero_add] at g
  refine g.congr' ?_
  filter_upwards [h.toFamily.runs hx u.left,h.toFamily.runs hx u.right,
    (h.good.family l).runs hx u.fixed] with i hi hj hk
  rw [←dir,←dir,←dir,←dir]
  rw [hi.shoot_eq,hj.shoot_eq,hk.shoot_eq,(h.good.runs hx).shoot_eq,←smul_add]
  exact congrArg (fun z => c i • z) (sub_add_cancel _ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board
