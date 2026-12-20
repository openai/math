module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Reserve
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Mesh

/-!
# Slot comparison

Sample the intrinsic reserves on a mesh. Gives a genuine finite ladder on
all slots; preserves score mean from above (output mean ≤ input); with
interleaving slack a step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

/-- Threshold sampled on mesh, clipped below. -/
def threshold (d m s : ℝ) : ℝ := max 0 (rises d (s+m) - m)

theorem threshold_nn (d m s) : 0 ≤ threshold d m s := le_max_left ..

variable {W : Coh} [W.Here] (D : Drum W)

/-- Slot comparison, Λ. -/
def prism (F : ℝ → Thread W) (d m : ℝ) : ℝ → Thread W :=
  fun s => D.reserve F (threshold d m s)

variable [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy]
variable {D} (h : D.Good) {F G : ℝ → Thread W}

namespace Bright

variable (f : D.Bright F)
include h f

theorem eta_anti : AntitoneOn (D.eta F) (Set.Ici 0) :=
  (f.sharp h sample).anti

open MeasureTheory
variable {a b : ℝ}

theorem eta_ii (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (D.eta F) volume a b :=
  ((f.eta_anti h).mono fun _ hs => (le_min ha hb).trans hs.1).intervalIntegrable

theorem integral_eta (ha : 0 ≤ a) (hi : Ceil F a) :
    (∫ t in 0..a, D.eta F t) = D.mean F :=
  mul_left_cancel₀ h.pos.ne'
    (((f.sharp h sample).integral ha).symm.trans (f.len_early h ha hi))

theorem reserve_ceil (ha : 0 ≤ a) (hi : Ceil F a) :
    Ceil (D.reserve F) a := by
  intro t ht
  have nn := ha.trans ht.le
  have z : D.eta F t ≤ 0 := by
    have l := intervalIntegral.integral_mono_on ht.le
      (f := fun _ => D.eta F t) intervalIntegrable_const (f.eta_ii h ha nn)
      (fun x hx => f.eta_anti h (ha.trans hx.1) nn hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      ← (sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (f.eta_ii h le_rfl ha) (f.eta_ii h ha nn)).symm),
      f.integral_eta h nn (hi.mono ht.le), f.integral_eta h ha hi, sub_self] at l
    exact nonpos_of_mul_nonpos_right l (sub_pos.mpr ht)
  have e : D.eta F t = 0 := le_antisymm z ((f.sharp h sample).nonneg nn)
  funext B w
  exact Cut.len_eq_zero.mp (by rw [f.len_reserve h nn, e, mul_zero])

theorem prism_of_low {d m s} (l : rises d (s+m) - m ≤ 0) :
    D.prism F d m s = D.full := by
  rw [prism, threshold, max_eq_left l]
  exact f.reserve_full h le_rfl f.nn

end Bright

variable {d m a b : ℝ}

omit [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy] in
theorem le_threshold (hd : 0 < d) (m s) : s ≤ threshold d m s :=
  (le_sub_iff_add_le.mpr (le_rises hd _)).trans (le_max_right ..)

namespace Bright
variable (f : D.Bright F) (hd : 0 < d)
include h f hd

theorem prism_ceil (ha : 0 ≤ a) (hi : Ceil F a) (m) :
    Ceil (D.prism F d m) a :=
  fun _ ht => f.reserve_ceil h ha hi (ht.trans_le (le_threshold hd ..))

theorem prism_chord (m) : D.Chord (D.prism F d m) where
  stitched s := (f.reserve_stitched h (threshold_nn d m s)).canon h
  anti _ _ l := f.reserve_anti h (threshold_nn ..)
    (max_le_max le_rfl (sub_le_sub_right ((rises_gc hd).monotone_l
      (by gcongr)) _))
  full := (eventually_le_atBot (-d)).mono fun t ht =>
    f.prism_of_low h (by linarith [rises_lt hd (t+m)])
  nil := by
    obtain ⟨a,ha,hi⟩ := f.horizon
    exact (eventually_gt_atTop a).mono fun _ ht => f.prism_ceil h hd ha hi m ht
  step := by
    obtain ⟨a,ha,hi⟩ := f.horizon
    refine (stepped_rises hd (f := fun s => D.reserve F (max 0 (s-m)))
      (l := D.reserve F 0) (r := ⊥) ?_ ?_).shift' m
    · filter_upwards [eventually_le_atBot m] with x hx
      rw [max_eq_left (sub_nonpos.mpr hx)]
    · filter_upwards [eventually_gt_atTop (a+m)] with x hx
      exact f.reserve_ceil h ha hi ((lt_sub_iff_add_lt.mpr hx).trans_le (le_max_right ..))

omit hd in
theorem prism_tight (d m s) : D.Tight (D.prism F d m s) :=
  f.reserve_tight h (threshold_nn ..)

theorem prism_nn (low : F d = D.full) (m) :
    D.prism F d m 0 = D.full :=
  f.reserve_full h (threshold_nn ..)
    (f.floor low (max_le hd.le (by linarith [rises_lt hd (0 + m)])))

theorem prism_mean (low : F d = D.full) (m) :
    D.mean (D.prism F d m) ≤ D.mean F := by
  obtain ⟨a,ha,hi⟩ := f.horizon
  have l := (f.prism_chord h hd m).toLadder
  rw [← f.integral_eta h ha hi,
    mean, l.pay_formula (f.prism_nn h hd low m) (f.prism_ceil h hd ha hi m),
    zero_mul, zero_add, frac_bot, mul_zero, sub_zero]
  refine intervalIntegral.integral_mono_on ha (l.step.map D.frac).ii
    (f.eta_ii h le_rfl ha) fun t ht => ?_
  rw [prism, (f.reserve_stitched h (threshold_nn ..)).frac h]
  exact f.eta_anti h ht.1 (threshold_nn ..) (le_threshold hd ..)

theorem prism_le (g : D.Bright G) (ha : 0 ≤ a)
    (l : F ≤ bump G a) (hb : a+d ≤ b) (m) :
    D.prism F d m ≤ bump (D.prism G d m) b := by
  intro s
  rcases le_total (rises d ((s-b)+m)-m) 0 with lo | lo
  · rw [bump_apply, g.prism_of_low h lo]
    exact (f.prism_chord h hd m).le s
  · rw [bump, prism, prism]
    refine f.reserve_shift h g ha l (threshold_nn ..) (le_trans ?_ (le_threshold hd m s))
    rw [threshold, max_eq_right lo]
    linarith [rises_lt hd (s-b+m)]

theorem lantern (B) (low : F d = D.full) :
    D.Lantern B F d (fun s => D.prism F d B.mass s B) where
  toGraded := (f.prism_chord h hd _).graded B
  nn := congrFun (f.prism_nn h hd low _) B
  catchStep i := by
    dsimp only
    rw [prism, threshold, sub_add_cancel, rises_nat hd]
    rcases le_total 0 (i*d-B.mass) with l | l
    · rw [max_eq_right l]
      exact f.reserve_catch h l (sub_add_cancel ..).le
    · rw [max_eq_left l, f.reserve_full h le_rfl f.nn, full_apply]; wt

omit hd in
theorem prism_cyl {A} (a : W.Register A) (d m) :
    (D.extend A).prism (cyl F A) d m = cyl (D.prism F d m) A :=
  funext fun _ => h.reserve_cyl a f (threshold_nn ..)

end Bright

include h in
theorem Good.prism_nat {A B} (a : W.Register A) (b : W.Register B)
    {k} (hk : k :ₒ A.back ⟶ B.back)
    (f : (D.extend A).Bright F) (g : (D.extend B).Bright G)
    (l : D.Sends F G k) (d m) :
    D.Sends ((D.extend A).prism F d m) ((D.extend B).prism G d m) k :=
  fun _ => h.reserve_nat a b hk f g l (threshold_nn ..)

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
