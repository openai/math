import OAI.Geometry.Skein.CupCap.FlowComposition

/-!
A scalar profile lifts a framed diagram across a collar with prescribed end behavior.
-/

/-! ## Lifting across the seam, in scalar coordinates -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

open Set Filter _root_.Topology CupCap
open LittleDisks (Homothety LittleDisk)
open scoped ContDiff

structure Depth where
  val : ℝ
  pos : 0 < val
  lt_quarter : val < 1/4

namespace Depth

instance : Coe Depth ℝ := ⟨val⟩

variable (d : Depth)

lemma lt_one : (d : ℝ) < 1 := d.lt_quarter.trans (by norm_num)

lemma exists_lt {x : ℝ} (hx : 0 < x) : ∃ e : Depth, (e : ℝ) < x := by
  obtain ⟨y, h, k⟩ := exists_between (lt_min hx (by norm_num : (0 : ℝ) < 1/4))
  exact ⟨⟨y, h, (lt_min_iff.mp k).2⟩, (lt_min_iff.mp k).1⟩

def west : Homothety ℝ := ⟨-(d.val/2), d.val/6, by linarith [d.pos]⟩

def east : Homothety ℝ := ⟨d.val/2, d.val/6, by linarith [d.pos]⟩

lemma west_lo : d.west.lo = -(2*d.val/3) := by rw [Homothety.lo_eq]; dsimp [west]; ring

lemma west_hi : d.west.hi = -(d.val/3) := by rw [Homothety.hi_eq]; dsimp [west]; ring

lemma east_lo : d.east.lo = d.val/3 := by rw [Homothety.lo_eq]; dsimp [east]; ring

lemma east_hi : d.east.hi = 2*d.val/3 := by rw [Homothety.hi_eq]; dsimp [east]; ring

lemma sep : d.west.hi < d.east.lo := by rw [d.west_hi, d.east_lo]; linarith [d.pos]

lemma reflect (x : ℝ) : d.west.f (-x) = -d.east.f x := by
  simp only [west, east, Homothety.f, smul_eq_mul]
  ring

lemma insertionProfile_reflect (s : SmoothCutoff) (x : ℝ) :
    s.interval d.west (-x) = -s.interval d.east x := by
  rw [SmoothCutoff.interval, SmoothCutoff.interval, ← s.neg]
  exact congrArg s (d.west.inj (by rw [Homothety.f_inv, d.reflect, Homothety.f_inv]))

def hillProfile (s : SmoothCutoff) := s.doubleProfile d.west d.east

lemma hillProfile_span (s : SmoothCutoff) : RegularProfile (d.hillProfile s) :=
  s.doubleProfile_regularProfile d.sep.le

lemma hillProfile_west (s : SmoothCutoff) {x} (hx : x ≤ 0) :
    d.hillProfile s x = s.interval d.west x :=
  s.doubleProfile_left (by rw [d.east_lo]; linarith [d.pos])

lemma hillProfile_east (s : SmoothCutoff) {x} (hx : 0 ≤ x) :
    d.hillProfile s x = -s.interval d.east x :=
  s.doubleProfile_right (by rw [d.west_hi]; linarith [d.pos])

lemma hillProfile_reflect (s : SmoothCutoff) (x : ℝ) :
    d.hillProfile s (-x) = d.hillProfile s x := by
  have h := d.insertionProfile_reflect s (-x)
  rw [neg_neg] at h
  rw [hillProfile, SmoothCutoff.doubleProfile, SmoothCutoff.doubleProfile,
      d.insertionProfile_reflect, h]
  ring

lemma hillProfile_abs (s : SmoothCutoff) (x : ℝ) : d.hillProfile s x = -s.interval d.east |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, d.hillProfile_east s h]
  · rw [abs_of_nonpos h, ← d.hillProfile_reflect s x]
    exact d.hillProfile_east s (neg_nonneg.mpr h)

lemma hillProfile_center (s : SmoothCutoff) {x} (hx : |x| ≤ d.val/3) : d.hillProfile s x = 1 := by
  rw [d.hillProfile_abs, s.interval_low (d.east_lo.symm ▸ hx), neg_neg]

lemma hillProfile_out (s : SmoothCutoff) {x} (hx : 2*d.val/3 ≤ |x|) : d.hillProfile s x = -1 := by
  rw [d.hillProfile_abs, s.interval_high (d.east_hi.symm ▸ hx)]

def sweepOut (s : SmoothCutoff) := s.sweep (d.hillProfile s) (fun _ => 1)

lemma sweepOut_flow (s : SmoothCutoff) : Flow (d.sweepOut s) :=
  s.sweep_flow (d.hillProfile_span s) Flow.high.initial (fun x => ((d.hillProfile_span s).mem x).2)

lemma sweepOut_low (s : SmoothCutoff) (x) : d.sweepOut s (x, -1) = d.hillProfile s x :=
  s.sweep_bot ..

lemma sweepOut_high (s : SmoothCutoff) (x) : d.sweepOut s (x, 1) = 1 := s.sweep_top ..

lemma sweepOut_center (s : SmoothCutoff) {x} (hx : |x| ≤ d.val/3) (t) :
    d.sweepOut s (x, t) = 1 := by
  simp [sweepOut, SmoothCutoff.sweep, d.hillProfile_center s hx]

lemma sweepOut_eq_of_far (s : SmoothCutoff) {x} (hx : 2*d.val/3 ≤ |x|) (t) :
    d.sweepOut s (x, t) = s t := by
  simp only [sweepOut, SmoothCutoff.sweep, d.hillProfile_out s hx, SmoothCutoff.step]
  ring

end Depth

structure SweepLift (s : SmoothCutoff) (d : Depth) (b : ℝ × ℝ → ℝ) : Prop where
  flow : Flow b
  low (x) : b (x, -1) = -1
  high (x) : b (x, 1) = d.hillProfile s x

lemma SweepLift.cup (s : SmoothCutoff) (d : Depth) : SweepLift s d (s.cup d.west d.east) :=
  ⟨s.cup_flow d.sep.le, s.sweep_bot _ _, s.sweep_top _ _⟩

variable {s : SmoothCutoff} {d : Depth} {b : ℝ × ℝ → ℝ}

lemma SweepLift.out (h : SweepLift s d b) {x} (hx : 2*d.val/3 ≤ |x|) (t) :
    b (x, t) = -1 :=
  le_antisymm
    ((h.flow.between x t).2.trans_eq ((h.high _).trans (d.hillProfile_out s hx)))
    (h.flow.mem _).1

lemma SweepLift.attach (h : SweepLift s d b) (x) :
    b (x,1) = d.sweepOut s (x,-1) := by rw [h.high,d.sweepOut_low]

lemma SweepLift.total (h : SweepLift s d b) : Flow (concat b (d.sweepOut s)) :=
  h.flow.concat (d.sweepOut_flow s) h.attach

def delay (s : SmoothCutoff) (z : ℝ × ℝ) := s (2*z.2-1)

lemma delay_flow (s : SmoothCutoff) : Flow (delay s) := by
  have e : delay s = concat (fun _ => -1) (fun z => s z.2) := by
    funext ⟨x, t⟩
    by_cases h : t ≤ 0
    · rw [concat_low h]
      exact s.west (by dsimp; linarith)
    exact (ite_eq_right h).symm
  rw [e]
  exact Flow.low.concat s.flow_of_cutoff (fun _ => (s.west le_rfl).symm)

lemma delay_foot (s : SmoothCutoff) (x) : delay s (x, -1) = -1 := s.west (by norm_num)

lemma delay_at_one (s : SmoothCutoff) (x) : delay s (x, 1) = 1 := s.east (by norm_num)

lemma SweepLift.total_out (h : SweepLift s d b) {x} (hx : 2*d.val/3 ≤ |x|) (t) :
    concat b (d.sweepOut s) (x, t) = delay s (x, t) := by
  rcases le_total t 0 with ht|ht
  · rw [concat_low ht, h.out hx]
    exact (s.west (by dsimp; linarith)).symm
  · rw [concat_high ht (h.attach _)]
    exact d.sweepOut_eq_of_far s hx _

lemma profileChange_local {A : Set ℝ} {f g : ℝ × ℝ → ℝ} (hf : Flow f A) (hg : Flow g A)
    (low : ∀ x, f (x, -1) = g (x, -1)) (high : ∀ x, f (x, 1) = g (x, 1))
    {r w : ℝ} (hr : 0 ≤ r) (hw : r < w)
    (out : ∀ x, r ≤ |x| → ∀ t, f (x,t) = g (x,t)) :
    ∃ u, Nonempty (FlowHomotopy A {x | w ≤ |x|} f u) ∧
      Nonempty (FlowHomotopy A {x | w ≤ |x|} g u) := by
  have den : 0 < w^2 - r^2 := sub_pos.mpr (by gcongr)
  let k := fun x : ℝ => Real.smoothTransition ((w^2-x^2)/(w^2-r^2))
  have z (x : ℝ) (hx : w ≤ |x|) : k x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ den.le
    rw [← sq_abs x]
    have hw' : 0 ≤ w := hr.trans hw.le
    exact sub_nonpos.mpr (by gcongr)
  have p (x : ℝ) (hx : |x| < r) : k x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ den, one_mul, ← sq_abs x]
    gcongr
  have hcmp (x) (ne : k x ≠ 1) (t) : f (x, t) = g (x, t) :=
    out x (le_of_not_gt fun hx => ne (p x hx)) t
  have hs : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨u, ⟨a⟩, ⟨b⟩⟩ := flowHomotopy hf hg low high
    (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hs hcmp
  exact ⟨u, ⟨{ a with fix := fun p x hx => a.fix p x (z x hx) }⟩,
    ⟨{ b with fix := fun p x hx => b.fix p x (z x hx) }⟩⟩

lemma SweepLift.recombine (h : SweepLift s d b) :
    ∃ u, Nonempty (FlowHomotopy (Ioo (-1) 1) {x | d.val ≤ |x|} (concat b (d.sweepOut s)) u) ∧
      Nonempty (FlowHomotopy (Ioo (-1) 1) {x | d.val ≤ |x|} (delay s) u) :=
  profileChange_local (r := 2*d.val/3) h.total (delay_flow _)
    (fun x => by rw [concat_initial, h.low, delay_foot])
    (fun x => by rw [concat_at_one, d.sweepOut_high, delay_at_one])
    (by linarith [d.pos]) (by linarith [d.pos])
    (fun _ => h.total_out)

def Depth.bandScale (d : Depth) : Homothety ℝ :=
  ⟨0, 3*d.val/4, by linarith [d.pos]⟩

lemma Depth.aperture_lo (d : Depth) : d.bandScale.lo = -(3*d.val/4) := by
  rw [Homothety.lo_eq]; dsimp [Depth.bandScale]; ring

lemma Depth.aperture_hi (d : Depth) : d.bandScale.hi = 3*d.val/4 := by
  rw [Homothety.hi_eq]; dsimp [Depth.bandScale]; ring

def leftCup : LittleDisk ℝ := ⟨⟨-(2/3), 2/9, by norm_num⟩, by norm_num⟩

def rightCup : LittleDisk ℝ := ⟨⟨2/3, 2/9, by norm_num⟩, by norm_num⟩

lemma Depth.aperture_left (d : Depth) :
    d.bandScale * leftCup.toHomothety = d.west := by
  apply Homothety.ext
  · change 0 + 3*d.val/4 * -(2/3) = -(d.val/2)
    ring
  · change 3*d.val/4 * (2/9) = d.val/6
    ring

lemma Depth.aperture_right (d : Depth) :
    d.bandScale * rightCup.toHomothety = d.east := by
  apply Homothety.ext
  · change 0 + 3*d.val/4 * (2/3) = d.val/2
    ring
  · change 3*d.val/4 * (2/9) = d.val/6
    ring

lemma cupIntervals_ordered : -1 < leftCup.lo ∧ leftCup.hi < rightCup.lo ∧ rightCup.hi < 1 := by
  rw [Homothety.lo_eq, Homothety.hi_eq, Homothety.lo_eq, Homothety.hi_eq]
  norm_num [leftCup, rightCup]

lemma Depth.aperture_hillProfile (d : Depth) (s : SmoothCutoff) (x) :
    d.hillProfile s (d.bandScale.f x) = s.doubleProfile leftCup.toHomothety rightCup.toHomothety
      x := by
  rw [Depth.hillProfile, SmoothCutoff.doubleProfile, ← d.aperture_left, ← d.aperture_right,
    s.interval_mul, s.interval_mul, Homothety.inv_cancel, SmoothCutoff.doubleProfile]

namespace Depth
variable (d : Depth)

private def shift (c : ℝ) : Homothety ℝ := ⟨c, 1, one_pos⟩

def leftEnd : LittleDisk ℝ := ⟨shift (-1) * d.east, by
  change ‖-1 + 1 * (d.val/2)‖ + 1 * (d.val/6) ≤ 1
  rw [Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith [d.pos, d.lt_quarter]⟩

def rightEnd : LittleDisk ℝ := ⟨shift 1 * d.west, by
  change ‖1 + 1 * -(d.val/2)‖ + 1 * (d.val/6) ≤ 1
  rw [Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith [d.pos, d.lt_quarter]⟩

lemma leftEnd_f (x : ℝ) : d.leftEnd.f x = d.east.f x - 1 := by
  change (shift (-1) * d.east).f _ = _
  rw [Homothety.mul_f]
  change -1 + 1 * _ = _
  ring

lemma rightEnd_f (x : ℝ) : d.rightEnd.f x = d.west.f x + 1 := by
  change (shift 1 * d.west).f _ = _
  rw [Homothety.mul_f]
  change 1 + 1 * _ = _
  ring

lemma leftEnd_fit : -1 < d.leftEnd.lo ∧ d.leftEnd.hi < 0 := by
  rw [Homothety.lo, d.leftEnd_f, ← Homothety.lo, Homothety.hi, d.leftEnd_f, ← Homothety.hi,
      d.east_lo, d.east_hi]
  constructor <;> linarith [d.pos, d.lt_quarter]

lemma rightEnd_fit : 0 < d.rightEnd.lo ∧ d.rightEnd.hi < 1 := by
  rw [Homothety.lo, d.rightEnd_f, ← Homothety.lo, Homothety.hi, d.rightEnd_f, ← Homothety.hi,
      d.west_lo, d.west_hi]
  constructor <;> linarith [d.pos, d.lt_quarter]

lemma leftEnd_insertionProfile (s : SmoothCutoff) (x : ℝ) :
    s.interval d.leftEnd.toHomothety (x - 1) = s.interval d.east x := by
  exact congrArg s (d.leftEnd.inj (by rw [Homothety.f_inv, d.leftEnd_f, Homothety.f_inv]))

lemma rightEnd_insertionProfile (s : SmoothCutoff) (x : ℝ) :
    s.interval d.rightEnd.toHomothety (x + 1) = s.interval d.west x := by
  exact congrArg s (d.rightEnd.inj (by rw [Homothety.f_inv, d.rightEnd_f, Homothety.f_inv]))

lemma sweepOut_leftEnd (s : SmoothCutoff) {x} (hx : x ∈ Icc (0 : ℝ) 1) (t) :
    d.sweepOut s (x, t) = s.cap d.leftEnd.toHomothety d.rightEnd.toHomothety (x-1, t) := by
  have h : x-1 ≤ d.rightEnd.lo := by linarith [hx.2,d.rightEnd_fit.1]
  simp only [sweepOut, SmoothCutoff.cap, SmoothCutoff.sweep, s.doubleProfile_left h,
      d.leftEnd_insertionProfile, d.hillProfile_east s hx.1]

lemma sweepOut_rightEnd (s : SmoothCutoff) {x} (hx : x ∈ Icc (-1 : ℝ) 0) (t) :
    d.sweepOut s (x, t) = s.cap d.leftEnd.toHomothety d.rightEnd.toHomothety (x+1, t) := by
  have h : d.leftEnd.hi ≤ x+1 := by linarith [hx.1,d.leftEnd_fit.2]
  simp only [sweepOut, SmoothCutoff.cap, SmoothCutoff.sweep, s.doubleProfile_right h,
      d.rightEnd_insertionProfile, d.hillProfile_west s hx.2, neg_neg]

lemma cap_middle (s : SmoothCutoff) {x} (hx : x ∈ Icc d.leftEnd.hi d.rightEnd.lo) (t) :
    s.cap d.leftEnd.toHomothety d.rightEnd.toHomothety (x, t) = s t := by
  simp only [SmoothCutoff.cap, SmoothCutoff.sweep, s.doubleProfile_left hx.2, s.interval_high hx.1,
      SmoothCutoff.step]
  ring

end Depth

end

end OAI.Geometry.Skein.SeamNormalization
