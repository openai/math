module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Market
public import OAI.NumberTheory.Langlands.BlochKato.SW.Ledger
import OAI.NumberTheory.Langlands.BlochKato.SW.Cut

/-!
# Life on beams

A short seat can be touched by at most one beam over a phase pair.
Pitch, depth and badge leakage limits. Also orientation formulas for
the two possible fork perspectives.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}
variable {p : Nat.Primes}

lemma length_lb (p : Nat.Primes) : 1 / 10 < logPrime p :=
  lt_of_lt_of_le (by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    linarith) (log_two_le_logPrime p)

namespace Wave

variable (W)

lemma pitch_leg (j) (i) (z : W.Ray p i) :
    W.pitch (.leg j) i z =
      z.1.val.1.toAdd + j * logPrime p - z.2.val.1.toAdd :=
  phaseLeg_time ..

lemma leg_same {i} {z : W.Ray p i} {j k}
    (h : |W.pitch (.leg j) i z - W.pitch (.leg k) i z| < logPrime p) :
    j = k := by
  rw [pitch_leg, pitch_leg, abs_lt] at h
  have : |j - k| < 1 := by
    suffices |(j:ℝ) - k| < 1 by exact_mod_cast this
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_left₀ (logPrime_pos p)).mp <;> linarith [h.1,h.2]
  rw [abs_lt] at this
  omega

lemma leg_dist (j) (i) (z : W.Ray p i) :
    |W.pitch (.leg j) i z - j * logPrime p| ≤ logPrime p := by
  obtain ⟨h₁,h₂⟩ := z.1.time_mem
  obtain ⟨h₃,h₄⟩ := z.2.time_mem
  rw [abs_le,pitch_leg]; constructor <;> linarith

lemma calm_pitch (p b) : Calm (W.pitch (p:=p) b) := by
  cases b
  · exact Calm.const _
  · exact Calm.const _
  · rename_i j
    refine Calm.of_bound
      (fun i => (Patch.rel.measurable_y.comp (W.measurable_pull _ i)).stronglyMeasurable)
      (logPrime p + |j * logPrime p|) (fun i z => ?_)
    rw [Real.norm_eq_abs]
    simpa only [sub_add_cancel] using
      (abs_add_le (W.pitch (.leg j) i z - j * logPrime p) (j * logPrime p)).trans
        (add_le_add (W.leg_dist ..) le_rfl)

def contact (b : Beam) (i) (z : W.Ray p i) :=
  (patch p b).contact (W.pitch b i z)

lemma calm_contact (p b r) :
    Calm (fun i (z : W.Ray p i) => W.contact b i z r) :=
  (W.calm_pitch p b).comp (Patch.continuous_contact ..)

end Wave

lemma Patch.shift (a : Patch) (y : ℝ) : Fork.ShiftOK (a.contact y) := by
  match a with
  | .rel => exact .min .h (.scale .v (Real.exp_pos _).le)
  | .axis true _ => exact .v
  | .axis false _ => exact .h

/-- A finite list capturing all visits to an absolute pitch interval. -/
def reelSet (p : Nat.Primes) (a : ℝ) : Finset ℤ :=
  let n := ⌈(a + logPrime p) / logPrime p⌉
  Finset.Icc (-n) n

lemma Wave.reel_mem (W : Wave B) {i} {z : W.Ray p i} {j} {a}
    (hy : |W.pitch (.leg j) i z| ≤ a) :
    j ∈ reelSet p a := by
  have lj : |(j:ℝ)| ≤ (a + logPrime p) / logPrime p := by
    rw [le_div_iff₀ (logPrime_pos p)]
    nth_rw 1 [← abs_of_pos (logPrime_pos p)]
    rw [← abs_mul, abs_le]
    obtain ⟨_,_⟩ := abs_le.mp hy
    obtain ⟨_,_⟩ := abs_le.mp (W.leg_dist j i z)
    constructor <;> linarith
  rw [reelSet, Finset.mem_Icc, ← abs_le]
  exact_mod_cast lj.trans (Int.le_ceil _)

def Deck.beams (D : Deck) (p : Nat.Primes) :=
  insert .h (insert .v ((reelSet p D.span).image Beam.leg))

lemma Deck.beam_mem (D : Deck) (W : Wave B) {b i} {z : W.Ray p i}
    (hz : W.pull b i z ∈ D.zone (patch p b)) :
    b ∈ D.beams p := by
  cases b <;> simp [beams]
  exact W.reel_mem hz.2

/-- The beam visits the seat. -/
def Touch (W : Wave B) (s : Seat) (b : Beam) (i) (z : W.Ray p i) :=
  W.pull b i z ∈ s.life (patch p b)

namespace Seat.Nice

variable {s : Seat} {D : Deck} (h : s.Nice D)
include h

lemma touch_meas (W : Wave B) (b i) :
    MeasurableSet {z : W.Ray p i | Touch W s b i z} :=
  W.measurable_pull b i (h.meas _)

lemma touch_unique {b c i} {z : W.Ray p i}
    (hb : Touch W s b i z) (hc : Touch W s c i z) :
    b = c := by
  have e := hb.1.trans hc.1.symm
  cases b <;> cases c <;> simp at e ⊢
  rename_i j k
  apply W.leg_same (z:=z)
  obtain ⟨_,_,hl,hk⟩ := h.short
  have jb : W.pitch (.leg j) i z ∈ _ := hk hb.2.1
  have kc : W.pitch (.leg k) i z ∈ _ := hk hc.2.1
  rw [abs_lt]; constructor <;> linarith [jb.1,jb.2,kc.1,kc.2,length_lb p]

lemma touch_mem {b i} {z : W.Ray p i}
    (hz : Touch W s b i z) : b ∈ D.beams p :=
  D.beam_mem W (h.zone hz)

lemma tight (W : Wave B) : D.Tight (W:=W) (fun a _ => s.depth a) :=
  Deck.Tight.indicator_pitch (fun a _ => h.meas a) (fun _ _ _ hz => h.zone hz)
    (s.continuous_h.mul h.continuous)

end Seat.Nice

namespace Fork

lemma wrap_axis (f : Fork) (y : ℝ) (j : Bool) (p : Nat.Primes) {x} (hx : 0 < x) :
    f.wrap ((Patch.axis j p).contact y) x = if f.low = j then x else 1 := by
  cases j <;> cases e : f.low <;> simp [wrap, Patch.contact, e, mul, flip, hx.ne']

lemma axis_linear (f : Fork) (y : ℝ) (p : Nat.Primes) :
    f.Linear ((Patch.axis f.low p).contact y) :=
  ⟨1, fun _ hx _ => by rw [wrap_axis _ _ _ _ hx, ite_eq_left rfl, mul_one]⟩

lemma wrap_rel (f : Fork) (y : ℝ) {x} (hx : 0 < x) :
    f.wrap (Patch.rel.contact y) x =
      if f.low then min 1 (x * Real.exp y) else min x (Real.exp y) := by
  cases e : f.low <;> simp [wrap, Patch.contact, e, mul, flip]
  rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_inv_cancel_left₀ hx.ne']

lemma rel_linear (f : Fork) {y}
    (h : f.y < Real.exp (if f.low then -y else y)) :
    f.Linear (Patch.rel.contact y) := by
  refine ⟨if f.low then Real.exp y else 1, fun x hx hy => ?_⟩
  rw [wrap_rel _ _ hx]
  split
  · rename_i e
    rw [ite_eq_left e, Real.exp_neg, ← one_div] at h
    exact min_eq_right ((le_div_iff₀ (Real.exp_pos _)).mp (hy.trans h.le))
  · rename_i e
    rw [ite_eq_right e] at h
    rw [mul_one, min_eq_left (hy.trans h.le)]

end Fork

namespace Badge

variable (b : Badge H) (f : Fork)

lemma factor_axis {i p} (h : b.seat.patch = .axis i p) (y : b.y = 0) {x} (hx : 0 < x) :
    b.factor f x = if f.low = i then x else 1 := by
  rw [factor, Seat.factor,h, Fork.wrap_axis _ _ _ _ hx, y]
  simp [Seat.h]

lemma factor_rel (h : b.seat.patch = .rel) {x} (hx : 0 < x) :
    let S := Real.exp (if b.seat.low then -b.y else b.y)
    b.factor f x = if f.low = b.seat.low then min x S else min 1 (x * S) := by
  dsimp only
  rw [factor, Seat.factor,h, Fork.wrap_rel _ _ hx, Seat.h]
  cases f.low <;> cases b.seat.low <;> simp
  · rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, min_comm]
  · rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le, one_mul, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one, min_comm]

lemma weight_pos (h : H.Sound) : 0 < b.weight :=
  (h.seat _).weight h.gear _

namespace Present
variable {b} {w : W.Dot p} (e : b.Present w)
include e

lemma atPatch : patch p b.beam = b.seat.patch := e.life.exists.choose_spec.1

lemma ne (h : H.Sound) {c : Badge H} (k : c.Present w)
    (hb : b.beam ≠ c.beam) : b.index ≠ c.index := by
  obtain ⟨z,bz,cz⟩ := (e.life.and k.life).exists
  intro eq
  rw [show c.seat = b.seat by simp [seat,eq]] at cz
  exact hb ((h.seat b.index).touch_unique bz cz)

lemma axis_zero {i q} (h : b.seat.patch = .axis i q) : b.y = 0 := by
  refine tendsto_nhds_unique e.pitch (tendsto_const_nhds.congr fun z => ?_)
  have hy := e.atPatch.trans h
  revert hy
  generalize b.beam = u
  cases u <;> intro hy
  · rfl
  · rfl
  · contradiction

lemma wrap (x) :
    Tendsto (fun z => f.wrap (W.contact b.beam z.1 z.2) x) w.f
      (𝓝 (f.wrap (b.seat.patch.contact b.y) x)) := by
  rw [← e.atPatch]
  exact tendsto_const_nhds.mul
    ((Patch.continuous_contact ..).continuousAt.tendsto.comp e.pitch)

lemma depth (h : H.Sound) :
    Tendsto (fun z =>
      b.seat.depth (patch p b.beam) (W.pull b.beam z.1 z.2))
      w.f (𝓝 (b.seat.h b.y * b.τ)) := by
  have c := b.seat.continuous_h.mul (h.seat b.index).continuous
  exact (c.continuousAt.tendsto.comp e.pitch).congr'
    (e.life.mono fun _ hz => (Seat.depth_of hz).symm)

end Present

lemma d_lim {L : Leak H W} (h : L.Nice) (w : W.Dot p) :
    Tendsto (fun z => W.atBeam (L.d b.index) b.beam z.1 z.2) w.f
      (𝓝 (b.d L w)) :=
  (W.calm_beam _ (h.calm b.index) b.beam).tendsto w

lemma psd_limit {ι m : Type} [Fintype m] {q : Filter ι} [q.NeBot]
    {f : ι → Matrix m m ℂ} {x}
    (h : Tendsto f q (𝓝 x)) (k : ∀ i, (f i).PosSemidef) : x.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine tendsto_nhds_unique ((show Continuous (fun x : Matrix m m ℂ => xᴴ) by fun_prop)
      |>.continuousAt.tendsto |>.comp h) ?_
    exact h.congr (fun i => (k i).isHermitian.eq.symm)
  intro y
  have c : Continuous (fun x : Matrix m m ℂ => star y ⬝ᵥ x *ᵥ y) := by fun_prop
  exact ge_of_tendsto' (c.continuousAt.tendsto.comp h)
    (fun i => (k i).dotProduct_mulVec_nonneg _)


lemma d_pos {L : Leak H W} (h : L.Nice) (w : W.Dot p) :
    (b.d L w).PosSemidef :=
  psd_limit (b.d_lim h w) (fun _ => h.pos ..)

end Badge

namespace Leak.Nice

variable {L : Leak H W} (h : L.Nice) (s : H.Sound)
include h s

lemma tight (j) : H.Tight (L.d j) :=
  ⟨h.calm j, fun _ _ _ hz => h.off _ _ _ _ (mt ((s.seat _).zone) hz)⟩

lemma tight_out (j) : H.Tight (L.out j) :=
  (h.tight s j).liftPitch (r := fun _ y d => (H.seat j).cost H.gear y * tr d)
    (fun _ => by fun_prop) (by simp)

lemma out_nonneg (j a i z) : 0 ≤ L.out j a i z :=
  mul_nonneg (s.cost ..).le (Complex.nonneg_iff.mp (h.pos j a i z).trace_nonneg).1

variable [Fintype T]

lemma tight_output : H.Tight L.output :=
  Deck.Tight.sum Finset.univ (fun j _ => h.tight_out s j)

lemma velocity_nonneg (j) : 0 ≤ L.velocity j :=
  ((h.tight_output s).along j).value_nonneg fun _ _ _ =>
    mul_nonneg (Patch.fee_nonneg ..) (Finset.sum_nonneg (fun _ _ => h.out_nonneg s ..))

end Leak.Nice

end OAI.NumberTheory.Langlands.BlochKato.SW
