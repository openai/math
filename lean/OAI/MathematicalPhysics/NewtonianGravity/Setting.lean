module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete settings (T.2)

These are the operands (besides the size index) supplied to the processor **before**
the measurements.  In particular reference chart centers etc. are _not_ included: they
are data for locating branches or operands in predictions. If the computation needs them,
it must derive them within its budget.

`Fits` is only a bound on field lengths, not a physical-use hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

section

/-- Dyadic scale, specified by the size index n. -/
abbrev scaleL (n : ℕ) : ℝ := 2 ^ n

open Filter Topology

namespace scaleL

lemma pos (n) : 0 < scaleL n := by unfold scaleL; positivity

lemma one_le (n) : 1 ≤ scaleL n := one_le_pow₀ one_le_two

lemma tendsto : Tendsto scaleL atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

lemma tendsto_rpow {a : ℝ} (ha : 0 < a) : Tendsto (fun n => scaleL n ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto

lemma tendsto_zero {a : ℝ} (ha : a < 0) : Tendsto (fun n => scaleL n ^ a) atTop (𝓝 0) :=
  (neg_neg a) ▸ (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp tendsto

end scaleL

end

/-- `false` on entrance, `true` on exit. -/
abbrev Side := Bool

/-- Short permanent fields.

The size index gives depth (and is allowed for free); `tag` can contain the role, auxiliary
signed-index metadata, branch choice, seed, site order and signs, etc.
`prog` supplies the virtual computation.
`microcode` will be a constant fixed by the installation: the code for emitting the
schedule of symbols in the protected machine.
-/
@[ext]
structure Header (D : Dim) where
  inAxis : Fin D.d
  outAxis : Fin D.d
  prog : ℕ
  microcode : ℕ
  tag : ℕ
  deriving DecidableEq, Inhabited

/-- Full local settings, including words for two mass ratios and a longitude change. -/
@[ext]
structure Setting (D : Dim) where
  head : Header D
  m0 : ℕ
  m1 : ℕ
  yaw : ℕ
  deriving DecidableEq, Inhabited

variable {D : Dim}

def Header.axis (h : Header D) (side : Side) : Fin D.d :=
  bif side then h.outAxis else h.inAxis

def Header.width (n : ℕ) := (n + 2).size ^ 2

def Knobs.massBits (k : Knobs) (n : ℕ) := ⌈1.04 * k.A * n⌉₊
def Knobs.yawBits (k : Knobs) (n : ℕ) := ⌈k.A * n⌉₊

structure Header.Fits (h : Header D) (n : ℕ) : Prop where
  prog : h.prog.size ≤ Header.width n
  microcode : h.microcode.size ≤ Header.width n
  tag : h.tag.size ≤ Header.width n

structure Setting.Fits (s : Setting D) (k : Knobs) (n : ℕ) : Prop where
  head : s.head.Fits n
  m0 : s.m0.size ≤ k.massBits n
  m1 : s.m1.size ≤ k.massBits n
  yaw : s.yaw.size ≤ k.yawBits n

def Setting.mass (s : Setting D) (k : Knobs) (n : ℕ) : ℝ × ℝ :=
  (s.m0 / 2 ^ k.massBits n, s.m1 / 2 ^ k.massBits n)

def Setting.turns (s : Setting D) (k : Knobs) (n : ℕ) : ℝ :=
  s.yaw / 2 ^ k.yawBits n

/-! The encoding is for complexity statements only (not the geometric packing). -/

def Header.data (h : Header D) :=
  ((h.inAxis, h.outAxis), h.prog, h.microcode, h.tag)

def Setting.data (s : Setting D) :=
  (s.head, s.m0, s.m1, s.yaw)

open OAI.MathematicalPhysics.NewtonianGravity.NC

instance : Encode (Header D) := .via Header.data
instance : Encode (Setting D) := .via Setting.data

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

/-- Dyadic with exponent given by (nonnegative) rate times n. -/
def grain (r : ℝ) (n : ℕ) : ℝ := ((2 : ℝ) ^ ⌈r * n⌉₊)⁻¹

theorem grain_pos (r : ℝ) (n : ℕ) : 0 < grain r n := inv_pos.mpr (pow_pos zero_lt_two _)

theorem grain_le_one (r : ℝ) (n : ℕ) : grain r n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem le_pow_ceil (r : ℝ) (n : ℕ) : ((2 : ℝ) ^ n) ^ r ≤ 2 ^ ⌈r * n⌉₊ := by
  rw [← Real.rpow_natCast_mul zero_le_two, mul_comm _ r, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)

theorem pow_ceil_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    2 ^ ⌈r * n⌉₊ ≤ ((2 : ℝ) ^ n) ^ r * 2 := by
  rw [← Real.rpow_natCast_mul zero_le_two, mul_comm _ r, ← Real.rpow_natCast,
    ← Real.rpow_add_one zero_lt_two.ne']
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (Nat.ceil_lt_add_one (mul_nonneg hr (Nat.cast_nonneg _))).le

theorem grain_le (r : ℝ) (n : ℕ) : grain r n ≤ ((2 : ℝ) ^ n) ^ (-r) := by
  rw [Real.rpow_neg (pow_nonneg zero_le_two _)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _) (le_pow_ceil _ _)

theorem le_grain {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : ((2 : ℝ) ^ n) ^ (-r) / 2 ≤ grain r n := by
  rw [Real.rpow_neg (pow_nonneg zero_le_two _), div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (pow_pos zero_lt_two _) (pow_ceil_le hr n)

open Lean Meta Mathlib.Meta.Positivity in
@[positivity OAI.MathematicalPhysics.NewtonianGravity.Three.grain _ _]
meta def positivityGrain : PositivityExt where
  eval _ p? e := match p? with
  | none => pure .none
  | some _ => do
    let e' ← withReducible <| whnf e
    unless e'.isAppOfArity ``grain 2 do throwError "not a dyadic scale"
    pure (.positive (mkAppN (mkConst ``grain_pos) e'.getAppArgs))

namespace Knobs

lemma exp_le_pad (r : ℝ) (n : ℕ) : ((2 : ℝ) ^ n) ^ r ≤ (↑(2 ^ ⌈r * n⌉₊ : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact le_pow_ceil ..

variable (k : Knobs)

/-- Analog unit. -/
abbrev h : ℕ → ℝ := grain k.A

lemma h_def (n : ℕ) : k.h n = (2 ^ k.yawBits n)⁻¹ := rfl

/-- Radix unit of the live packet. -/
abbrev live : ℕ → ℝ := grain (0.906 * k.A)

abbrev liveBits (n : ℕ) : ℕ := ⌈0.906 * k.A * n⌉₊

lemma live_def (n : ℕ) : k.live n = (2 ^ k.liveBits n)⁻¹ := rfl

/-- Shrinking factor before the final processor frame. -/
abbrev rv : ℕ → ℝ := grain (k.A / 10 ^ 6)

abbrev rvBits (n : ℕ) : ℕ := ⌈k.A / 10 ^ 6 * n⌉₊

lemma rv_def (n : ℕ) : k.rv n = (2 ^ k.rvBits n)⁻¹ := rfl

/-- The h-rv product, setting the processor offset scale.
The actual change of frame can include additional factors. -/
abbrev chi (n : ℕ) := k.h n * k.rv n

/-- Small nominal step η of CH. -/
abbrev eta : ℕ → ℝ := grain (k.lo 10200 * k.A)

abbrev etaBits (n : ℕ) : ℕ := ⌈k.lo 10200 * k.A * n⌉₊

lemma eta_def (n : ℕ) : k.eta n = (2 ^ k.etaBits n)⁻¹ := rfl

end Knobs
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Length and bit-size bounds (§CL)
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

variable {α : Type*} {l : Filter α} {n f g : α → ℕ}

namespace RateBound

variable {r s : ℝ}

lemma eventually_lt_mul (h : RateBound l n r f) (hn : Tendsto n l atTop) (hrs : r < s) :
    ∀ᶠ x in l, (f x : ℝ) < s * n x := by
  obtain ⟨t, rt, ts⟩ := exists_between hrs
  obtain ⟨k, hk⟩ := h (t - r) (sub_pos.mpr rt)
  have hkn : ∀ᶠ x in l, k / (s - t) < (n x : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).eventually (eventually_gt_atTop _)
  refine (hk.and hkn).mono fun x ⟨h₁, h₂⟩ => h₁.trans_lt ?_
  rw [add_sub_cancel, ← lt_sub_iff_add_lt', ← sub_mul]
  exact (div_lt_iff₀' (sub_pos.mpr ts)).mp h₂

lemma ceil_mul (hr : 0 ≤ r) : RateBound l n r (fun x => ⌈r * n x⌉₊) := by
  intro ε hε
  refine ⟨1, Eventually.of_forall fun x => (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hε.le) (Nat.cast_nonneg _)) _

lemma floor_mul (hr : 0 ≤ r) : RateBound l n r (fun x => ⌊r * n x⌋₊) :=
  (ceil_mul hr).mono (Eventually.of_forall fun _ => Nat.floor_le_ceil _)

lemma size_two_pow (h : RateBound l n r f) : RateBound l n r (fun x => Nat.size (2 ^ f x)) :=
  (h.add_zero (const 1)).mono (Eventually.of_forall fun _ => Nat.size_pow.le)

lemma size_mono (h : RateBound l n r (fun x => (f x).size)) (hle : ∀ᶠ x in l, g x ≤ f x) :
    RateBound l n r (fun x => (g x).size) :=
  h.mono (hle.mono fun _ => Nat.size_le_size)

lemma size_mul (hf : RateBound l n r (fun x => (f x).size))
    (hg : RateBound l n s (fun x => (g x).size)) :
    RateBound l n (r + s) (fun x => (f x * g x).size) :=
  (hf.add hg).mono (Eventually.of_forall fun _ => NC.size_mul ..)

lemma size_add (hf : RateBound l n r (fun x => (f x).size))
    (hg : RateBound l n r (fun x => (g x).size)) :
    RateBound l n r (fun x => (f x + g x).size) :=
  ((hf.maximum hg).add_zero (const 1)).mono (Eventually.of_forall fun _ => NC.size_add ..)

lemma eventually_lt_exp (h : RateBound l n r (fun x => (f x).size))
    (hn : Tendsto n l atTop) (hrs : r < s) :
    ∀ᶠ x in l, (f x : ℝ) < ((2 : ℝ) ^ n x) ^ s := by
  filter_upwards [h.eventually_lt_mul hn hrs] with x hx
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm]
  refine lt_trans ?_ (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hx)
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_size_self (f x)

lemma of_exp_bound (hr : 0 ≤ r)
    (h : ∀ᶠ x in l, (f x : ℝ) ≤ ((2 : ℝ) ^ n x) ^ r) :
    RateBound l n r (fun x => (f x).size) := by
  apply (ceil_mul hr).size_two_pow.size_mono
  filter_upwards [h] with x hx
  apply Nat.cast_le (α := ℝ) |>.mp
  exact hx.trans (Three.Knobs.exp_le_pad ..)

end RateBound

end OAI.MathematicalPhysics.NewtonianGravity.NC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter OAI.MathematicalPhysics.NewtonianGravity.NC

variable {α : Type*} {l : Filter α} {n : α → ℕ} {D : Dim}

lemma Header.tendsto_width : Tendsto Header.width atTop atTop := by
  refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (2 ^ b)).mono fun x hx => ?_
  have : b < (x + 2).size := Nat.lt_size.mpr (hx.trans (Nat.le_add_right ..))
  exact this.le.trans (Nat.le_self_pow (by decide) _)

lemma Header.polylog_width : Polylog l n (fun x => Header.width (n x)) :=
  (IsPoly.self.add (.const 2)).size_polylog.pow 2

namespace Knobs
variable (k : Knobs)

lemma rate_massBits : RateBound l n (1.04 * k.A) (fun x => k.massBits (n x)) :=
  .ceil_mul (by positivity)

lemma rate_yawBits : RateBound l n k.A (fun x => k.yawBits (n x)) :=
  .ceil_mul (by positivity)

end Knobs

private lemma pairPoly {β γ : Type*} [Encode β] [Encode γ] {f : α → β} {g : α → γ}
    (hf : IsPoly l n (fun x => (code (f x)).size))
    (hg : IsPoly l n (fun x => (code (g x)).size)) :
    IsPoly l n (fun x => (code (f x, g x)).size) :=
  ((IsPoly.const 2).mul (hf.max hg)).mono (Eventually.of_forall fun _ => size_weave ..)

private lemma axisPoly {f : α → Fin D.d} : IsPoly l n (fun x => (code (f x)).size) :=
  (IsPoly.const D.d.size).mono (Eventually.of_forall fun x => Nat.size_le_size (f x).isLt.le)

lemma Header.poly {h : α → Header D}
    (hf : ∀ᶠ x in l, (h x).Fits (n x)) :
    Polylog l n (fun x => (code (h x)).size) := by
  change Polylog l n (fun x => (code (h x).data).size)
  unfold data
  exact pairPoly (pairPoly axisPoly axisPoly)
    (pairPoly (polylog_width.mono (hf.mono fun _ => Fits.prog))
      (pairPoly (polylog_width.mono (hf.mono fun _ => Fits.microcode))
        (polylog_width.mono (hf.mono fun _ => Fits.tag))))

lemma Setting.poly {k : Knobs} {s : α → Setting D}
    (hf : ∀ᶠ x in l, (s x).Fits k (n x)) :
    IsPoly l n (fun x => (code (s x)).size) := by
  change IsPoly l n (fun x => (code (s x).data).size)
  unfold data
  exact pairPoly (Header.poly (hf.mono fun _ => Fits.head)).poly
    (pairPoly (k.rate_massBits.poly.mono (hf.mono fun _ => Fits.m0))
      (pairPoly (k.rate_massBits.poly.mono (hf.mono fun _ => Fits.m1))
        (k.rate_yawBits.poly.mono (hf.mono fun _ => Fits.yaw))))

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! Header width (§CB–CD). -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

/-- Width for header tracks (memory, counter etc.; distinct from the width
`Header.width` of the short permanent fields). -/
def Knobs.width (k : Knobs) (n : ℕ) := ⌈k.ν * n⌉₊

/-- Number of token addresses on a through strip (§CD). -/
def Knobs.stripLen (k : Knobs) (n : ℕ) : ℕ := 2 ^ ⌈k.lo 32400 * n⌉₊

theorem Knobs.rate_width (k : Knobs) {α : Type*} {l : Filter α} {n : α → ℕ} :
    RateBound l n k.ν (fun a => k.width (n a)) :=
  .ceil_mul (by positivity)

theorem Knobs.tendsto_width (k : Knobs) : Tendsto k.width atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [
    ((RateBound.const b).eventually_lt_mul (n := id) tendsto_id (show 0 < k.ν by positivity))]
    with n hn
  exact Nat.cast_le.mp (hn.le.trans (Nat.le_ceil _))

end OAI.MathematicalPhysics.NewtonianGravity.Three
