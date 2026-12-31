module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Effect
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.WashStatement

/-!
# Linear gates: wash-shift-wash and ladder

From the primitives (`Parts`, including quadratic for later files), we build

* `Parts.send`: calibrated propagation to selected branches.
* `Parts.tune`: also set each gain up to 8 (single branch).
* `Parts.set`: also level changes and larger gains.

## Calibration

See Paper I, "Arithmetic with scalar packets". For each dock arm of a wash,
the predicted gain on translated canonical packets is real and continuous in
the third-coordinate translation. Our fixed sampling bump is near a node of
the Gaussian dipole, with normalized read one on the untranslated dipole;
shifting to read farther on either side of the node affords gains of either
sign with room. We tune using the *calibrated* scalar, not the limit, so
repeat-use error can be kept to the implementation error.

'Boost' here includes the gain factor from a preliminary centered wash.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set
open scoped ComplexConjugate FastVector

namespace VorticityPreparation.LocalizedVorticity.WashKit

@[expose] public section

/-- Model scalar gain of a wash-shift-wash, as a function of the shift. -/
def boost (k : WashKit) (d : Dock) (t : ℝ) : ℝ :=
  k.gain * (k.scalar d (shift (t • unitVec 2) k.profile)).re

structure Tunable (k : WashKit) : Prop where
  cast (d t) : (k.boost d t : ℂ) = k.gain * k.scalar d (shift (t • unitVec 2) k.profile)
  zero (d) : k.boost d 0 ∈ Icc (1 / 2) 2
  covers (d) (g : ℝ) (hg : |g| ≤ 8) : ∃ t ∈ Icc (-1) 1, k.boost d t = g

end

variable {k : WashKit} {N : ℝ}

private theorem continuous_scalar_shift (h : k.Good N) (d : Dock) :
    Continuous (fun y => k.scalar d (shift y k.profile)) := by
  have hc := h.toIsPacket.compact.uniformContinuous_of_continuous h.smooth.continuous
  apply UniformContinuous.continuous
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have hC : 0 < readCost := lt_of_lt_of_le (by norm_num) ten_le_readCost
  obtain ⟨δ, hd, hh⟩ := Metric.uniformContinuous_iff.mp hc
    (ε / 2 / readCost) (by positivity)
  refine ⟨δ, hd, fun {a b} hab => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have aux : readCost * (ε / 2 / readCost) < ε := by
    rw [mul_div_cancel₀ _ hC.ne']
    exact half_lt_self hε
  refine lt_of_le_of_lt (h.bound d fun x => ?_) aux
  exact (dist_eq_norm _ _).symm.trans_le (hh (by rwa [dist_sub_left])).le

private theorem boost_cast (h : k.Good N) (d : Dock) (t : ℝ) :
    (k.boost d t : ℂ) = k.gain * k.scalar d (shift (t • unitVec 2) k.profile) := by
  unfold boost
  rw [Complex.ofReal_mul]
  congr 1
  apply Complex.conj_eq_iff_re.mp
  rw [← h.conj_eq]
  congr 1
  exact funext fun _ => h.real _

private theorem continuous_boost (h : k.Good N) (d : Dock) :
    Continuous (k.boost d) :=
  continuous_const.mul (Complex.continuous_re.comp
    ((continuous_scalar_shift h d).comp (continuous_id.smul continuous_const)))

-- The Gaussian factor doesn't change too much under a unit shift.
private theorem gauss_ratio (x y : R3) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ ‖x‖ + 1) :
    (1 / 4) * gaussianKernel (1 : ℝ) x ≤ gaussianKernel (1 : ℝ) y := by
  rw [gaussianKernel_real, gaussianKernel_real, mul_left_comm, mul_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, hx]

-- On support of the sampling bump, x₂ is small positive.
-- Shift ±1 sweeps to a much larger factor of either sign.
private theorem sample {x : R3} (hx : chi x ≠ 0) {s : ℝ} (hs : s = -1 ∨ s = 1) :
    -s * (template (x - s • unitVec 2) 1).re ≤ 20 * (template x 1).re := by
  let y := x - s • unitVec 2
  have hy : ‖y‖ ≤ ‖x‖ + 1 := by
    have he : ‖s • (unitVec 2 : R3)‖ = 1 := by
      rw [norm_smul, norm_unitVec, mul_one]
      rcases hs with rfl | rfl <;> simp
    exact (norm_sub_le ..).trans_eq (by rw [he])
  have e2 : y 2 = x 2 - s := by simp [y]
  have ht := abs_lt.mp (chi_support hx).2.2
  have hj : -s * (-y 2 / 2) ≤ -(9 / 20) := by
    rw [e2]
    rcases hs with rfl | rfl <;> linarith only [ht]
  change -s * (template y 1).re ≤ _
  rw [template_one, Complex.ofReal_re, ← mul_assoc, template_one, Complex.ofReal_re,
    ← mul_assoc]
  calc
    _ ≤ -(9 / 20) * gaussianKernel (1 : ℝ) y :=
      mul_le_mul_of_nonneg_right hj (gaussianKernel_nonneg ..)
    _ ≤ -(9 / 20) * ((1 / 4) * gaussianKernel (1 : ℝ) x) :=
        mul_le_mul_of_nonpos_left (gauss_ratio x y (norm_lt_one_of_chi hx).le hy) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (gaussianKernel_nonneg ..)

private theorem cont_shift (y : R3) : Continuous (shift y template) :=
  contDiff_template.continuous.comp (continuous_id.sub continuous_const)

private theorem read_endpoint {s : ℝ} (hs : s = -1 ∨ s = 1) :
    20 ≤ -s * (readChi (shift (s • unitVec 2) template)).re :=
  readChi_compare (cont_shift _) (fun _ hx => sample hx hs)

private theorem tap_shift (d : Dock) (s : ℝ) :
    d.tap (shift (s • unitVec 2) template) =
      readChi (shift (s • unitVec 2) template) := by
  have eq : shift (s • unitVec 2) template ∘ Dock.flipX =
      shift (s • unitVec 2) template := by
    funext x
    have h : Dock.flipX x - s • unitVec 2 = Dock.flipX (x - s • unitVec 2) := by
      ext i
      fin_cases i <;> simp
    exact (congrArg template h).trans (Dock.template_flipX _)
  rw [Dock.tap, eq, ite_self]

private theorem scalar_close (h : k.Good N) (d : Dock) (s : ℝ) :
    |(k.scalar d (shift (s • unitVec 2) k.profile)).re -
      (readChi (shift (s • unitVec 2) template)).re| ≤
        (readCost + 2) * N ^ (-10 : ℝ) := by
  rw [← tap_shift d, ← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  let T := shift (s • unitVec 2) template
  have h2 := h.close d (W := T) (cont_shift _) (A := 2) fun _ => norm_template _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (k.scalar d T) _).trans ?_
  rw [add_mul, mul_comm 2, ← map_sub]
  exact add_le_add (h.bound d fun _ => h.profile_close _) h2

public theorem Good.tunable (h : k.Good N) (hg : N ^ (-10 : ℝ) ≤ 1 / 4)
    (he : (readCost + 2) * N ^ (-10 : ℝ) ≤ 1 / 4) : k.Tunable := by
  have box {x : ℝ} (hx : |x - 1| ≤ 1 / 4) : x ∈ Icc (1 - 1 / 4) (1 + 1 / 4) := by
    rwa [← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq]
  have g := box (h.gain_close.trans hg)
  have glo : 1 / 2 ≤ k.gain := le_trans (by norm_num) g.1
  have gpos : 0 < k.gain := by pay [glo]
  have hc d s := (scalar_close h d s).trans he
  refine ⟨boost_cast h, fun d => ?_, fun d r hr => ?_⟩
  · have h0 := hc d 0
    have hz : shift ((0 : ℝ) • unitVec 2) template = template :=
      funext fun _ => by simp [shift]
    rw [hz, readChi_template, Complex.one_re] at h0
    exact ⟨le_trans (by norm_num) (mul_le_mul g.1 (box h0).1 (by norm_num) gpos.le),
      (mul_le_mul_of_nonneg g.2 (box h0).2 gpos.le (by norm_num)).trans (by norm_num)⟩
  · refine intermediate_value_Icc' (by norm_num) (continuous_boost h d).continuousOn ?_
    have bd : |r / k.gain| ≤ 16 := by pay [glo, hr]
    constructor
    · apply (le_div_iff₀' gpos).mp
      linarith only [abs_le.mp bd, abs_le.mp (hc d 1), read_endpoint (.inr rfl)]
    · apply (div_le_iff₀' gpos).mp
      linarith only [abs_le.mp bd, abs_le.mp (hc d (-1)), read_endpoint (.inl rfl)]

end VorticityPreparation.LocalizedVorticity.WashKit

end

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity
open Lens Set

namespace Gate
open scoped Gate.Pay

variable {p : Cell} {r : Rig} {R : ℝ} {k : WashKit}

/-- Inputs from the primitive builders. -/
structure Parts (p : Cell) (r : Rig) (R : ℝ) (k : WashKit) : Prop where
  space : R ∈ Icc 1 p.E
  good : k.Good p.N
  tunable : k.Tunable
  wash : Wash.Builder p r R k
  move : SlotMove.Builder p r R
  quad : Quad.Builder p r R

theorem Parts.reg (D : Parts p r R k) : k.toRegister.Good p.N :=
  D.good.toGood

open Analysis.AsymptoticField Filter in
theorem build_parts [Wash.API] [SlotMove.API] [Quad.API] :
    ForPockets (fun p r R => Parts p r R (Wash.kit p.N)) := by
  obtain ⟨W, hW, wash⟩ := Wash.canonical_kit.builder
  obtain ⟨M, _, move⟩ := SlotMove.API.build
  obtain ⟨Q, _, quad⟩ := Quad.API.build
  let C := max (max W M) Q
  have hC : 1 ≤ C := le_max_of_le_left (le_max_of_le_left hW)
  refine ⟨C, hC, ?_⟩
  intro _ p r R a g s b h hsize
  have small {t : ℝ} (ht : t ≤ C) : t * a ≤ g :=
    (mul_le_mul_of_nonneg_right ht h.width.le).trans hsize
  have ha : a ≤ g := by simpa using small hC
  have hw := wash h (small (le_max_of_le_left (le_max_left ..)))
  have hm := move h (small (le_max_of_le_left (le_max_right ..)))
  have hq := quad h (small (le_max_right ..))
  filter_upwards [h.cash, h.space ha, h.tendsto_N.eventually Wash.canonical_kit.good,
    hw, hm, hq] with i cash hs hk hw hm hq
  exact ⟨hs, hk, hk.tunable (by pay) (by pay), hw, hm, hq⟩

/-!
## Wash-shift-wash

From many input ports to many output ports. An output takes its weight
directly from its parent; its ideal scalar signal is the parent's reading
times the calibrated boost for the shift and output branch.
-/

variable {ι κ : Type}

abbrev Valid (p : Cell) (B : ℝ) (w : Wire ι) :=
  w.Valid p (p.N ^ (0.5 : ℝ)) B

/-- Array at active grid points. -/
structure Ready (p : Cell) (R : ℝ) [Fintype ι] (x : ι → R3) : Prop extends Seated p R x where
  sink (i) : WashSink p.N (p.h⁻¹ • x i)

/-- Signals pass to children with prescribed gains; ink inherited. -/
def broadcast (p : Cell) (k : WashKit) (par : κ → ι) (g : κ → ℝ) : WireSpec ι κ where
  pre := Valid p (p.E ^ (1e-8 : ℝ))
  post x y := Effect p k.toRegister y (fun b i => x.ink b (par i))
    (fun i => g i * x.read k.toRegister (par i)) (p.E ^ (-2.92 : ℝ))

theorem Ready.ports [Fintype ι] {x : ι → R3} (hx : Ready p R x) :
    WashPorts p p.N x x (fun _ => .center) id (fun _ => .center) :=
  WashPorts.center hx.sink

variable {u v : ι → R3} {w : κ → R3}

variable {par : κ → ι} {arm : κ → Dock} {z : ι → ℝ} {g : κ → ℝ}

namespace Broadcast
variable (D : Parts p r R k)
include D

theorem wash [Fintype ι] [Fintype κ] {d : ι → Dock}
    (hs : Seated p R u) (hp : WashPorts p p.N u w d par arm)
    (T : Clock p r) : Build p r T 1 u w (Wash.spec p k par arm) :=
  Build.tick (D.wash hs hp _ _ (T.increment 0))

/-- The model scalar through both washes and the shift. -/
theorem predict (W : VF) (d : Dock) (t : ℝ) :
    k.scalar d (shift (t • unitVec 2) (k.scalar .center W • k.profile)) =
      k.boost d t * k.read W := by
  change k.scalar d (k.scalar .center W • shift (t • unitVec 2) k.profile) = _
  rw [map_smul, smul_eq_mul, D.good.center, D.tunable.cast, mul_right_comm]

/-- The move may have a larger output window (also used for book-length hops). -/
theorem verify [Cash p] {U : ℝ} (hU : U ≤ p.N ^ (0.3 : ℝ))
    (hg : ∀ i, k.boost (arm i) (z (par i)) = g i) :
    ((Wash.spec p k id (fun _ => .center)).seq
      ((SlotMove.spec p k.toRegister U (Routed.vertical ∘ z)).seq
        (Wash.spec p k par arm))).Refines (broadcast p k par g) := by
  intro x hx
  -- First, the centered wash.
  change Valid p _ x at hx
  refine Contract.step ?_ fun y hy => ?_
  · exact hx.mono (by pay) (by pay) (by pay)
  let t i := k.scalar .center (x.f i)
  have ht (i) : ‖t i‖ ≤ p.E ^ (5e-8 : ℝ) :=
    (D.good.bound _ (hx.sup i)).trans (by pay)
  change Effect p k.toRegister y x.ink t _ at hy

  -- Move these canonical packets; translate the profile with the chosen shift.
  refine Contract.step ?_ fun m hm => ?_
  · refine hy.valid D.reg (by pay) (fun i => ?_) (fun b i => ?_)
    · pay [ht i]
    · pay [hx.coeff b i]
  change SlotMove.Outcome .. at hm
  let X i := shift (z i • unitVec 2) (t i • k.profile)
  have err (i) : SupLe (m.f i - X i) (p.E ^ (-2.922 : ℝ)) := by
    unfold X
    rw [← Terminal.Look.map_no_turn]
    exact (hm.close (by pay [ht i]) le_rfl (hy.near i)).mono (by pay)
  have ink b i : m.ink b i = x.ink b i := by rw [hm.ink, hy.ink]

  -- Final wash. Check its input, then verify the tuned output.
  refine ⟨?_, fun y' hy' => ?_⟩
  · refine ⟨fun i => (hm.packet i).mono (by pay [hU]), fun i => ?_, fun b i => ?_⟩
    · have hX : SupLe (X i) (‖t i‖ * 10) := fun _ => D.reg.bd.smul (t i) _
      have hm := (err i).add hX
      rw [sub_add_cancel] at hm
      exact hm.mono (by pay [ht i])
    · rw [ink]
      pay [hx.coeff b i]

  change Effect .. at hy'
  refine hy'.change D.reg (fun b i => ink b _) (fun i => ?_)
  have heq : k.scalar (arm i) (X (par i)) = g i * x.read k.toRegister (par i) := by
    rw [← hg]
    exact predict D _ _ _
  rw [← heq, ← map_sub]
  pay [D.good.bound (arm i) (err (par i))]

end Broadcast

variable [Fintype ι] [Fintype κ]
variable [Cash p]

theorem Parts.send (D : Parts p r R k) {d : ι → Dock}
    (hu : Ready p R u) (hv : Seated p R v) (hr : Routed p u v z)
    (hp : WashPorts p p.N v w d par arm)
    (hg : ∀ i, k.boost (arm i) (z (par i)) = g i)
    (T : Clock p r) :
    Build p r T 3 u w (broadcast p k par g) := by
  let S := T.drop 1
  have move := Build.tick (T := S)
    (D.move D.reg hr.pose hu.toSeated hv (S.increment 0))
  exact ((Broadcast.wash D hu.toSeated hu.ports T).seq
    (move.seq (Broadcast.wash D hv hp _))).verify (Broadcast.verify D (by pay) hg)

theorem Parts.tune (D : Parts p r R k) {s : ι → ℝ}
    (hu : Ready p R u) (hv : Ready p R v)
    (hs : ∀ i, |s i| ≤ 8)
    (hr : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) → Routed p u v (fun i => f (s i)))
    (T : Clock p r) :
    Build p r T 3 u v (broadcast p k id s) := by
  -- A tuning table on all of ℝ, to respect shared lanes (`hr`).
  let clip := projIcc (-8 : ℝ) 8 (by norm_num)
  choose f hf he using fun t => D.tunable.covers .center _ (abs_le.mpr (clip t).property)
  refine D.send hu hv.toSeated (hr f (fun t => abs_le.mpr (hf t))) hv.ports (fun i => ?_) T
  exact (he _).trans (congrArg Subtype.val (projIcc_of_mem _ (abs_le.mp (hs i))))

end Gate

/-!
## Setting, with level changes

To change level by a factor d ∈ [1/2,2], tune a broadcast for gain d
and reinterpret (relevel) its output. The reading in normalized units
then only suffers an additive error: the tuning and canonical-profile
comparison are for the actual input.

For general target level t and gain s (independently per lane), do this
repeatedly with the stride corresponding to level change G*t, for G
large enough to bound s. Finish with a broadcast with gain s/G and
reinterpret the result to remove the extra level factor G.
-/

/-! ### Iterating an operation, then doing another -/

namespace Contract
variable {X Y : Type*}

def loop (A : Contract X X) (B : Contract X Y) : ℕ → Contract X Y
  | 0 => B
  | n + 1 => A.seq (A.loop B n)

/-- Verification with a loop invariant. -/
theorem invariant {A : Contract X X} {B : Contract X Y}
    {x : X} {Q : Y → Prop} {n : ℕ} (I : ℕ → X → Prop)
    (h : I 0 x)
    (step : ∀ j, j < n → ∀ x, I j x → A.wp x (I (j + 1)))
    (finish : ∀ x, I n x → B.wp x Q) :
    (A.loop B n).wp x Q := by
  induction n generalizing I x with
  | zero => exact finish _ h
  | succ n ih =>
    have he := step 0 (Nat.succ_pos _) x h
    exact Contract.step he.1 fun y hy =>
      ih (fun j => I (j + 1)) (he.2 y hy)
        (fun j hj => step (j + 1) (Nat.succ_lt_succ hj)) finish

end Contract

namespace Gate
open scoped Gate.Pay

variable {p : Cell} {r : Rig} {ι κ : Type}

theorem Build.loop [Fintype ι] [Fintype κ]
    {u : ι → R3} {v : κ → R3} {A : WireSpec ι ι} {B : WireSpec ι κ} {l m : ℕ}
    (h : ∀ T, Build p r T l u u A) (k : ∀ T, Build p r T m u v B)
    (T) (n : ℕ) :
    Build p r T (l * n + m) u v (A.loop B n) := by
  induction n generalizing T with
  | zero => simpa [Contract.loop] using k T
  | succ n ih =>
    rw [mul_add, mul_one, add_comm (l * n), add_assoc]
    exact (h T).seq (ih _)

/-! ### Setting contract -/

/-- Input valid, and also ink in bounds at the final level. -/
structure Both (p : Cell) (t : ι → ℝ) (B : ℝ) (x : Wire ι) : Prop where
  valid : Valid p B x
  scaled (b i) : ‖t i * x.ink b i‖ ≤ B * p.unit

/-- Routing, level changes `t` in `levelRange`, and multiplications by known
real scalars `s`, without duplicating or merging. -/
def setter (p : Cell) (r : Register) (t s : ι → ℝ) : WireSpec ι ι where
  pre := Both p t (p.E ^ (1e-10 : ℝ))
  post x y :=
    Effect p r y (fun b i => t i * x.ink b i) (fun i => s i * x.read r i)
      (p.E ^ (-2.916 : ℝ))

/-- We require the centers and parameter classes to permit shifts from
source to destination and also locally. -/
def Routes (p : Cell) (c c' : ι → R3) (t s : ι → ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, (∀ x y, |f x y| ≤ 1) →
    Routed p c c' (fun i => f (t i) (s i))

/-! ### Ladder invariant -/

namespace Setter

abbrev G (p : Cell) := p.E ^ (1e-11 : ℝ)

def d (p : Cell) [p.Knob] (t : ι → ℝ) (i : ι) := p.stride (G p * t i)

/-- Loop invariant; control the reading error *additively* across steps. -/
structure Inv (p : Cell) [p.Knob] (reg : Register) (t : ι → ℝ) (x : Wire ι) (n : ℕ)
    (y : Wire ι) : Prop where
  valid : Valid p (p.E ^ (1e-8 : ℝ)) y
  ink b i : y.ink b i = (d p t i : ℂ) ^ n * x.ink b i
  close i : ‖y.read reg i - x.read reg i‖ ≤ n * p.E ^ (-2.918 : ℝ)

variable [Cash p] [p.Knob] {reg : Register} {t s : ι → ℝ} {x y : Wire ι} {n : ℕ}
variable (ht : ∀ i, t i ∈ p.levelRange)

theorem init (hx : Both p t (p.E ^ (1e-10 : ℝ)) x) : Inv p reg t x 0 x :=
  ⟨hx.valid.mono (by pay) le_rfl (by pay), by simp, by simp⟩

theorem Inv.bound (hy : Inv p reg t x n y) (hr : reg.Good p.N)
    (hx : Both p t (p.E ^ (1e-10 : ℝ)) x) (hn : n ≤ p.rungs) (i) :
    ‖y.read reg i‖ ≤ p.E ^ (1e-9 : ℝ) := by
  refine (norm_le_norm_sub_add _ (x.read reg i)).trans ?_
  pay [hy.close i, hx.valid.bound hr i, (Nat.cast_le (α := ℝ)).mpr hn, Nat.cast_nonneg (α := ℝ) n]

include ht

theorem total_pos (i : ι) : 0 < G p * t i :=
  mul_pos (by pay) (Cell.level_pos (ht i))

theorem limits (i) : d p t i ∈ Icc (1 / 2) 2 :=
  Cell.stride_mem ⟨by pay, by pay⟩ (ht i)

/-- Ink does not exceed the bound from the endpoint levels. -/
theorem weight (hx : Both p t (p.E ^ (1e-10 : ℝ)) x) (hn : n ≤ p.rungs) (b i) :
    ‖(d p t i : ℂ) ^ n * x.ink b i‖ ≤ p.E ^ (1e-8 : ℝ) * p.unit := by
  have hu : d p t i ^ n ≤ max 1 (G p * t i) := Cell.stride_between (total_pos ht i) hn
  rw [← Complex.ofReal_pow]
  pay [hu, pow_nonneg (show 0 ≤ d p t i from (p.stride_pos _).le) n,
    hx.valid.coeff b i, hx.scaled b i, Cell.level_pos (ht i)]

theorem next (hr : reg.Good p.N) (hx : Both p t (p.E ^ (1e-10 : ℝ)) x)
    (hy : Inv p reg t x n y) (hn : n < p.rungs) {z : Wire ι}
    (hz : Effect p reg z y.ink (fun i => d p t i * y.read reg i) (p.E ^ (-2.92 : ℝ))) :
    Inv p reg t x (n + 1) (z.relevel (d p t)) := by
  have ef : Effect p reg (z.relevel (d p t))
      (fun b i => (d p t i : ℂ) ^ (n + 1) * x.ink b i) (y.read reg) (p.E ^ (-2.919 : ℝ)) := by
    refine hz.relevel hr (fun b i => ?_) (fun i => ?_)
    · rw [hy.ink, pow_succ', mul_assoc]
    · have hd : (d p t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.stride_pos _).ne'
      rw [inv_mul_cancel_left₀ hd, sub_self, norm_zero]
      pay [(limits ht i).1]
  refine ⟨ef.valid hr (by pay) (fun i => ?_) (weight ht hx hn), ef.ink, fun i => ?_⟩
  · pay [hy.bound hr hx hn.le i]
  · rw [Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y.read reg i) _).trans ?_
    exact add_le_add ((ef.read hr i).trans (by pay)) (hy.close i)

theorem finish (hr : reg.Good p.N) (hs : ∀ i, |s i| ≤ G p)
    (hy : Inv p reg t x p.rungs y) {z : Wire ι}
    (hz : Effect p reg z y.ink (fun i => ↑(s i / G p : ℝ) * y.read reg i)
      (p.E ^ (-2.92 : ℝ))) :
    (setter p reg t s).post x (z.relevel (fun _ => (G p)⁻¹)) := by
  have hG : (G p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by pay)
  refine hz.relevel hr (fun b i => ?_) (fun i => ?_)
  · rw [hy.ink, ← Complex.ofReal_pow, d, Cell.stride_pow _ (total_pos ht i),
      Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, inv_mul_cancel_left₀ hG]
  · rw [Complex.ofReal_inv, inv_inv, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hG,
      ← mul_sub]
    pay [hy.close i, hs i]

end Setter

open Setter

variable {R : ℝ} {k : WashKit} [Cash p] [p.Knob]

theorem Parts.set [Fintype ι] (D : Parts p r R k)
    {u v : ι → R3} {t s : ι → ℝ}
    (hu : Ready p R u) (hv : Ready p R v) (route : Routes p u v t s)
    (ht : ∀ i, t i ∈ p.levelRange) (hs : ∀ i, |s i| ≤ G p) (T : Clock p r) :
    Build p r T (3 * (p.rungs + 1)) u v (setter p k.toRegister t s) := by
  -- Gain d and reinterpret at level multiplied by d.
  have hd i : |d p t i| ≤ 8 := by pay [(limits ht i).1, (limits ht i).2]
  have step T := (D.tune hu hu hd
    (fun f hf => (route (fun a _ => f (p.stride (G p * a))) (fun _ _ => hf _)).stay)
    T).post u (Wire.hol_relevel (d p t))

  -- Gain s/G and reinterpret at level divided by G.
  have hl i : |s i / G p| ≤ 8 := by pay [hs i]
  have last T := (D.tune hu hv (s := fun i => s i / G p) hl
    (fun f hf => route (fun _ b => f (b / G p)) (fun _ _ => hf _))
    T).post v (Wire.hol_relevel (fun _ => (G p)⁻¹))

  refine (Build.loop step last T p.rungs).verify ?_
  intro x hx
  refine Contract.invariant (Inv p k.toRegister t x) (init hx) ?_ ?_
  · intro j hj y hy
    refine Contract.step hy.valid fun z hz => ?_
    exact repack_wp (Wire.mass_relevel (fun _ => p.stride_pos _) _ _ _)
      (next ht D.reg hx hy hj hz)
  · intro y hy
    refine Contract.step hy.valid fun z hz => ?_
    exact repack_wp (Wire.mass_relevel (fun _ => by pay) _ _ _)
      (finish ht D.reg hs hy hz)

end Gate
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
