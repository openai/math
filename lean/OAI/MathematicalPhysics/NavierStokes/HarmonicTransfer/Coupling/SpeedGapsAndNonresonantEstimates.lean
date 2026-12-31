module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coupling.Spec
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.ConstructionAndBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic

/-!
# Speed gaps and nonresonant estimates

Paper II A.8.7. We use the leading-order speed centers
`1 + (D/K) offset` (accurate within `1/K`). For a pair of active waves
forcing a critical wave, the three centers are separated at scale `D/K`.
We will do pointwise estimates in the core only (throughout
retarded transport, left support makes these sufficient).

First derive the weight balance and the compensated error estimate
`compensate`. Then estimate the characteristic primitives (`Ready`).
Finally prepare the linear responses to pressure and grating on each
bank (`Source`) with bounds in terms of input budgets (`Budget`).
-/

open OAI.Analysis AsymptoticField.Tropical
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Coupling
open AsymptoticField FrequencyGraph
open scoped FastCol

variable [Scale]

def center (l : Label) : 𝓡 := 1 + D / K * fixed (offset l)

omit [Scale] in
lemma Spaced.flip {i j k} (h : Spaced i j k) : Spaced i k j :=
  ⟨h.ik, h.ij, h.jk.symm⟩

variable {i j k : Label}

lemma center_sub (i j : Label) :
    center i - center j = D / K * fixed (offset i - offset j) := by
  rw [center, center, fixed_sub, mul_sub, add_sub_add_left_eq_sub]

lemma center_sub_mul (h : offset i ≠ offset j) : (center i - center j) * invGap i j = 1 := by
  rw [center_sub, invGap, mul_mul_mul_comm, ← fixed_mul,
    mul_inv_cancel₀ (sub_ne_zero.mpr h), fixed_one, mul_one, div_mul_div_cancel₀, div_self]
  all_goals exact (cpowN_pos _).ne'

lemma norm_center_sub (h : offset i ≠ offset j) :
    ‖center i - center j‖ = ‖D‖ / ‖K‖ := by
  rw [center_sub, norm_mul, norm_div, norm_fixed (sub_ne_zero.mpr h), mul_one]

/-! ## Detuning weights -/

structure Wave (l : Label) : Prop where
  isK : Label.isK l
  plate : Label.j l = 0

lemma Wave.norm_κ (h : Wave i) : ‖Width.wide.κ i‖ = ‖K‖ :=
  (Width.norm_κ_wide _).trans h.isK.norm_ω

lemma norm_detune_center {l : Label} (hl : Wave l) :
    ‖center l * Width.wide.κ l - Label.ω l‖ ≤ 1 := by
  change ‖_ * (K * fixed (Label.a l) + D * fixed (Label.b l) + Label.j l * kd) - _‖ ≤ _
  rw [Label.ω_apply, hl.plate]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
  have h : (D / K * fixed (offset l)) * (K * fixed (Label.a l)) =
      -(D * fixed (Label.b l)) := by
    rw [mul_mul_mul_comm, div_mul_cancel₀ _ (cpowN_pos _).ne', ← fixed_mul,
      offset_mul, fixed_neg, mul_neg D]
  rw [center, add_mul, one_mul, mul_add, h, add_assoc, add_neg_cancel_left, add_sub_cancel_left]
  trop

def w (q : 𝓡) (i : Label) : ℝ := max 1 (‖K‖ * ‖q - center i‖)

@[scoped trop_rule]
lemma w_one (q i) : Trop.Trigger (w q i) (1 ≤ w q i) := le_max_left _ _

lemma w_dist (q i) : ‖q - center i‖ ≤ w q i / ‖K‖ := by
  unfold w
  trop

lemma w_le_K {q : 𝓡} (hq : ‖q‖ ≤ 1) (i) : w q i ≤ ‖K‖ := by
  unfold w center
  trop

lemma w_eq_detune (hi : Wave i) (q : 𝓡) :
    w q i = max 1 ‖Width.wide.κ i * q - Label.ω i‖ := by
  rw [mul_comm _ q, ← sub_add_sub_cancel (q * Width.wide.κ i) (center i * Width.wide.κ i),
    ← sub_mul, w]
  trop [norm_detune_center hi, hi.norm_κ]

def lightest (q : 𝓡) (i j k : Label) : ℝ := min (w q i) (min (w q j) (w q k))

@[scoped trop_rule]
lemma lightest_one (q i j k) : Trop.Trigger (lightest q i j k) (1 ≤ lightest q i j k) := by
  unfold lightest Trop.Trigger
  trop

lemma w_pair (h : offset i ≠ offset j) (q) : ‖D‖ ≤ w q i ∨ ‖D‖ ≤ w q j := by
  have hg := norm_center_sub h
  rw [← sub_sub_sub_cancel_left _ _ q] at hg
  rw [← le_max_iff]
  trop [hg, w_dist q i, w_dist q j]

/-- Two or three nonresonant factors suffice to pay the width cost. -/
lemma Spaced.balance (h : Spaced i j k) (q) :
    ‖D‖ * lightest q i j k ≤ w q i * w q k ∧
    ‖D‖ ^ 2 * lightest q i j k ≤ w q i * w q j * w q k := by
  unfold lightest
  constructor
  · trop [w_pair h.ik q]
  · trop [w_pair h.ij q, w_pair h.ik q, w_pair h.jk q]

lemma nearest (q : 𝓡) (i j k) : ∃ c ∈ ({center i, center j, center k} : Finset 𝓡),
    ‖q - c‖ ≤ lightest q i j k / ‖K‖ := by
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [← min_le_iff, ← min_le_iff, lightest, ← min_div_div_right (norm_nonneg _),
    ← min_div_div_right (norm_nonneg _)]
  exact min_le_min (w_dist q i) (min_le_min (w_dist q j) (w_dist q k))

/-! ## Pointwise bookkeeping

The following bounds are used on the core, at each speed separately.
`uCost` pays for velocity, `nCost` for density. `approxCost q i j`
pays for replacing velocity at j by -invGap(i,j) times the input.
For the three-center approximation we eventually obtain error `triadError`
divided by the lightest weight; this estimate is ready for speed integration.
-/

abbrev loss : ℝ := Real.exp (20 * Ex.b)
abbrev uCost (q : 𝓡) (i : Label) : ℝ := loss * ‖K‖ / w q i
abbrev nCost (q : 𝓡) (i : Label) : ℝ := loss / w q i ^ 2
abbrev approxCost (q : 𝓡) (i j : Label) : ℝ :=
  loss * (‖K‖ / ‖D‖) * (w q i / w q j)
abbrev triadError (a b : ℝ) : ℝ :=
  loss ^ 3 * (‖K‖ / ‖D‖) ^ 2 * a * b / ‖D‖

/-- Local tolerance for the density formula before speed integration. -/
abbrev allowance (q : 𝓡) (i j k : Label) (a b : ℝ) :=
  triadError a b / lightest q i j k

variable {q : 𝓡} {a b : ℝ}

/-- Common error mechanism for replacing **two** velocity multipliers
by inverse gaps. Assuming two one-step error bounds (`hz` for the
first replacement and `hy` for the velocity to replace next),
the final error in units of `1 / nCost` has a width gain. -/
lemma compensate (h : Spaced i j k) (hb : 0 ≤ b)
    {x y v z : 𝓒} (hx : ‖x‖ ≤ a)
    (hy : ‖v + invGap i k • y‖ ≤ approxCost q i k * b)
    (hz : ‖z + invGap i j • (x * v)‖ ≤ approxCost q i j * (a * (uCost q k * b))) :
    ‖z - γ i j k • (x * y)‖ ≤ allowance q i j k a b / nCost q i := by
  have e : z - γ i j k • (x * y) =
      (z + invGap i j • (x * v)) - invGap i j • (x * (v + invGap i k • y)) := by
    rw [mul_add, mul_smul_comm, smul_add, smul_smul, ← sub_sub, add_sub_cancel_right]
    rfl
  rw [e]
  trop [hb, hx, hy, hz, h.balance q]

/-- Error in replacing a kinetic-energy cross term by a pressure product. -/
lemma energy_error (h : Spaced i j k) (hb : 0 ≤ b)
    {x y u v : 𝓒}
    (hx : ‖x‖ ≤ a) (hv : ‖v‖ ≤ uCost q k * b)
    (hx' : ‖u + invGap i j • x‖ ≤ approxCost q i j * a)
    (hy' : ‖v + invGap i k • y‖ ≤ approxCost q i k * b) :
    ‖u * v - γ i j k • (x * y)‖ ≤ allowance q i j k a b / nCost q i := by
  apply compensate h hb hx hy'
  rw [← smul_mul_assoc, ← add_mul]
  trop [hb, hx, hx', hv]

/-- Frozen velocity approximation: combine the transport equation and
the derivative bound on envelopes. Effective near speed i. -/
lemma velocity_approx (hj : Wave j) (hq : ‖q‖ ≤ 1)
    (hij : offset i ≠ offset j) {u du f df : 𝓒}
    (eqn : q * du - cI * Label.ω j * u = -df)
    (hu : ‖u‖ ≤ uCost q j * a)
    (hd : ‖du - cI * Width.wide.κ j * u‖ ≤ uCost q j * a)
    (hf : ‖df - cI * Width.wide.κ j * f‖ ≤ a) :
    ‖u + invGap i j • f‖ ≤ approxCost q i j * a := by
  let k := Width.wide.κ j
  let z := center i - center j
  let err := q * k - Label.ω j - z * k
  have he : ‖err‖ ≤ w q i := by
    have e : err = (q - center i) * k + (center j * k - Label.ω j) := by
      dsimp [err, z]
      ring
    rw [e]
    trop [w_dist q i, hj.norm_κ, norm_detune_center hj]
  have h : cI * k * (z * (u + invGap i j • f)) =
      -(df - cI * k * f) - q * (du - cI * k * u) - cI * err * u := by
    rw [mul_add, Algebra.smul_def, ← mul_assoc _ _ f,
      ← map_mul, center_sub_mul hij, map_one, one_mul]
    unfold err
    simp only [map_sub, map_mul]
    linear_combination eqn
  trop [hu, hd, hf, hq, he, congrArg norm h,
    w_le_K hq j, norm_center_sub hij, hj.norm_κ]

end HarmonicTransfer.Coupling

/-! ## On one axial fiber

Work with compact symbols (`CompactSym`) at fixed time, level, speed;
use left support (`Left`) and size on the core. We can estimate the
retarded primitive (`fret`) on this region with detuning gain. Applied
to velocity we get the crucial velocity replacement lemma `Ready.approx`.
-/

namespace HarmonicTransfer.Coupling

open AsymptoticField Packet Compact Frozen
open scoped FastCol FastPack

variable [Scale]

def CentralZ (z : 𝓡) : Prop := ‖z‖ ≤ Real.exp Ex.b

/-- Compact, left-supported symbol with a bound at one label on the core. -/
structure Ready (r : Fiber) (i : Label) (f : Qpkt) (M : ℝ) : Prop where
  compact : CompactSym .wide f
  left : Left f
  core {z} : CentralZ z → ‖f i (r.pt z)‖ ≤ M

namespace Ready

variable {r : Fiber} {z : 𝓡} {i j : Label} {f : Qpkt} {M : ℝ}

lemma nonneg (hf : Ready r i f M) : 0 ≤ M :=
  (norm_nonneg _).trans (hf.core (z := 0) (by unfold CentralZ; trop))

lemma upstream (hf : Ready r i f M) (hz : CentralZ z) (u) (hu : u ≤ z) :
    ‖f i (Frame.setZ (r.pt z) u)‖ ≤ M := by
  rw [r.setZ]
  rcases le_or_gt ‖u‖ (Real.exp Ex.b) with h | h
  · exact hf.core h
  have h0 := lt_of_not_ge (fun hu0 => h.not_ge ((AsymptoticField.norm_mono hu0 hu).trans hz))
  rw [hf.left i _ (r.dom u) h0 h, norm_zero]
  exact hf.nonneg

private lemma shifts (hz : CentralZ z) {u}
    (h : ‖u - z‖ < Width.wide.zMax⁻¹) : CentralZ u := by
  unfold CentralZ at *
  change ‖u - z‖ < 1⁻¹ at h
  trop

lemma envelope (hf : Ready r i f M) (hz : CentralZ z) :
    ‖Packet.dz f i (r.pt z) - cI * Width.wide.κ i * f i (r.pt z)‖ ≤ M := by
  refine le_trans (hf.compact.dz_est (M := M) (r.dom z) fun u hu => ?_) (one_mul _).le
  rw [r.setZ]
  exact hf.core (shifts hz hu)

lemma fret (hf : Ready r i f M) (hi : Wave i) :
    Ready r i (Compact.fret f) (Real.exp (3 * Ex.b) * M / w r.q i) := by
  refine ⟨hf.compact.fret, hf.left.fret, fun {z} hz => ?_⟩
  rw [w_eq_detune hi]
  rcases le_or_gt ‖Width.wide.κ i * r.q - Label.ω i‖ 1 with h | h
  · rw [max_eq_left h, div_one]
    exact fret_bound (r.dom _) (hf.upstream hz)
  rw [max_eq_right h.le, le_div_iff₀' (zero_lt_one.trans h)]
  refine le_trans (hf.compact.fret.frozen_gain (M := M) (r.dom z) h (fun u hu => ?_))
    (by trop [hf.nonneg])
  rw [r.setZ, show (r.pt z).2 = (r.pt u).2 from rfl,
    fret_eq hf.left i (r.dom u) (.inr (shifts hz hu))]
  exact hf.core (shifts hz hu)

lemma dz (hf : Ready r i f M) : Ready r i (Packet.dz f) (‖K‖ * M) := by
  refine ⟨hf.compact.dz, hf.left.dz, fun hz => ?_⟩
  trop [hf.envelope hz, hf.core hz, Width.wide.norm_κ_le i]

lemma lap (hf : Ready r i f M) : Ready r i (lap f) (‖K‖ * (‖K‖ * M)) := by
  refine ⟨hf.compact.lap, hf.left.lap, fun hz => ?_⟩
  rw [lap_eq, Pack.add_apply, TrigonometricField.add_apply, da_apply,
    da_apply, TrigonometricField.smul_apply, TrigonometricField.smul_apply]
  trop [hf.dz.dz.core hz, hf.core hz, Label.norm_im_le i]

lemma vel (hf : Ready r i f M) (hi : Wave i) :
    Ready r i (vel f) (uCost r.q i * M) := by
  refine ⟨hf.compact.vel, hf.left.vel, fun hz => ?_⟩
  rw [vel_eq, Pack.neg_apply, TrigonometricField.neg_apply, norm_neg]
  exact ((hf.dz.fret hi).core hz).trans (by trop [hf.nonneg])

lemma approx (hf : Ready r j f M) (hj : Wave j)
    (hij : FrequencyGraph.offset i ≠ FrequencyGraph.offset j)
    (hz : CentralZ z) :
    ‖Frozen.vel f j (r.pt z) + invGap i j • f j (r.pt z)‖ ≤ approxCost r.q i j * M := by
  have hv := hf.vel hj
  have e := stream_vel hf.left j _ (r.dom z) (.inr hz)
  rw [stream_at _ _ (r.dom z)] at e
  exact velocity_approx hj (norm_of_mem_qBand r.hq).le hij e
    (hv.core hz) (hv.envelope hz) (hf.envelope hz)

lemma den [KPop] [KPopBounds] (hf : Ready r i f M) (hi : Wave i) (s)
    (hz : CentralZ z) : ‖den s f i (r.pt z)‖ ≤ nCost r.q i * M := by
  rw [den_coeff, TrigonometricField.mul_apply, popFld_apply s (r.dom z)]
  change ‖cOfReal (popK s r.q) * _‖ ≤ _
  trop [((hf.lap.fret hi).fret hi).core hz, (KPopBounds.properties s).norm_le r.q, hf.nonneg]

end Ready

/-! ## Linear responses -/

/-- Pressure and grating inputs (K part). -/
structure Source where
  p : Skt
  b : Skt
  sharp_p : Sharp .wide p
  sharp_b : Sharp .wide b

lemma sharp_zero : Sharp .wide (0 : Skt) := ⟨.zero, map_zero _⟩

namespace Source

variable (x : Source)

def gr : Bank → Skt
  | .core => x.b
  | .spin => 0

lemma sharp_gr (s) : Sharp .wide (x.gr s) := by
  cases s
  · exact x.sharp_b
  · exact sharp_zero

lemma compile [GratingSpectrum] [GrateGood] (s) : Compilation .wide (x.gr s) :=
  compilation (x.sharp_gr s).macro (x.sharp_gr s).proj

variable [Data]

/-- Linear level pressure (including elastic response on spinning bank). -/
def lv : Bank → Ypk
  | .core => liftY x.p
  | .spin => level x.p

def load (s) := liftQ (x.lv s)

def u (s) := vel (x.load s)

/-- Linear density response including free grating. -/
def n [KPop] [GratingSpectrum] (s) := waves s (x.lv s) (x.gr s)

lemma load_core (F : Frozen.Fiber) (l z) :
    x.load .core l (F.pt z) = x.p l (F.t, z) := by
  have hz := F.dom z
  rw [load, liftQ_apply _ _ hz, lv, liftY_apply _ _ hz.1]
  rfl

lemma n_eq [KPop] [GratingSpectrum] (s) : x.n s = den s (x.load s) + frost (x.gr s) := by
  rw [n, waves, load]

lemma lv_at [Sizes] {l t a} (ht : t ∈ timeTile.dom) (hp : SAt x.p t l a) (s) :
    YAt (x.lv s) t l a := by
  cases s
  · exact hp.lift ht
  · exact Sizes.level_at ht hp

lemma load_at [Sizes] {l t a} (ht : t ∈ timeTile.dom) (hp : SAt x.p t l a) (s) :
    QAt (x.load s) t l a :=
  (x.lv_at ht hp s).lift ht

variable [Moves]

lemma sharp_lv (s) : Sharp .wide (x.lv s) := by
  cases s
  · exact x.sharp_p.liftY
  · exact x.sharp_p.level

lemma left_load (s) : Left (x.load s) := (x.sharp_lv s).liftQ.left

lemma compact_load (s) : CompactSym .wide (x.load s) :=
  (x.sharp_lv s).macro.compactLift

lemma compact_n [KPop] [KPopBounds] [GratingSpectrum] [GrateGood] (s) :
    CompactSym .wide (x.n s) :=
  waves_compact (x.sharp_lv s).macro (x.compile s) s

end Source

/-! ## One-label estimates -/

/-- A source with target label for taking the linear response. -/
structure Request extends Source where
  l : Label
  wave : Wave l

structure Budget (r : Request) (t : 𝓡) (a : ℝ) : Prop where
  ht : t ∈ timeTile.dom
  pres : SAt r.p t r.l a
  grat (z) : ‖K‖ * ‖r.b r.l (t, z)‖ ≤ a

lemma Budget.nonneg {r t a} (h : Budget r t a) : 0 ≤ a := h.pres.nonneg

private lemma transfer {i j} (h : FrequencyGraph.offset i ≠ FrequencyGraph.offset j) (q) :
    w q j ≤ ‖D‖ * w q i := by
  rw [w, ← sub_add_sub_cancel _ (center i)]
  trop [w_dist q i, norm_center_sub h]

namespace Budget

variable {r : Request} {t : 𝓡} {a : ℝ}

lemma gr (h : Budget r t a) (s) : SAt (r.gr s) t r.l (a / ‖K‖) := by
  cases s
  · intro z
    rw [Source.gr]
    trop [h.grat z]
  · intro z
    change ‖(0 : 𝓒)‖ ≤ _
    trop [h.nonneg]

private lemma frost [GratingSpectrum] [GrateGood] (F : Frozen.Fiber) (h : Budget r F.t a) (s z) :
    ‖frost (r.gr s) r.l (F.pt z)‖ ≤ nCost F.q r.l * a := by
  by_cases h0 : GratingSpectrum.frost (r.gr s) r.l (F.pt z) = 0
  · rw [h0]
    trop [h.nonneg]
  have hw : w F.q r.l = 1 := by
    rw [w_eq_detune r.wave]
    exact max_eq_left ((r.compile s).frost_detune r.l _ (F.dom z) h0).le
  exact ((r.compile s).frost_local r.l _ (F.dom z) (h.gr s)).trans (by trop [hw, h.nonneg])

variable [Data] [Sizes]

lemma load_sub (F : Frozen.Fiber) (h : Budget r F.t a) (s z) :
    ‖r.load s r.l (F.pt z) - r.p r.l (F.t, z)‖ ≤ Real.exp (10 * Ex.b - Ex.e) * a := by
  cases s
  · rw [Source.load_core, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le h.nonneg
  rw [← r.load_core F, Source.load, Source.load,
    liftQ_apply _ _ (F.dom z), liftQ_apply _ _ (F.dom z)]
  exact Sizes.level_sub h.ht h.pres z F.y F.hy

variable [Moves]

lemma load (F : Frozen.Fiber) (h : Budget r F.t a) (s) :
    Ready F r.l (r.load s) a :=
  ⟨r.compact_load s, r.left_load s, fun {_} _ => r.load_at h.ht h.pres s _ F.y F.hy F.q F.hq⟩

lemma u (F : Frozen.Fiber) (h : Budget r F.t a) (s) :
    Ready F r.l (r.u s) (uCost F.q r.l * a) :=
  (h.load F s).vel r.wave

/-- Velocity approximation directly in terms of uncorrected pressure. -/
lemma u_approx (F : Frozen.Fiber) (h : Budget r F.t a) (s) {z} (hz : CentralZ z)
    {i} (hi : FrequencyGraph.offset i ≠ FrequencyGraph.offset r.l) :
    ‖r.u s r.l (F.pt z) + invGap i r.l • r.p r.l (F.t, z)‖ ≤ approxCost F.q i r.l * a := by
  rw [Source.u, ← add_sub_sub_cancel (invGap i r.l • r.load s r.l (F.pt z)), add_comm,
    ← smul_sub]
  trop [(h.load F s).approx r.wave hi hz, h.load_sub F s z, transfer hi F.q, h.nonneg]

lemma n [KPop] [KPopBounds] [GratingSpectrum] [GrateGood] (F : Frozen.Fiber) (h : Budget r F.t a)
    (s) {z} (hz : CentralZ z) :
    ‖r.n s r.l (F.pt z)‖ ≤ nCost F.q r.l * a := by
  rw [Source.n_eq, Pack.add_apply, TrigonometricField.add_apply]
  exact um_add ((h.load F s).den r.wave s hz) (h.frost F s z)

end Budget

end HarmonicTransfer.Coupling

end

end OAI.MathematicalPhysics.NavierStokes
