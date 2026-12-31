module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Donation.LegRealization
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny

/-!
# Through contamination

Supporting purity, leg by leg, against contamination from the
outside and contamination brought in by the transfer. We reduce
to geometric tracking of possible dirt and set up the yaw geometry
(phase-selective displacements, perturbed paths).

## Purity invariant

In donor-centered addressing one transports packet wires. At the
same time we need addressing on a second scale in **recipient**
space: protection of a passenger field away from a set of
potential contaminants. All positions in the invariant are
centered at the recipient, in physical units (wash results
converted from cells at application).

`Trace`: contamination allowed between move and wash. It is
confined to a longitudinal band with gaps in transverse lattice
addresses, and the *eligible* sinks touched must have all required
bits already processed.

`Core`: contamination allowed after wash. It is now confined
to tiny balls at these sinks in the kick aperture. We use the wake
lemma once per pair to pass from Trace to Core.

A second, isolated ball is kept particularly clean.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Donation
open scoped FastNormed FastVector

namespace DonationParameters

open scoped Finance Rent

open Wash (Grid)
open Wake (Box Span)

abbrev Point := R3 → Prop

variable (b : DonationParameters)

abbrev chip := b.h * Wake.loss b.N

def radius (r : ℝ) (n : ℕ) := r * b.T - n * b.chip

def Quiet (n : ℕ) : Point :=
  fun x => ‖x - b.q‖ ≤ b.radius (1 / 50) n

/-- Clean positions in the box given the possible-dirt set. -/
def Off (n : ℕ) (D : Point) : Point :=
  fun x => x ∈ Box (b.radius (1 / 5) n) ∧ ¬ D x

def Initial : Point := fun x => ‖x‖ ≤ 0.40 * b.T

abbrev Levels := Fin 3 → ℕ

def Cleared (t : Levels) (v : R3) := ∀ i, Grid (b.stride (t i)) (v i)

structure Trace (t : Levels) (x : R3) : Prop where
  span : Span b.T x
  touch {v} : LatticePoint b.mesh v → x ∈ Wash.Cube b.mesh v →
    (∀ i, i ≠ 0 → Grid b.band (v i)) ∧
    (WashSink b.mesh v → b.Cleared t v)

abbrev dotRad := b.h * b.N ^ (0.08 : ℝ)

def Core (t : Levels) : Point :=
  fun x => ∃ v, WashSink b.mesh v ∧ b.Cleared t v ∧ ‖v‖ ≤ b.W ∧ ‖x - v‖ ≤ b.dotRad

variable [b.Funds]

theorem radius_upper (r n) : b.radius r n ≤ r * b.T := sub_le_self _ (by pay)

theorem radius_lower {s r : ℝ} (hs : s + 1 / 100 ≤ r) {n} (hn : n ≤ b.legs) :
    s * b.T ≤ b.radius r n :=
  le_sub_iff_add_le.mpr <| calc
    _ ≤ (s + 1 / 100) * b.T := by
      rw [add_mul]
      exact add_le_add le_rfl (by pay [Nat.cast_le (α := ℝ) |>.mpr hn, b.few])
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by pay)

variable {b}

/-! ### State and prices -/

section State

variable (b)

/-- Wide protection factor. -/
abbrev fee (n : ℕ) := b.c.high ^ n
/-- Quiet ball protection factor. -/
def coin (n : ℕ) := 1 + n * b.N⁻¹
abbrev start := b.c.u 100000
abbrev floor := (b.c.j 5500)⁻¹

/-- Allow two standards of local purity. Start both at the same tolerance,
above leakage prices. Also carry a global bound so we can use wash and moving
reach without rescaling probes. -/
structure State (n : ℕ) (P : Point) (σ : ℝ) (f : VF) : Prop where
  bound : SupLe f (b.fee n * b.start)
  clear : ∀ x, P x → ‖f x‖ ≤ b.fee n * σ
  quiet : ∀ x, b.Quiet n x → ‖f x‖ ≤ b.coin n * σ

def Advance (n : ℕ) (P : Point) (m : ℕ) (Q : Point) : Rel :=
  fun f g => ∀ σ, b.floor ≤ σ → b.State n P σ f → b.State m Q σ g

theorem fee_bounds {n} (hn : n ≤ b.legs) :
    1 ≤ b.fee n ∧ b.fee n ≤ b.c.u 100 := by
  refine ⟨one_le_pow₀ (by pay), ?_⟩
  unfold fee
  rw [← Real.rpow_natCast]
  exact b.c.pow_u_bump 1 99 (by pay [Nat.cast_le (α := ℝ) |>.mpr hn, b.few])

theorem coin_bounds {n} (hn : n ≤ b.legs) :
    1 ≤ b.coin n ∧ b.coin n ≤ 1.1 := by
  have h : (n : ℝ) * b.N⁻¹ ≤ 0.1 := by pay [Nat.cast_le (α := ℝ) |>.mpr hn, b.few]
  exact ⟨le_add_of_nonneg_right (by pay), by unfold coin; linarith⟩

omit [b.Funds] in
theorem fee_step (n) : b.fee (n + 1) = b.c.high * b.fee n := pow_succ' _ _

theorem coin_step {n} (hn : n ≤ b.legs) {δ : ℝ} (hδ : δ ≤ b.N ^ (-2 : ℝ)) :
    (1 + δ) * b.coin n ≤ b.coin (n + 1) := by
  have h : δ * b.coin n ≤ b.N⁻¹ :=
    (mul_le_mul_of_nonneg_right hδ (by pay [b.coin_bounds hn])).trans (by pay [b.coin_bounds hn])
  rw [add_mul, one_mul]
  unfold coin at *
  push_cast
  linarith

theorem first {σ f} (hf : SupLe f b.start) (h : ∀ x, b.Initial x → ‖f x‖ ≤ σ) :
    b.State 0 b.Initial σ f := by
  refine ⟨by simpa [fee], by simpa [fee], ?_⟩
  intro x hx
  simp only [coin, Nat.cast_zero, zero_mul, add_zero, one_mul]
  refine h _ (norm_via b.q ((add_le_add hx le_rfl).trans ?_))
  rw [Wake.harbor_norm (by pay), radius]
  push_cast
  linarith only [show 0 < b.T by pay]

theorem last {f g}
    (h : b.Advance 0 b.Initial b.legs (b.Off b.legs (b.Core (fun _ => b.d))) f g) :
    b.Clean f g := by
  intro σ hf hσ clean
  have s := h σ hσ (b.first hf clean)
  constructor
  · intro x hx
    exact (s.quiet x (hx.trans (b.radius_lower (by norm_num) le_rfl))).trans
      (mul_le_mul_of_nonneg_right (b.coin_bounds le_rfl).2 (by pay [hσ]))
  · intro x hx gap
    refine (s.clear x ⟨fun i => ?_, ?_⟩).trans
      (mul_le_mul_of_nonneg_right (by finance [b.fee_bounds le_rfl]) (by pay [hσ]))
    · exact (PiLp.norm_apply_le ..).trans (hx.trans (b.radius_lower (by norm_num) le_rfl))
    · rintro ⟨v, _, hv, small, near⟩
      have far := gap v (by rw [Funds.pitch]; exact ⟨hv⟩) small
      exact not_le.mpr (by unfold Cell.regRad; pay) (far.trans near)

end State

/-! ### One moving leg -/

open Moving

/-- Which dirty starting points must be ruled out, by backward paths. -/
structure Path (b : DonationParameters) (n : ℕ) (P Q : Point) (w : Word) : Prop where
  len : w.len ≤ 32
  across : ∀ x, Q x → w.Clear b.p false P x
  quiet : ∀ x, b.Quiet (n + 1) x → w.Clear b.p true (b.Quiet n) x

theorem Path.advance {n P Q w} (path : b.Path n P Q w) (hn : n ≤ b.legs)
    {f g} (h : w.Reach b.p f g) :
    b.Advance n P (n + 1) Q f g := by
  intro σ hσ s
  have tail : b.p.tailFee ≤ (b.c.j 9000)⁻¹ := by
    rw [Cell.tailFee, Caps.j, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    pay
  have fees := b.fee_bounds hn
  have coins := b.coin_bounds hn
  have rates := rate_le (p := b.p) path.len
  have big : (b.c.V ^ 30) ^ w.len ≤ b.c.high := rates.2.trans (by pay)
  have paid : b.p.tailFee * ((b.c.V ^ 30) ^ w.len * (b.fee n * b.start)) ≤ σ := by
    finance [show 0 < b.p.tailFee by exact Real.exp_pos _, tail, big, fees, hσ]
  constructor
  · exact (h.bound s.bound).mono (by rw [b.fee_step]; pay [fees, big])
  · intro x hx
    have weak : _ ≤ b.fee n * σ := paid.trans (by pay [fees, hσ])
    refine (h.signal s.bound weak s.clear x (path.across x hx)).trans ?_
    rw [b.fee_step, mul_assoc]
    exact mul_le_mul_of_nonneg_right big (by pay [fees, hσ])
  · intro x hx
    have weak : _ ≤ b.coin n * σ := paid.trans (by pay [coins, hσ])
    refine (h.signal s.bound weak s.quiet x (path.quiet x hx)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by pay [hσ])
    exact (mul_le_mul_of_nonneg_right rates.1 (by pay [coins])).trans (b.coin_step hn (by pay))

/-! ### One wash leg -/

section Conversion

variable (b)

/-- Cell to physical position. -/
abbrev here (x : R3) := b.h • x

omit [b.Funds] in
theorem here_apply (x : R3) (i) : b.here x i = b.h * x i := rfl

theorem every (x : R3) : ∃ y, x = b.here y :=
  ⟨b.h⁻¹ • x, (smul_inv_smul₀ (by pay : b.h ≠ 0) x).symm⟩

theorem norm_here (x) : ‖b.here x‖ = b.h * ‖x‖ := by
  rw [here, norm_smul, Real.norm_of_nonneg (by pay)]

theorem box_here (r x) : b.here x ∈ Box r ↔ x ∈ Box (r / b.h) := by
  simp only [Box, mem_ofPred_eq, here_apply, abs_mul, abs_of_pos (by pay : 0 < b.h),
    le_div_iff₀' (by pay : 0 < b.h)]

theorem quiet_here (n x) : b.Quiet n (b.here x) ↔
    ‖x - Wake.harbor b.L‖ ≤ b.radius (1 / 50) n / b.h := by
  have eq : b.q = b.here (Wake.harbor b.L) := by
    rw [q, here, Wake.harbor, Wake.harbor, smul_smul, ← mul_div_assoc, b.length_unit]
  rw [Quiet, eq, le_div_iff₀' (by pay), ← b.norm_here,
    show ∀ x y, b.here (x - y) = b.here x - b.here y from fun x y => smul_sub b.h x y]

variable {b}

omit [b.Funds] in
theorem lat_here {v} (h : LatticePoint b.N v) : LatticePoint b.mesh (b.here v) := by
  constructor
  intro i
  obtain ⟨k, eq⟩ := h.grid i
  exact ⟨k, by rw [b.here_apply, eq, mesh, mul_assoc b.h b.N]⟩

omit [b.Funds] in
theorem sink_here {v} (h : WashSink b.N v) : WashSink b.mesh (b.here v) := by
  refine ⟨lat_here h.toLatticePoint, fun i hi => ?_⟩
  obtain ⟨k, eq⟩ := h.transverse i hi
  exact ⟨k, by rw [b.here_apply, eq, mesh]; ring⟩

theorem cube_here {x v} (h : x ∈ Wash.Cube b.N v) :
    b.here x ∈ Wash.Cube b.mesh (b.here v) := by
  intro i
  rw [here_apply, here_apply, ← mul_sub, abs_mul, abs_of_pos (by pay)]
  exact (mul_le_mul_of_nonneg_left (h i) (by pay)).trans_eq (by unfold mesh; ring)

theorem span_here {x} (h : Span b.T (b.here x)) : Span b.L x := by
  intro i
  rw [L, ← mul_div_assoc, le_div_iff₀' (by pay)]
  exact h i

end Conversion

/-- Trace implies thin input contamination, with spacing in *both*
transverse lattices. -/
theorem thin_trace {A : Set R3} {t} (h : ∀ x ∈ A, b.Trace t (b.here x)) :
    Wake.Thin b.N b.L A := by
  refine ⟨fun x hx => span_here (h x hx).span, ?_⟩
  intro v w hv hw i hi hne
  have rail {u} (hu : Wake.Touch b.N A u) : Grid (2 * b.mesh) (b.h * u i) := by
    obtain ⟨x, hx, hA⟩ := hu.hit
    exact ((h _ hA).touch (lat_here hu.lat) (cube_here hx)).1 i hi
  have pos : 0 < b.h := by pay
  have gap := (rail hv).gap (rail hw) (fun he => hne (mul_left_cancel₀ pos.ne' he))
  rw [← mul_sub, abs_mul, abs_of_pos pos, mesh, mul_left_comm 2 b.h] at gap
  exact le_of_mul_le_mul_left gap pos

variable (b)

omit [b.Funds] in
theorem radius_succ (r n) : b.radius r (n + 1) = b.radius r n - b.chip := by
  unfold radius; push_cast; ring

theorem loss_chip {r} : (r - b.chip) / b.h = r / b.h - Wake.loss b.N := by
  rw [sub_div, chip, mul_div_cancel_left₀ _ (by pay)]

theorem dust_le : Wash.dust b.N ≤ (b.c.j 9000)⁻¹ := by
  rw [Wash.dust, Caps.j, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  push_cast
  pay

theorem wash_advance (t : Levels) {n} (hn : n ≤ b.legs)
    {f g} (h : Wake.Rule b.p b.L b.B f g) :
    b.Advance n (b.Off n (b.Trace t)) (n + 1) (b.Off (n + 1) (b.Core t)) f g := by
  intro σ hσ s
  have wash := h s.bound
  have fees := b.fee_bounds hn
  have coins := b.coin_bounds hn
  have dust : Wash.dust b.N * (b.N ^ 60 * (b.fee n * b.start)) ≤ σ :=
    by finance [b.dust_le, fees, hσ]
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := b.every x
    exact (wash.bound y).trans (by rw [b.fee_step]; pay [fees])
  · intro z hz
    obtain ⟨y, rfl⟩ := b.every z
    have hw : b.radius (1 / 5) n / b.h ∈ Icc ((19 / 100) * b.L) ((1 / 5) * b.L) := by
      constructor <;> rw [L, ← mul_div_assoc, div_le_div_iff_of_pos_right (by pay)]
      · exact b.radius_lower (by norm_num) hn
      · exact b.radius_upper ..
    have tr : ∀ x ∈ Wake.Dirty (b.radius (1 / 5) n / b.h) (Wake.glass b.p f) (b.fee n * σ),
        b.Trace t (b.here x) := by
      intro x hx
      by_contra bad
      exact hx.2.not_ge (s.clear _ ⟨(b.box_here ..).mpr hx.1, bad⟩)
    -- If output dirt were to survive here, it would have to be at a
    -- kept core (touched by input dirt), contradicting the hypothesis.
    by_contra! dirty
    obtain ⟨v, sink, size, touch, near⟩ := wash.survives
      (dust.trans (by pay [fees, hσ])) hw (thin_trace tr) y
      ⟨by simpa [box_here, b.radius_succ, b.loss_chip] using hz.1,
       lt_of_le_of_lt (by rw [b.fee_step]; pay [fees, hσ]) dirty⟩
    obtain ⟨x, hx, hd⟩ := touch.hit
    have p := sink_here sink
    have cleared := ((tr x hd).touch p.toLatticePoint (cube_here hx)).2 p
    refine hz.2 ⟨b.here v, p, cleared, ?_, ?_⟩
    · rw [b.norm_here]
      exact (mul_le_mul_of_nonneg_left size (by pay)).trans_eq b.width_unit
    · unfold here
      rw [← smul_sub]
      exact (b.norm_here _).trans_le (by pay [near])
  · intro z hz
    obtain ⟨y, rfl⟩ := b.every z
    rw [b.quiet_here, b.radius_succ, b.loss_chip] at hz
    have hr : b.radius (1 / 50) n / b.h ≤ (1 / 50) * b.L := by
      rw [L, ← mul_div_assoc, div_le_div_iff_of_pos_right (by pay)]
      exact b.radius_upper ..
    refine (wash.shield (dust.trans (by pay [coins, hσ])) hr
      (fun x hx => s.quiet _ ((b.quiet_here ..).mpr hx)) y hz).trans ?_
    rw [← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b.coin_step hn (by pay)) (by pay [hσ])

/-! ### Choreography -/

/-- A single-bit step clears one more low-order bit along the
designated axis. -/
structure Lift (t t' : Levels) (i : Fin 3) : Prop where
  here : t' i = t i + 1
  other : ∀ j, j ≠ i → t' j = t j
  pending : t i < b.d

end DonationParameters

/-!
## The pivot

A compact half-turn preserving the shear phase coordinate even
in its taper. We need this precision because even a tiny stray
window of through-contamination would require cleaning.
-/

namespace DonationParameters

open scoped Finance Rent

/-! ### Phase-selective displacements -/

structure Bump (width peak : ℝ) (f : ℝ → ℝ) : Prop where
  per : Function.Periodic f 1
  jet (k : ℕ) (x) : JetBoundAt k 2 (width / 16384) f x (peak * 36)
  val (x) : f x ∈ Icc 0 peak
  high (k : ℤ) {x : ℝ} : |x - k| ≤ width / 2 → f x = peak
  low {x : ℝ} : (∀ k : ℤ, width ≤ |x - k|) → f x = 0

theorem bump {w p} (hw : w ∈ Ioc 0 (1 / 4 : ℝ)) (hp : 0 ≤ p) : ∃ f, Bump w p f := by
  have h := TinyProfile.sampled Nat.zero_lt_one hw (d := fun _ => p)
    (fun _ => rfl) (fun _ => (abs_of_nonneg hp).le)
  simp only [Nat.cast_one, div_one] at h
  obtain ⟨f, per, j, v, hi, lo, pos⟩ := h
  exact ⟨f, per, j, fun x => ⟨pos (fun _ => hp) x, (le_abs_self _).trans (v x)⟩,
    fun k => hi k _, fun h => lo _ h⟩

variable {b : DonationParameters} [b.Funds]

def Pitch (b : DonationParameters) := Icc (b.mesh / 10) (10 * b.mesh)

/-- A *local* yaw at our disposal. -/
structure Local (b : DonationParameters) (Y : R3 ≃ R3) : Prop where
  tiny : ∃ pitch ∈ b.Pitch, Tiny b.h pitch b.T (cost b.N) 6 Y 0
  far (x) : 0.01 * b.T < ‖x‖ → Y x = x
  short (x) : ‖Y x - x‖ ≤ b.chip / 10

omit [b.Funds] in
theorem Local.symm {Y} (h : b.Local Y) : b.Local Y.symm := by
  obtain ⟨p, hp, t⟩ := h.tiny
  refine ⟨⟨p, hp, ?_⟩, fun x hx => ?_, fun x => ?_⟩
  · simpa using t.inverse Y.symm_apply_apply
  · exact Y.symm_apply_eq.mpr (h.far x hx).symm
  · simpa only [Y.apply_symm_apply, norm_sub_rev x] using h.short (Y.symm x)

/-- Phase-selective local displacement. -/
structure Catch (b : DonationParameters) (phase : R3 → ℝ) (w d : ℝ) (j : Fin 3)
    (Y : R3 ≃ R3) : Prop extends b.Local Y where
  high {x : R3} (k : ℤ) : |phase x - k| ≤ w / 2 →
    ‖x‖ ≤ 0.0001 * b.T → Y x = x + d • unitVec j
  low (x : R3) : (∀ k : ℤ, w ≤ |phase x - k|) → Y x = x
  swing (x) : ‖Y x - x‖ ≤ torque b.N * d

theorem latch {p w d : ℝ} {i j : Fin 3}
    (hr : p ∈ b.Pitch) (hd : d ∈ Icc 0 (10 * b.mesh)) (hj : j ≠ i)
    (hw : w ∈ Icc b.N⁻¹ (1 / 4 : ℝ)) (β : ℝ) :
    ∃ Y, b.Catch (fun x => β + x i / p) w d j Y := by
  obtain ⟨O, det, u, eq⟩ := Moving.align hj
  obtain ⟨g, h⟩ := bump (p := d / 2 / b.h)
    ⟨by pay [hw.1], hw.2⟩ (by pay [hd.1])
  let a t := g (β + t)
  have prof : TinyProfile (cost b.N) a := by
    refine ⟨fun t => ?_, fun k t => ?_⟩
    · unfold a; rw [← add_assoc, h.per]
    · exact ((h.jet k (β + t)).shift.shrink (by pay [hw.1])).weaken (by pay [hd.2])
  have size t : |b.h * a t| ≤ d / 2 := by
    unfold a
    rw [abs_of_nonneg (mul_nonneg (by pay) (h.val _).1)]
    exact (le_div_iff₀' (by pay)).mp (h.val _).2
  obtain ⟨f, tiny, hf⟩ :=
    (Funds.pivot (b := b) (0.001 * b.T) ⟨by pay, by pay⟩).double (p := p) (h := b.h) prof
      (fun t => (size t).trans (by pay [hd.2]))
      (show 3 * _ ≤ b.T / 2 by pay) O det
  let Y := Equiv.ofBijective _ tiny.bijective
  have bd x : ‖Y x - x‖ ≤
      2 * torque b.N * |b.h * g (β + x i / p)| := by
    rw [← eq]
    exact (hf _).2.1
  have swing x : ‖Y x - x‖ ≤ torque b.N * d := by
    refine (bd x).trans ((mul_le_mul_of_nonneg_left (size _) (by pay)).trans_eq ?_)
    ring
  refine ⟨Y, ⟨⟨p, hr, tiny⟩, fun x hx => ?_, fun x => (swing x).trans (by pay [hd.2])⟩,
    ?_, fun x hx => ?_, swing⟩
  · exact (hf x).1 (by pay [hx])
  · intro x k hphase hx
    change f x = _
    rw [(hf x).2.2 (by pay [hx]), u, eq]
    unfold a
    rw [h.high k hphase, mul_div_cancel₀ _ (by pay : b.h ≠ 0),
      mul_div_cancel₀ _ (by norm_num)]
  · simpa [h.low hx, sub_eq_zero] using bd x

end DonationParameters

/-!
## Playing the yaws

We need two kinds of guide: cargo wires through **plateaux**
(where we also get fine protection), and coarse contamination
control through a perturbed path test. Both follow for a single
hop, against the ideal yaw function.
-/

namespace DonationParameters

open scoped Finance Rent

open Moving Lens

variable {b : DonationParameters} [b.Funds]

abbrev Time (b : DonationParameters) (d : ℝ) := d ∈ Icc (b.N ^ (-200 : ℝ)) 1

/-- A hop with a little room for error. -/
def Step (b : DonationParameters) (Y : R3 ≃ R3) (x y : R3) : Prop :=
  ∃ p, ‖x - p‖ ≤ fuzz b.p ∧ ‖y - Y p‖ ≤ fuzz b.p

structure Line (b : DonationParameters) (Y : R3 ≃ R3) (x y : R3) : Prop where
  here : ‖x‖ ≤ 2 * b.T
  there : ‖y‖ ≤ 2 * b.T
  print (e : R3) : ‖e‖ ≤ buffer b.p → Y (x + e) = y + e

structure Hop (b : DonationParameters) (Y : R3 ≃ R3) (w : Word) : Prop where
  len : w.len ≤ 3
  ferry {x y} : b.Line Y x y → w.Guide b.p x y
  passes {P y} : ‖y‖ ≤ 0.9 * b.r.scope → (∀ x, b.Step Y x y → P x) →
    w.Clear b.p false P y

def Launch (b : DonationParameters) (Y : R3 ≃ R3) : Prop :=
  ∀ {a d}, b.Time (d - a) → ∃ w, Speaks b.p b.r w a d ∧ b.Hop Y w

abbrev pond (b : DonationParameters) := closedBall (0 : R3) b.r.scope

private theorem speak {a d G} (dur : b.Time (d - a))
    (h : b.r.Play b.p .shear b.pond a d G) :
    Speaks b.p b.r ((Word.wait b.pond).seq (.yaw (G d))) a d := by
  let S : Stroke := ⟨a, d, G⟩
  have fr : S.Framed b.p .shear b.r.pay.P b.pond :=
    ⟨⟨show 0 ≤ d - a by pay [dur.1], dur.2⟩, h.per, ⟨by pay, by pay⟩, fun t _ => h.frame t⟩
  have start : G.velocity a = 0 := by
    rw [Motion.velocity_congr (G := G.freeze a) (show a ∈ Iic a by simp)
      (uniqueDiffOn_Iic _ _ (by simp))
      (fun t ht => (h.start t ht).trans (h.start a le_rfl).symm)]
    funext x; exact Motion.velocity_freeze ..
  have stop : G.velocity d = 0 := by
    rw [Motion.velocity_congr (G := G.freeze d) (show d ∈ Ici d by simp)
      (uniqueDiffOn_Ici _ _ (by simp)) (fun t ht => h.stop t ht)]
    funext x; exact Motion.velocity_freeze ..
  have w := plays_wait (Funds.moving (b := b)).laws fr (.inl rfl)
    (fun t _ _ hx => h.reach t (closedBall_subset_closedBall (by pay) hx)) start stop
  have y := (chart fr ⟨w.le, le_rfl⟩).yaws (Chart.refl (t := d)) (Y := G d) rfl
  have v := w.yaw y
  rw [show S.F S.a = id from h.start _ le_rfl,
      show Motion.refl d = id from rfl, pull_id] at v
  exact ⟨_, rfl, rfl, h.performs, v⟩

variable {Y : R3 ≃ R3}

omit [b.Funds] in
theorem Line.rev {x y} (h : b.Line Y x y) : b.Line Y.symm y x :=
  ⟨h.there, h.here, fun e he => Y.symm_apply_eq.mpr (h.print e he).symm⟩

omit [b.Funds] in
theorem Line.all {x y} (h : b.Line Y x y) {z} (hz : z ∈ closedBall x (buffer b.p)) :
    Y z = y + (z - x) := by
  rw [mem_closedBall, dist_eq_norm] at hz
  simpa using h.print _ hz

theorem fits_pond {x : R3} (hx : ‖x‖ ≤ 2 * b.T) : closedBall x (buffer b.p) ⊆ b.pond :=
  closedBall_subset_closedBall' (by rw [dist_zero_right]; pay [hx])

theorem Local.launch (u : b.Local Y) : b.Launch Y := by
  intro a d dur
  obtain ⟨p, hp, t⟩ := u.tiny
  obtain ⟨G, h, agree⟩ := (Funds.plays (b := b)) (u := a) (v := d) ⟨by pay [hp.1], by pay [hp.2]⟩
    (by pay) (by decide) t (by pay [dur.1])
  have eq := agree.mono (show b.pond ⊆ _ from closedBall_subset_closedBall (by pay [b.seat]))
  refine ⟨_, speak dur h, by show 2 ≤ 3; decide, ?_, ?_⟩
  · intro x y q
    exact ⟨x, ⟨rfl, fits_pond q.here⟩,
      fun z hz => (eq (fits_pond q.here hz)).trans (q.all hz)⟩
  · intro P y hy back
    obtain ⟨z, rfl⟩ := Y.surjective y
    have pond : closedBall z (fuzz b.p) ⊆ b.pond := by
      refine closedBall_subset_closedBall' ?_
      rw [dist_zero_right]
      have m : b.chip / 10 + fuzz b.p ≤ 0.1 * b.r.scope := by pay
      have n := norm_le_norm_sub_add z (Y z)
      rw [norm_sub_rev] at n
      linarith only [u.short z, n, m, hy]
    refine ⟨z, eq (pond (mem_closedBall_self (by pay))), by simp, fun x hx => ⟨pond hx,
      back x ⟨z, ?_, ?_⟩⟩⟩
    · rwa [← dist_eq_norm]
    · rw [sub_self, norm_zero]; pay

theorem launch_twin {p}
    (u : Carry.Runs b.p b.r b.T p Y) (v : Carry.Runs b.p b.r b.T p Y.symm) :
    b.Launch Y := by
  have incl : b.pond ⊆ closedBall 0 b.r.aperture := closedBall_subset_closedBall (by pay)
  intro a d dur
  refine ⟨_, speaks_cross (Funds.moving (b := b)).laws (by pay) u
      ⟨by pay [dur.1], dur.2⟩, le_rfl, ?_, ?_⟩
  · intro x y q
    exact ⟨y, ⟨x, ⟨rfl, (fits_pond q.here).trans incl⟩, fun _ hz => q.all hz⟩,
      rfl, (fits_pond q.there).trans incl⟩
  · intro P y hy back z hz
    have dz : ‖y - z‖ ≤ fuzz b.p := by rwa [norm_sub_rev, ← dist_eq_norm]
    have sy : ‖z - y‖ ≤ fuzz b.p := by rwa [norm_sub_rev]
    have n := norm_le_norm_sub_add z y
    have fine : ‖z‖ ≤ b.r.aperture := by pay [n, sy, hy]
    refine ⟨mem_closedBall_zero_iff.mpr fine, Y.symm z, Y.apply_symm_apply _,
      by simp, fun x hx => ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hx
    exact ⟨mem_closedBall_zero_iff.mpr (by
      pay [norm_le_norm_sub_add x (Y.symm z), hx, n, sy, hy, v.disp z fine,
        norm_le_norm_sub_add (Y.symm z) z]),
      back x ⟨Y.symm z, hx, by simpa using dz⟩⟩

theorem chain {w v a d e} (h : Speaks b.p b.r w a d)
    (g : Speaks b.p b.r v d e) : Speaks b.p b.r (w.seq v) a e := by
  obtain ⟨S, rfl, rfl, p, h⟩ := h
  obtain ⟨T, eq, rfl, q, g⟩ := g
  exact ⟨S.seq T, rfl, rfl, p.seq q eq.symm, h.seq g eq.symm⟩

/-! ### Quiet crossings -/

theorem clean {w : Word} (len : w.len ≤ 32) {n x} (hx : b.Quiet (n + 1) x)
    (g : w.Guide b.p x x) : w.Clear b.p true (b.Quiet n) x := by
  have h : (w.len : ℝ) ≤ 32 := by exact_mod_cast len
  refine g.clear (r := 0) (by pay [h]) (fun y hy => ?_) x (by simp)
  rw [Quiet, b.radius_succ] at hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
  have hd := hy.trans (show _ ≤ b.chip by pay [h])
  rw [dist_eq_norm] at hd
  linarith only [hd, hx]

def Still (b : DonationParameters) (Y : R3 ≃ R3) : Prop :=
  ∀ x : R3, ‖x‖ ≤ 2 * b.T → 0.09 * b.T ≤ x 1 → Y x = x

theorem Local.still (h : b.Local Y) : b.Still Y := by
  intro x _ hx; apply h.far
  have d := (le_abs_self (x 1)).trans (PiLp.norm_apply_le x 1)
  linarith [show 0 < b.T by pay]

theorem Still.line (h : b.Still Y) {n x} (hx : b.Quiet n x) : b.Line Y x x := by
  have hp : ‖x - b.q‖ ≤ (1 / 50) * b.T := hx.trans (sub_le_self _ (by pay))
  have nq : ‖b.q‖ = _ := Wake.harbor_norm (by pay)
  have near := norm_le_norm_sub_add x b.q
  have x2 : ‖x‖ ≤ 2 * b.T := by pay [hp, nq, near]
  refine ⟨x2, x2, fun e he => h _ (by pay [norm_add_le x e, hp, nq, near, he]) ?_⟩
  have t := (PiLp.norm_apply_le (x - b.q) 1).trans hp
  have v := (PiLp.norm_apply_le e 1).trans (show _ ≤ 0.01 * b.T by pay [he])
  simp [q, Wake.harbor, abs_le] at t v ⊢
  linarith [show 0 < b.T by pay]

/-! ### Some bounds on steps -/

theorem chain_norm {x y : R3} {d} (h : ‖x - y‖ ≤ d) : ‖x‖ ≤ d + ‖y‖ :=
  (norm_le_norm_sub_add ..).trans (add_le_add h le_rfl)

theorem flip {x y : R3} {d} (h : ‖x - y‖ ≤ d) : ‖y - x‖ ≤ d := (norm_sub_rev ..).trans_le h

theorem trail {x y z : R3} {d e} (h : ‖x - y‖ ≤ d) (g : ‖y - z‖ ≤ e) :
    ‖x - z‖ ≤ d + e := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h g)

theorem axis {x y : R3} {d} (h : ‖x - y‖ ≤ d) (i) : |x i - y i| ≤ d :=
  (PiLp.norm_apply_le (x - y) i).trans h

theorem Local.near (h : b.Local Y) {x y} (s : b.Step Y x y) : ‖x - y‖ ≤ b.chip := by
  obtain ⟨p, hx, hy⟩ := s
  refine (trail hx (trail (flip (h.short p)) (flip hy))).trans ?_
  pay

theorem box_norm {n} {x} (h : x ∈ Wake.Box (b.radius (1 / 5) n)) :
    ‖x‖ ≤ 0.37 * b.T := by
  apply le_of_sq_le_sq _ (by pay)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ => ((1 / 5) * b.T) ^ 2) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((h i).trans (sub_le_self _ (by pay))) _)).trans ?_
  simp
  nlinarith only [sq_nonneg b.T]

theorem Off.near {n D x} (h : b.Off n D x) : ‖x‖ ≤ 0.9 * b.r.scope := by pay [box_norm h.1]

/-! ### Measurements against the mesh -/

open Wash (Grid)

theorem join {x y z : ℝ} {d e} (h : |x - y| ≤ d) (g : |y - z| ≤ e) :
    |x - z| ≤ d + e := (abs_sub_le _ _ _).trans (add_le_add h g)

theorem swap {x y d : ℝ} (h : |x - y| ≤ d) : |y - x| ≤ d := (abs_sub_comm ..).trans_le h

theorem capture {v x i z} (hv : LatticePoint b.mesh v) (hx : x ∈ Wash.Cube b.mesh v)
    (hz : Grid b.mesh z) (near : |x i - z| ≤ b.mesh / 8) : v i = z :=
  Grid.eq (hv.grid i) hz ((join (swap (hx i)) near).trans_lt
    (by linarith [show 0 < b.mesh by pay]))

/-- Slightly forward of the phase peak, in the gap. -/
theorem trough {x δ w : ℝ} {k : ℤ} (upper : δ ≤ 1 / 2) (lower : w ≤ δ / 2)
    (near : |x - (k + δ)| ≤ δ / 2) (j : ℤ) : w ≤ |x - j| := by
  obtain ⟨lo, hi⟩ := abs_le.mp near
  rcases le_or_gt j k with h | h
  · have h' : (j : ℝ) ≤ k := by exact_mod_cast h
    linarith [le_abs_self (x - j)]
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs (x - j)]

end DonationParameters
end VorticityPreparation.LocalizedVorticity.Donation

end

end OAI.MathematicalPhysics.NavierStokes
