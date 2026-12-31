module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNStrongDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Transition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Strong rig equations (Nd–f)

Scalar data: leg and jump generating maps at a dial setting (`Strings`).
They encode paths built by matching (`Stitch`) and frequency scaling
(the log is accumulated in `fare`).

Each dial also specifies test positions (`note`). These use one
synchronization knob per cycle/cord and extra knobs at the forks.
We'll match at these positions. At the switching apertures we include
an extra test on the Hessian, arranging a small negative eigenvalue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false

@[expose] public section
noncomputable section

open Code Hb Set
open scoped Matrix FastInstances

abbrev Pad := V 2 × ℝ × ℝ × ℝ

/-- Constants used for the tests. The tips at ordinary corners
and at apertures are varied around different seeds, and `σ` and `τ`
govern the scales of these variations. `h` sets a longitudinal offset
(in `ε` units); `R` is a transverse box size. -/
structure Seed where
  ordinary : V 2
  aperture : V 2
  β : ℝ
  σ : ℝ
  τ : ℝ
  h : ℝ
  R : ℝ
  mix : V 2 →L[ℝ] V 2
  pre : V 2 × ℝ × V 2 →L[ℝ] Pad

/-- Scalar data at one dial setting. `E` generates a leg;
`T` is the corner longitudinal transition (trivial on gate posts). -/
structure Strings where
  s : Score
  ε : ℝ
  k : Seed
  d : Desk
  E : Tick → Ends → ℝ
  T : Tick → Pos → ℝ

structure Seed.Good (k : Seed) : Prop where
  σ_pos : 0 < k.σ
  τ_pos : 0 < k.τ
  τ_small : k.τ < k.σ / 4
  β_pos : k.τ < k.β
  h_pos : 0 < k.h
  h_lt : k.h < 1
  R_big : 8 < k.R
  ordinary : ‖k.ordinary‖ + k.σ < k.R / 2
  aperture : ‖k.aperture‖ + k.τ < k.R / 2
  mix : Function.Injective k.mix
  pre : Function.Injective k.pre

namespace Strings

variable (X : Strings)

structure Good : Prop where
  score : X.s.Good
  ε_pos : 0 < X.ε
  seed : X.k.Good
  dial : X.d ∈ cube
  echo_E {t} : X.s.Leg t → ∀ z, X.E (X.s.shift z t) = X.E t
  echo_T {t} : X.s.Post t → ∀ z, X.T (X.s.shift z t) = X.T t
  gate {t} : ¬ X.s.Corner t → X.T t = Prod.fst

/-- Exact meeting of two legs at a corner. -/
def Stitch (t : Tick) (q q' : Ends) : Prop :=
  Join (X.T t) (land (X.E (X.s.incoming t)) q) (launch (X.E (X.s.outgoing t)) q')

/-! ### Test positions and leg data -/

def tip (t : Tick) : V 2 := fun i => (Key.tip (X.s.rep t) i).read X.d

def sync (r : Row) : ℝ := (Key.sync r).read X.d

def wing (x : Socket) : ℝ := (Key.wing x).read X.d

def knob (x : Socket) : ℝ := (Key.knob x).read X.d

def gap (x : Socket) : ℝ := (Key.gap x).read X.d

def tilt (x : Socket) : ℝ := (Key.tilt x).read X.d

/-- Tilt vector near the negative transverse axis. -/
def probe (x : Socket) : V 2 := ![-1, X.k.τ * X.tilt x]

def shim (t : Tick) : ℝ := (Key.shim (X.s.rep t)).read X.d

def amp (t : Tick) : ℝ := X.s.amp X.k.β X.k.τ X.d t

/-- Ordinary longitudinal knob, switching at the cycle side of a fork
to provide an independent socket match. -/
def pedal (t : Tick) : ℝ :=
  match X.s.lever t with
  | none => -X.sync (X.s.rep t).row
  | some x => X.gap x

open Classical in
/-- Test position on the incoming cut. -/
def note (t : Tick) : Pos :=
  if X.s.Corner t then
    match X.s.socket t with
    | none => (X.k.σ * X.pedal t, X.k.ordinary + X.k.σ • X.tip t)
    | some x => (X.k.τ * X.wing x, X.k.aperture + X.k.τ • X.tip t)
  else 0

/-- Position on the outgoing cut. -/
def after (t : Tick) : Pos := step (X.T t) (X.note t)

/-- Leg arguments between test positions (before imposing end arrival). -/
def chord (t : Tick) : Ends := (X.after t, (X.note t.succ).2)

/-- Shim discrepancy at the end. -/
def offset (t : Tick) : ℝ := X.E t (X.chord t) - (X.note t.succ).1

def left (t : Tick) : Phase := launch (X.E t) (X.chord t)
def right (t : Tick) : Phase := land (X.E t) (X.chord t)

@[simp] theorem left_pos (t : Tick) : (X.left t).1 = X.after t := rfl

theorem right_pos {t : Tick} (h : X.offset t = 0) : (X.right t).1 = X.note t.succ :=
  Prod.ext (sub_eq_zero.mp h) rfl

/-! ### Stationarity and tilt test -/

def G (t : Tick) : Pos → ℝ := delay (X.T t) X.ε

def err (t : Tick) (η θ : V 2) : V 2 :=
  X.ε⁻¹ • mismatch (X.T t) (X.note t) η θ

/-- Arrange stationarity in the probe direction to have near-zero
gradient; prescribe the transverse part to get a small eigenvalue. -/
def trim (t : Tick) (x : Socket) : ℝ × V 2 :=
  (X.probe x ⬝ᵥ fderiv ℝ (dx (X.G t)) (X.note t) (1, 0),
   twist (X.G t) (X.note t) (X.probe x) + X.ε ^ 2 • X.probe x)

/-- Test outputs to tip coordinates, and at apertures also
to the wing, knob, and tilt controls, in that order. -/
def test (t : Tick) (η θ : V 2) : Pad :=
  match X.s.socket t with
  | none => (X.k.mix (X.err t η θ), 0, 0, 0)
  | some x => X.k.pre (X.err t η θ, X.trim t x)

/-- Outward signs in these coordinates. -/
structure Signs (t : Tick) (y : Pad) : Prop where
  tip (i : Fin 2) : Out (X.tip t i) (y.1 i)
  socket {x} : X.s.socket t = some x →
    Out (X.wing x) y.2.1 ∧ Out (X.knob x) y.2.2.1 ∧ Out (X.tilt x) y.2.2.2

/-! ### Log longitudinal factors -/

def bend (t : Tick) : ℝ := dw (X.T t) (X.note t)
def stretch (t : Tick) : ℝ := lu (X.E t) (X.chord t)
def fee (t : Tick) : ℝ := Real.log (X.bend t) + Real.log (X.stretch t)

/-- Accumulation from incoming to incoming. -/
def fare (r : Row) (a b : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, X.fee ⟨r, i⟩

/-- Log factor on a cycle or path, including **both** socket turns if present. -/
def total : Row → ℝ
  | .cy j => X.fare (.cy j) 0 X.s.N
  | .path p z =>
      X.fare (.path p z) (X.s.left p z) (X.s.right p z)
        + Real.log (X.bend ⟨.path p z, X.s.right p z⟩)

/-- Cycle equations at the test positions. -/
structure InTune (j : Node) : Prop where
  offset (i : ℤ) : X.offset ⟨.cy j, i⟩ = 0
  stitch (i : ℤ) :
    X.Stitch ⟨.cy j, i⟩ (X.chord ⟨.cy j, i - 1⟩) (X.chord ⟨.cy j, i⟩)
  total : X.total (.cy j) = 0

/-! ### Identities -/

variable {t : Tick} {x : Socket} {η θ : V 2}

theorem note_spot (ht : X.s.Spot t) :
    X.note t = (X.k.σ * X.pedal t, X.k.ordinary + X.k.σ • X.tip t) := by
  rw [note, ite_eq_left ht.corner, ht.2]

theorem note_socket (ht : X.s.Corner t) (hx : X.s.socket t = some x) :
    X.note t = (X.k.τ * X.wing x, X.k.aperture + X.k.τ • X.tip t) := by
  rw [note, ite_eq_left ht, hx]

theorem note_zero (ht : ¬ X.s.Corner t) : X.note t = 0 := ite_eq_right ht

theorem pedal_lever (hl : X.s.lever t = some x) : X.pedal t = X.gap x := by
  rw [pedal, hl]

theorem amp_lever (hl : X.s.lever t = some x) : X.amp t = X.k.β + X.k.τ * X.knob x := by
  rw [amp, Score.amp, hl]; rfl

theorem stitch_cy (j : Node) (i : ℤ) (q q' : Ends) :
    X.Stitch ⟨.cy j, i⟩ q q' ↔ Join (X.T ⟨.cy j, i⟩)
      (land (X.E ⟨.cy j, i - 1⟩) q) (launch (X.E ⟨.cy j, i⟩) q') := by
  rw [Stitch, Score.incoming_cy, Score.outgoing_cy]

theorem stitch_spot (ht : X.s.Spot t) (q q' : Ends) :
    X.Stitch t q q' ↔ Join (X.T t) (land (X.E t.pred) q) (launch (X.E t) q') := by
  rw [Stitch, ht.incoming, ht.outgoing]

theorem test_spot (ht : X.s.Spot t) (η θ : V 2) :
    X.test t η θ = (X.k.mix (X.err t η θ), 0, 0, 0) := by rw [test, ht.2]

@[simp] theorem fare_self (r : Row) (a : ℤ) : X.fare r a a = 0 := by simp [fare]

theorem fare_add (r : Row) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    X.fare r a b + X.fare r b c = X.fare r a c := by
  unfold fare
  rw [← Finset.Ico_union_Ico_eq_Ico h₁ h₂, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_Ico.mp h).2.not_ge (Finset.mem_Ico.mp k).1

theorem fare_next (r : Row) (a : ℤ) : X.fare r a (a + 1) = X.fee ⟨r, a⟩ := by
  have : Finset.Ico a (a + 1) = {a} := by
    ext; rw [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [fare, this, Finset.sum_singleton]

theorem fare_succ (r : Row) {a b : ℤ} (h : a ≤ b) :
    X.fare r a (b + 1) = X.fare r a b + X.fee ⟨r, b⟩ := by
  rw [← X.fare_add r h (by omega : b ≤ b + 1), fare_next]

namespace Good

variable {X} (h : X.Good)
include h

theorem after_zero (ht : ¬ X.s.Corner t) : X.after t = 0 := by
  rw [after, X.note_zero ht, h.gate ht]; rfl

theorem bend_gate (ht : ¬ X.s.Corner t) : X.bend t = 1 := by
  rw [bend, dw, h.gate ht]
  exact DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) (X.note t)).fst.fderiv _

theorem note_aperture (hx : x ∈ X.s.c.sockets) (z : ℤ) :
    X.note (X.s.aperture x z) =
      (X.k.τ * X.wing x, X.k.aperture + X.k.τ • X.tip (X.s.aperture x z)) :=
  X.note_socket (h.score.aperture_corner hx z) (h.score.socket_aperture ..)

theorem note_fork (hx : x ∈ X.s.c.sockets) (z : ℤ) :
    X.note (X.s.fork x z) =
      (X.k.σ * X.gap x, X.k.ordinary + X.k.σ • X.tip (X.s.fork x z)) := by
  rw [X.note_spot (h.score.fork_spot hx z), X.pedal_lever (h.score.lever_fork hx z)]

theorem mismatch_zero (he : X.err t η θ = 0) :
    mismatch (X.T t) (X.note t) η θ = 0 :=
  (smul_eq_zero.mp he).resolve_left (inv_ne_zero h.ε_pos.ne')

theorem test_zero (ht : X.test t η θ = 0) :
    mismatch (X.T t) (X.note t) η θ = 0 ∧
    ∀ x, X.s.socket t = some x → X.trim t x = 0 := by
  unfold test at ht
  cases hx : X.s.socket t <;> rw [hx] at ht
  · refine ⟨h.mismatch_zero (h.seed.mix ?_), by simp⟩
    rw [map_zero]
    exact congrArg Prod.fst ht
  case some x =>
    have he := h.seed.pre (ht.trans (map_zero _).symm)
    exact ⟨h.mismatch_zero (congrArg Prod.fst he), by simpa using congrArg Prod.snd he⟩

theorem join_test {l r : Phase} (hl : l.1 = X.note t) (hr : r.1 = X.after t)
    (ht : X.test t l.2 r.2 = 0) : Join (X.T t) l r :=
  ⟨by rw [hr, hl]; rfl, by rw [hl]; exact (h.test_zero ht).1⟩

theorem stitch_test (ht : X.s.Spot t)
    (ha : X.offset t.pred = 0)
    (hb : X.test t (X.right t.pred).2 (X.left t).2 = 0) :
    X.Stitch t (X.chord t.pred) (X.chord t) := by
  rw [X.stitch_spot ht]
  exact h.join_test ((X.right_pos ha).trans (by rw [Tick.succ_pred])) (X.left_pos t) hb

theorem tip_bound (t : Tick) : ‖X.tip t‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => Key.bound _ h.dial

theorem pedal_bound (t : Tick) : |X.pedal t| ≤ 1 := by
  unfold pedal
  cases X.s.lever t
  · simpa only [abs_neg, sync] using Key.bound (.sync _) h.dial
  · exact Key.bound _ h.dial

theorem note_bound (t : Tick) : ‖X.note t‖ < X.k.R / 2 := by
  have aux (a : V 2) (σ y : ℝ) (hs : 0 < σ) (ha : ‖a‖ + σ < X.k.R / 2)
      (hy : |y| ≤ 1) : ‖(σ * y, a + σ • X.tip t)‖ < X.k.R / 2 := by
    apply max_lt
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs]
      exact (mul_le_of_le_one_right hs.le hy).trans_lt (by linarith [norm_nonneg a])
    · apply (norm_add_le _ _).trans_lt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact lt_of_le_of_lt (by gcongr; exact mul_le_of_le_one_right hs.le (h.tip_bound _)) ha
  by_cases ht : X.s.Corner t
  · cases hx : X.s.socket t
    · rw [X.note_spot ⟨ht, hx⟩]
      exact aux _ _ _ h.seed.σ_pos h.seed.ordinary (h.pedal_bound _)
    · rw [X.note_socket ht hx]
      exact aux _ _ _ h.seed.τ_pos h.seed.aperture (Key.bound _ h.dial)
  · rw [X.note_zero ht, norm_zero]
    linarith [h.seed.R_big]

/-! ### Periodicity -/

theorem tip_shift (z : ℤ) (t : Tick) : X.tip (X.s.shift z t) = X.tip t := by
  unfold tip; rw [h.score.rep_shift]

theorem pedal_shift (z : ℤ) (t : Tick) : X.pedal (X.s.shift z t) = X.pedal t := by
  rw [pedal, Score.lever_shift, h.score.rep_shift]; rfl

theorem shim_shift (z : ℤ) (t : Tick) : X.shim (X.s.shift z t) = X.shim t := by
  rw [shim, h.score.rep_shift]; rfl

theorem note_shift (z : ℤ) (t : Tick) : X.note (X.s.shift z t) = X.note t := by
  classical
  simp only [note, Score.corner_shift, Score.socket_shift, h.pedal_shift, h.tip_shift]

theorem after_shift (z : ℤ) (ht : X.s.Post t) :
    X.after (X.s.shift z t) = X.after t := by
  rw [after, h.echo_T ht, h.note_shift]; rfl

theorem chord_shift (z : ℤ) (ht : X.s.Leg t) :
    X.chord (X.s.shift z t) = X.chord t := by
  rw [chord, h.after_shift _ ht.start, Score.succ_shift, h.note_shift]; rfl

theorem offset_shift (z : ℤ) (ht : X.s.Leg t) :
    X.offset (X.s.shift z t) = X.offset t := by
  rw [offset, h.echo_E ht, h.chord_shift _ ht, Score.succ_shift, h.note_shift]; rfl

theorem left_shift (z : ℤ) (ht : X.s.Leg t) :
    X.left (X.s.shift z t) = X.left t := by
  rw [left, h.echo_E ht, h.chord_shift _ ht]; rfl

theorem right_shift (z : ℤ) (ht : X.s.Leg t) :
    X.right (X.s.shift z t) = X.right t := by
  rw [right, h.echo_E ht, h.chord_shift _ ht]; rfl

theorem stretch_shift (z : ℤ) (ht : X.s.Leg t) :
    X.stretch (X.s.shift z t) = X.stretch t := by
  rw [stretch, h.echo_E ht, h.chord_shift _ ht]; rfl

theorem bend_shift (z : ℤ) (ht : X.s.Post t) :
    X.bend (X.s.shift z t) = X.bend t := by
  rw [bend, h.echo_T ht, h.note_shift]; rfl

theorem fee_shift (z : ℤ) (ht : X.s.Leg t) :
    X.fee (X.s.shift z t) = X.fee t := by
  rw [fee, h.bend_shift _ ht.start, h.stretch_shift _ ht]; rfl

theorem stitch_shift (z : ℤ) (ht : X.s.Corner t) :
    X.Stitch (X.s.shift z t) = X.Stitch t := by
  unfold Stitch
  rw [h.echo_T ht.post, Score.incoming_shift, Score.outgoing_shift,
      h.echo_E (h.score.incoming_leg ht), h.echo_E (h.score.outgoing_leg ht)]

theorem test_shift (z : ℤ) (ht : X.s.Post t) :
    X.test (X.s.shift z t) = X.test t := by
  unfold test err trim G
  rw [h.echo_T ht, h.note_shift, Score.socket_shift]

theorem fare_shift (z : ℤ) {r : Row} {a b : ℤ}
    (hr : ∀ i ∈ Ico a b, X.s.Leg ⟨r, i⟩) :
    X.fare (r.shift z) (a + z * X.s.N) (b + z * X.s.N) = X.fare r a b := by
  unfold fare
  rw [← Finset.sum_Ico_add']
  exact Finset.sum_congr rfl fun i hi => h.fee_shift z (hr i (Finset.mem_Ico.mp hi))

theorem total_path {p : Cord} (hp : p ∈ X.s.c.cords) (z : ℤ) :
    X.total (.path p z) = X.total (.path p 0) := by
  have hlr : X.s.left p 0 ≤ X.s.right p 0 :=
    (X.s.left_le_lo ..).trans ((h.score.lo_lt_hi ..).le.trans (X.s.hi_le_right ..))
  conv_lhs => rw [← zero_add z]
  rw [total, total, Score.left_add, Score.right_add]
  exact congrArg₂ (· + ·)
    (h.fare_shift z (fun _ hi => X.s.leg_path.mpr ⟨hp, hi⟩))
    (congrArg _ (h.bend_shift z (X.s.post_path.mpr ⟨hp, hlr, le_rfl⟩)))

theorem fare_period {j : Node} (hj : j ∈ X.s.c.nodes) (i : ℤ) :
    X.fare (.cy j) i (i + X.s.N) = X.total (.cy j) := by
  -- the sum over a period is unchanged when sliding both endpoints
  have hs : ∀ a b : ℤ, a ≤ b →
      X.fare (.cy j) a (a + X.s.N) = X.fare (.cy j) b (b + X.s.N) := by
    intro a b hab
    have hf := h.fare_shift 1 (a := a) (b := b) (r := .cy j)
      (fun _ _ => X.s.leg_cy.mpr hj)
    rw [Row.shift, one_mul] at hf
    apply add_right_cancel (b := X.fare (.cy j) a b)
    calc
      _ = X.fare (.cy j) a (b + X.s.N) := by
        rw [← hf]
        exact X.fare_add _ (le_add_of_nonneg_right h.score.N_pos.le)
          (by simpa using hab)
      _ = _ := by rw [← X.fare_add _ hab (le_add_of_nonneg_right h.score.N_pos.le), add_comm]
  rw [total]
  rcases le_total 0 i with h | h
  · rw [← hs _ _ h, zero_add]
  · rw [hs _ _ h, zero_add]

end Good

end Strings

/-! ## Regularity and convergence -/

open Filter
open scoped Topology ContDiff

section
variable {ι : Type*} {l : Filter ι} {Li : ι → Ends → ℝ}
  {L : Ends → ℝ} {n m : ℕ∞ω} {q : Ends}

theorem tends_lu (h : TendsCAt n l Li L q) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => lu (Li i)) (lu L) q :=
  (h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := along))

theorem tends_launch (h : TendsCAt n l Li L q) (hp : lu L q ≠ 0) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => launch (Li i)) (launch L) q :=
  tendsCAt_id.fst.prodMk (.pi fun j =>
    ((h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := ((0, Pi.single j 1), 0)))).neg.div
      (tends_lu h hm) hp)

theorem tends_land (h : TendsCAt n l Li L q) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => land (Li i)) (land L) q :=
  ((h.of_le (le_self_add.trans hm)).prodMk tendsCAt_id.snd).prodMk
    (.pi fun j => (h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := (0, Pi.single j 1))))

end

namespace Strings

structure Clean (X : Strings) (B : ℝ) : Prop extends X.Good where
  E {t q} : X.s.Leg t → ‖q‖ ≤ B → ContDiffAt ℝ 6 (X.E t) q
  T {t} : X.s.Post t → ∀ p, ContDiffAt ℝ 6 (X.T t) p
  lu_pos {t q} : X.s.Leg t → ‖q‖ ≤ B → 0 < lu (X.E t) q
  dw_pos {t p} : X.s.Post t → ‖p‖ ≤ B → 0 < dw (X.T t) p
  R_le : X.k.R ≤ B
  chord_bound {t} : X.s.Leg t → ‖X.chord t‖ ≤ B

namespace Clean
variable {X : Strings} {B : ℝ} (h : X.Clean B) {t : Tick}
include h

theorem note_le (t : Tick) : ‖X.note t‖ ≤ B := by
  linarith [h.note_bound t, h.seed.R_big, h.R_le]

theorem bend_pos (ht : X.s.Post t) : 0 < X.bend t := h.dw_pos ht (h.note_le t)

theorem stretch_pos (ht : X.s.Leg t) : 0 < X.stretch t := h.lu_pos ht (h.chord_bound ht)

theorem exp_fee (ht : X.s.Leg t) :
    Real.exp (X.fee t) = X.bend t * X.stretch t := by
  rw [fee, Real.exp_add, Real.exp_log (h.bend_pos ht.start), Real.exp_log (h.stretch_pos ht)]

end Clean

variable {ι : Type*}

/-- Convergence of scalar data at fixed score. -/
structure Tends (B : ℝ) (l : Filter ι) (Y : ι → Strings) (X : Strings) : Prop where
  clean : X.Clean B
  s (i : ι) : (Y i).s = X.s
  ε (i : ι) : (Y i).ε = X.ε
  k (i : ι) : (Y i).k = X.k
  d : Tendsto (fun i => (Y i).d) l (𝓝 X.d)
  E {t q} : X.s.Leg t → ‖q‖ ≤ B → TendsCAt 6 l (fun i => (Y i).E t) (X.E t) q
  T {t} : X.s.Post t → ∀ p, TendsCAt 6 l (fun i => (Y i).T t) (X.T t) p

namespace Tends

variable {B : ℝ} {l : Filter ι} {Y : ι → Strings} {X : Strings} {t : Tick}
    (h : Tends B l Y X)
include h

theorem mono {l' : Filter ι} (hl : l' ≤ l) : Tends B l' Y X :=
  ⟨h.clean, h.s, h.ε, h.k, h.d.mono_left hl,
   fun ht hq => (h.E ht hq).reindex (tendsto_id'.mpr hl),
   fun ht p => (h.T ht p).reindex (tendsto_id'.mpr hl)⟩

theorem read (k : Key) : Tendsto (fun i => k.read (Y i).d) l (𝓝 (k.read X.d)) :=
  (k.continuous_read.tendsto _).comp h.d

theorem tip (t : Tick) : Tendsto (fun i => (Y i).tip t) l (𝓝 (X.tip t)) := by
  unfold Strings.tip
  simp only [h.s]
  exact tendsto_pi_nhds.mpr fun _ => h.read _

theorem pedal (t : Tick) : Tendsto (fun i => (Y i).pedal t) l (𝓝 (X.pedal t)) := by
  simp only [Strings.pedal, h.s]
  cases X.s.lever t
  · exact (h.read _).neg
  · exact h.read _

theorem note (t : Tick) : Tendsto (fun i => (Y i).note t) l (𝓝 (X.note t)) := by
  classical
  simp only [Strings.note, h.s, h.k]
  split
  · cases X.s.socket t
    · exact ((h.pedal t).const_mul _).prodMk_nhds
        (tendsto_const_nhds.add (tendsto_const_nhds.smul (h.tip t)))
    · exact ((h.read _).const_mul _).prodMk_nhds
        (tendsto_const_nhds.add (tendsto_const_nhds.smul (h.tip t)))
  · exact tendsto_const_nhds

theorem probe (x : Socket) : Tendsto (fun i => (Y i).probe x) l (𝓝 (X.probe x)) := by
  unfold Strings.probe
  simp only [h.k]
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact (h.read _).const_mul _

theorem after (ht : X.s.Post t) :
    Tendsto (fun i => (Y i).after t) l (𝓝 (X.after t)) :=
  ((h.T ht _).tendsto_apply (h.note _)).prodMk_nhds (h.note _).snd_nhds

theorem chord (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).chord t) l (𝓝 (X.chord t)) :=
  (h.after ht.start).prodMk_nhds (h.note _).snd_nhds

theorem offset (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).offset t) l (𝓝 (X.offset t)) :=
  ((h.E ht (h.clean.chord_bound ht)).tendsto_apply (h.chord ht)).sub (h.note _).fst_nhds

theorem left (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).left t) l (𝓝 (X.left t)) :=
  (tends_launch (h.E ht (h.clean.chord_bound ht)) (h.clean.stretch_pos ht).ne'
    (m := 0) (by decide)).tendsto_apply (h.chord ht)

theorem right (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).right t) l (𝓝 (X.right t)) :=
  (tends_land (h.E ht (h.clean.chord_bound ht)) (m := 0) (by decide)).tendsto_apply (h.chord ht)

theorem bend (ht : X.s.Post t) :
    Tendsto (fun i => (Y i).bend t) l (𝓝 (X.bend t)) :=
  (tends_dw (h.T ht _) (m := 0) (by decide)).tendsto_apply (h.note _)

theorem stretch (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).stretch t) l (𝓝 (X.stretch t)) :=
  (tends_lu (h.E ht (h.clean.chord_bound ht)) (m := 0) (by decide)).tendsto_apply (h.chord ht)

theorem fee (ht : X.s.Leg t) :
    Tendsto (fun i => (Y i).fee t) l (𝓝 (X.fee t)) :=
  ((h.bend ht.start).log (h.clean.bend_pos ht.start).ne').add
    ((h.stretch ht).log (h.clean.stretch_pos ht).ne')

theorem fare {r : Row} {a b : ℤ} (hr : ∀ i ∈ Ico a b, X.s.Leg ⟨r, i⟩) :
    Tendsto (fun i => (Y i).fare r a b) l (𝓝 (X.fare r a b)) :=
  tendsto_finsetSum _ fun _ hi => h.fee (hr _ (Finset.mem_Ico.mp hi))

theorem total_cy {j : Node} (hj : j ∈ X.s.c.nodes) :
    Tendsto (fun i => (Y i).total (.cy j)) l (𝓝 (X.total (.cy j))) := by
  simp only [Strings.total, h.s]
  exact h.fare fun _ _ => X.s.leg_cy.mpr hj

theorem total_path {p : Cord} (hp : p ∈ X.s.c.cords) (z : ℤ) :
    Tendsto (fun i => (Y i).total (.path p z)) l (𝓝 (X.total (.path p z))) := by
  simp only [Strings.total, h.s]
  have ht : X.s.Post ⟨.path p z, X.s.right p z⟩ :=
    X.s.post_path.mpr ⟨hp, (X.s.left_le_lo ..).trans
      ((h.clean.score.lo_lt_hi ..).le.trans (X.s.hi_le_right ..)), le_rfl⟩
  exact (h.fare fun _ hi => X.s.leg_path.mpr ⟨hp, hi⟩).add
    ((h.bend ht).log (h.clean.bend_pos ht).ne')

theorem G (ht : X.s.Post t) (p : Pos) :
    TendsCAt 6 l (fun i => (Y i).G t) (X.G t) p := by
  unfold Strings.G
  simp only [h.ε]
  exact tends_delay (h.T ht p) _

theorem trim (ht : X.s.Post t) (x : Socket) :
    Tendsto (fun i => (Y i).trim t x) l (𝓝 (X.trim t x)) := by
  have hp := h.probe x
  have hg := ((tends_dx (h.G ht (X.note t)) (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).tendsto_apply (h.note _)
  let : ContinuousEval (Pos →L[ℝ] V 2) Pos (V 2) :=
    ⟨continuous_fst.clm_apply continuous_snd⟩
  have ha := hg.eval (tendsto_const_nhds (x := (1, 0)))
  unfold Strings.trim
  simp only [h.ε]
  apply Tendsto.prodMk_nhds
  · exact tendsto_finsetSum _ fun _ _ =>
      (tendsto_pi_nhds.mp hp _).mul (tendsto_pi_nhds.mp ha _)
  · unfold twist
    exact (hg.eval (tendsto_const_nhds.prodMk_nhds hp)).add (tendsto_const_nhds.smul hp)

variable {ηi θi : ι → V 2} {η θ : V 2}

theorem err (ht : X.s.Post t) (hi : Tendsto ηi l (𝓝 η)) (ho : Tendsto θi l (𝓝 θ)) :
    Tendsto (fun i => (Y i).err t (ηi i) (θi i)) l (𝓝 (X.err t η θ)) := by
  have hx := (tends_dx (h.T ht _) (m := 0) (by decide)).tendsto_apply (h.note t)
  unfold Strings.err
  simp only [h.ε]
  exact tendsto_const_nhds.smul ((hx.add ((h.bend ht).smul hi)).sub ho)

theorem test (ht : X.s.Post t) (hi : Tendsto ηi l (𝓝 η)) (ho : Tendsto θi l (𝓝 θ)) :
    Tendsto (fun i => (Y i).test t (ηi i) (θi i)) l (𝓝 (X.test t η θ)) := by
  simp only [Strings.test, h.s, h.k]
  have he := h.err ht hi ho
  cases X.s.socket t
  · exact ((X.k.mix.continuous.tendsto _).comp he).prodMk_nhds tendsto_const_nhds
  · exact (X.k.pre.continuous.tendsto _).comp (he.prodMk_nhds (h.trim ht _))

end Tends
end Strings

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
