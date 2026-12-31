module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Optical.SeedResponse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Optical
open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open PressureLaw (Source labelIntegral labelIntegral_congr labelIntegral_add)

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ}

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F]
  [NormedSpace 𝓡 F] [ModelVectorSpace F F₀] [FD F]

/-- Workspace (`frame`), placement `Y`, source density `f`, support `K`. -/
structure KernelInput (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)
    (E : Type) {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] where
  frame : Frame b W Z
  Y : Field I AsymptoticVector3
  pane : Good b W Z Y
  change (σ) : IsChange W (Y σ)
  tall : Prop
  lanes : Lanes b W Z Y tall
  low : ¬ tall → Upright W Z Y
  f : Field I E
  good : Good b W Z f
  K : Set AsymptoticVector3
  stock : MovingDomain.Inset W K
  support (σ) : MovingDomain.Inside W K (f σ)

/-- Kernel test enough for working one regularization at a time.

`trace`: gives analyticity on a parametric test. Ask of the physical
separation vector: analytic, norm never larger than its original norm.
A useful way to think of denominator regularity: on an open disc such
an analytic vector is strictly closer to its original value than its
original norm (unless identically zero). -/
structure RawOK (M : AsymptoticVector3 → E → F) : Prop where
  reg : Regular (fun p : AsymptoticVector3 × E => M p.1 p.2)
  zero (x) : M x 0 = 0
  trace {r : 𝓡 → AsymptoticVector3} {f : 𝓡 → E} (hr : BDisc r ‖r 0‖) (d : Disc f) :
    Disc (fun z => M (r z) (f z))

/-- Setting incl. the choice of a regularized kernel `M`. -/
structure Raw (b : Banner I J) (W : Set AsymptoticVector3) (Z : ℝ)
    (E : Type) {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (F : Type) {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    extends KernelInput b W Z E where
  M : AsymptoticVector3 → E → F
  filter : RawOK M

namespace KernelInput
variable (s : KernelInput b W Z E)

/-- Pull back an output `B` (which takes phase offset and physical point). -/
def pulled (B : Yaw I → AsymptoticVector3 → F) : Field I F :=
  fun σ x => B σ (s.Y σ x)

/-- Read the pullback in independent-angle coordinates. -/
def screen (B : Yaw I → AsymptoticVector3 → F) := seat b (s.pulled B)

/-- Disc tests sufficient to pass a kernel to the seat. -/
structure ClearTest (B : Yaw I → AsymptoticVector3 → F) : Prop where
  watcher {y σ} (hd : ∀ x ∈ s.K, (rate 380)⁻¹ ≤ ‖y - s.Y σ x‖) (τ) :
    B τ y = B σ y
  tag : b.TagSlice W (s.screen B)
  across : ∀ x ∈ W, ∀ θ, ∀ v ∈ step Z, v 2 = 0 → ∀ e ∈ yaw I,
      Disc (fun t => s.screen B (x + t • v, θ + t • e))
  upwards : ∀ x ∈ W, ∀ θ (r : 𝓡), ‖r‖ < Z⁻¹ →
      Disc (fun t => s.screen B (x + t • up r, θ + t • (r • axial s.frame.t)))

end KernelInput

namespace Raw
variable (s : Raw b W Z E F)

def integrand (σ) (y q) := s.M (y - s.Y σ q) (s.f σ q)

/-- Raw kernel output, at phase offset σ and observer y. -/
def output (σ) (y) := labelIntegral W (s.integrand σ y)

/-- Insert a cutoff on the source labels. -/
def part (m : AsymptoticVector3 → 𝓡) (σ) (y) :=
  labelIntegral W (fun q => m q • s.integrand σ y q)

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma support_integrand (σ y) : MovingDomain.Inside W s.K (s.integrand σ y) :=
  (s.support σ).of_imp (fun _ _ h => by rw [integrand, h, s.filter.zero])

omit [ModelVectorSpace F F₀] [FD F] in
lemma joint (y) : RegularOn (fun p => s.integrand p.1 y p.2) (univ ×ˢ W) :=
  s.filter.reg.comp (((RegularOn.const _).sub (s.frame.joint s.pane)).prod
    (s.frame.joint s.good)) (fun _ _ => trivial)

omit [FD F] in
lemma wrap {m : AsymptoticVector3 → 𝓡} (r : RegularOn m W) (σ y) :
    Source W (fun q => m q • s.integrand σ y q) :=
  source s.stock
    (r.smul ((s.joint y).comp ((RegularOn.const σ).prod .id) (fun _ hx => ⟨trivial, hx⟩)))
    ((s.support_integrand σ y).smul m)

omit [FD F] in
lemma split {m : AsymptoticVector3 → 𝓡} (r : RegularOn m W) (σ y) :
    s.output σ y = s.part m σ y + s.part (fun q => 1 - m q) σ y := by
  rw [part, part,
    ← labelIntegral_add s.frame.w.region (s.wrap r σ y) (s.wrap ((RegularOn.const 1).sub r) σ y)]
  exact labelIntegral_congr (fun _ _ => by rw [← add_smul, add_sub_cancel, one_smul])

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma part_one (σ y) : s.part (fun _ => 1) σ y = s.output σ y :=
  labelIntegral_congr fun _ _ => one_smul _ _

section

omit [ModelVectorSpace F F₀] [FD F]

lemma period {σ τ} (h : Same σ τ) (y) : s.output σ y = s.output τ y :=
  labelIntegral_congr fun _ hx => by
    rw [integrand, integrand, s.frame.roundtrip s.good hx h, s.frame.roundtrip s.pane hx h]

lemma read_screen {x θ σ} (hx : x ∈ W) (h : Same (b.theta x + σ) θ) :
    s.screen s.output (x, θ) = s.output σ (s.Y σ x) := by
  have e : Same (θ - b.theta x) σ := by simpa using h.symm.sub (.refl (b.theta x))
  change s.output (θ - b.theta x) (s.Y (θ - b.theta x) x) = _
  rw [s.frame.roundtrip s.pane hx e, s.period e]

lemma loop : Cycle W (s.screen s.output) :=
  fun x hx θ k => s.read_screen hx (by simpa using (Same.once θ k).symm)

end

end Raw

/-! ## Reduction to tests of raw integrals -/

open Filter Topology

namespace KernelInput
variable (s : KernelInput b W Z E)

omit [ModelVectorSpace E E₀] [FD E] in
/-- The test and joint NI (near-internality) suffice. In particular this
gets a global value bound for free: compact set of phase representatives,
physical points in a bounded set. -/
lemma good_of_clear {B : Yaw I → AsymptoticVector3 → F} (c : s.ClearTest B)
    (ni : NearlyInternal (fun p : Yaw I × AsymptoticVector3 => B p.1 p.2)) :
      Good b W Z (s.pulled B) := by
  have n : NearlyInternalOn (fun p => s.pulled B p.1 p.2) (univ ×ˢ W) :=
    ni.after (NearlyInternalOn.id.fst.prod (s.frame.joint s.pane).ni)
  have n' := s.frame.seat_ni c.tag.loops n
  obtain ⟨S, k, reps⟩ := reps I
  obtain ⟨R, _, y⟩ := s.pane.bound
  obtain ⟨A, _, bnd⟩ := k.tube_bound (f := B) (ni.mono (subset_univ _)) R
  refine s.frame.via_disc n c.tag (A := A) ?_ _ (climb_yaw s.frame) c.across c.upwards
  intro σ x hx
  obtain ⟨τ, ht, e⟩ := reps σ
  have u := Cycle.same c.tag.loops n' hx ((Same.refl (b.theta x)).add e)
  simp [screen, seat] at u
  rw [u]
  exact bnd τ ht _ (y _ x hx)

include F₀ in
omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] [FD F] in
lemma clear_limit {B : Yaw I → AsymptoticVector3 → F} {A : 𝓡 → Yaw I → AsymptoticVector3 → F}
    (h : ∀ᶠ d in 𝓝[>] 0, s.ClearTest (A d))
    (lim : ∀ σ y, Tendsto (fun d => A d σ y) (𝓝[>] 0) (𝓝 (B σ y))) :
    s.ClearTest B := by
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  have t p : Tendsto (fun d => s.screen (A d) p) (𝓝[>] 0) (𝓝 (s.screen B p)) :=
    lim _ _
  constructor
  · intro y σ hd τ
    exact tendsto_nhds_unique_of_eventuallyEq (lim τ y) (lim σ y)
      (h.mono fun _ c => c.watcher hd τ)
  · exact .of_flick fun _ hx _ _ g =>
      tendsto_nhds_unique_of_eventuallyEq (t _) (t _)
        (h.mono fun _ c => c.tag.flick hx g)
  · intro x hx θ v hv f e he
    exact Disc.of_eventually_tendsto (h.mono fun _ c => c.across x hx θ v hv f e he)
      (fun _ _ => t _)
  · intro x hx θ r hr
    exact Disc.of_eventually_tendsto (h.mono fun _ c => c.upwards x hx θ r hr)
      (fun _ _ => t _)

omit [ModelVectorSpace E E₀] [FD E] in
lemma travel : MovingDomain.Travel (Prod.snd ⁻¹' W) (fun p => s.Y p.1 p.2) where
  op := s.frame.w.region.preimage NearlyInternalOn.id.snd
  reg := (s.frame.joint s.pane).mono (fun _ h => ⟨trivial, h⟩)
  inj σ := (s.change σ).inj
  det _ h := (s.change _).det _ h

lemma lading : MovingDomain.Lading univ (Prod.snd ⁻¹' W) (fun p => s.f p.1 p.2) := by
  rw [← univ_prod]
  exact (Inlage.prod .univ s.frame.w.region s.stock).lading (s.frame.joint s.good)
    (fun _ hp ne => ⟨trivial, s.support _ hp.2 ne⟩)

variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}
  {K : 𝓡 → AsymptoticVector3 → E → F}

omit p [HarmonicTransfer.FarApart] in
lemma raw_ok (door : MovingDomain.Door m T K) {d} (hd : 0 < d) : RawOK (K d) where
  reg := door.reg hd
  zero x := (door.linear hd x).map_zero
  trace hr hf := by
    have : IsUltrametricDist E := ModelVectorSpace.ultraDist
    refine Disc.of_local_bound fun z hz => ?_
    obtain ⟨_, _, b⟩ := (hf z hz).bound_on_unit
    exact ⟨_, (door.fare hd (Keel.of_bdisc hr hz) (IsTate.fare (hf z hz) b)
      (norm_pos_iff.mpr hd.ne') (le_max_right _ _)).bdisc⟩

/-- This is how we'll deduce the result for the singular operator from
the regular approximants. Joint regularity handled separately on the
actual output. -/
lemma push (run : ∀ c : Raw b W Z E F, c.ClearTest c.output)
    (op : MovingDomain.CargoOp m T) : KernelReceipt b W Z s.Y s.K s.f T := by
  let B σ := T (MovingDomain.denPush W (s.Y σ) (s.f σ))
  obtain ⟨K, k⟩ := op
  have c : s.ClearTest B := by
    refine s.clear_limit (A := fun d σ y =>
      MovingDomain.emitRaw K d (Prod.snd ⁻¹' W)
        (fun p => s.Y p.1 p.2) (fun p => s.f p.1 p.2) (σ, y)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact run ⟨s, K d, raw_ok k hd⟩
    · intro σ y
      exact (k.tends_emitRaw s.travel s.lading kSet_singleton (subset_univ {σ})).tendsto_at
        (show (σ, y) ∈ ({σ} : Set (Yaw I)) ×ˢ univ from ⟨rfl, trivial⟩)
  exact ⟨s.good_of_clear c ((COp.reg_emitOp k.op s.travel s.lading).ni.mono
    (fun _ _ => ⟨trivial, trivial⟩)), c.watcher⟩

end KernelInput

namespace Raw
variable (s : Raw b W Z E F)

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] [FD F] in
/-- Analyticity of an integrand. Since we have a zero test, it's enough
to control the separation vector conditionally on crossing the active
source region. -/
lemma integrand_disc {m : AsymptoticVector3 → 𝓡} {y q : 𝓡 → AsymptoticVector3} {σ : 𝓡 → Yaw I}
    (live : ∀ z, ‖z‖ < 1 → q z ∈ W) (dy : Disc y) (dm : Disc (fun z => m (q z)))
    (dp : Disc (fun z => s.Y (σ z) (q z))) (df : Disc (fun z => s.f (σ z) (q z)))
    (safe : ∀ t, ‖t‖ < 1 → m (q t) ≠ 0 → q t ∈ s.K →
      ∀ z, ‖z‖ < 1 → ‖y z - s.Y (σ z) (q z)‖ ≤ ‖y 0 - s.Y (σ 0) (q 0)‖) :
    Disc (fun z => m (q z) • s.integrand (σ z) (y z) (q z)) := by
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  by_cases h : ∃ t, ‖t‖ < 1 ∧ m (q t) ≠ 0 ∧ q t ∈ s.K
  · obtain ⟨t, ht, p, k⟩ := h
    exact dm.smul (s.filter.trace ((dy.sub dp).bdisc (safe t ht p k)) df)
  · refine (Disc.const (0 : F)).congr fun z hz => ?_
    by_cases p : m (q z) = 0
    · rw [p, zero_smul]
    · rw [(s.support_integrand _ _).eq_zero (live z hz) (fun k => h ⟨z, hz, p, k⟩), smul_zero]

end Raw

/-! ## Paying the far field in a late band -/

variable {i : Slot J}

/-- Set earlier offsets. -/
def lock (b : Banner I J) (i : Slot J) (σ τ : Yaw I) : Yaw I :=
  fun k => if b.slot k < i then σ k else τ k

section

omit p [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I]

lemma lock_self {σ τ} (h : Pair b i σ τ) : lock b i σ τ = τ := by
  ext k
  unfold lock
  split
  · exact h k (by assumption)
  · rfl

lemma pair_lock (σ τ) : Pair b i σ (lock b i σ τ) :=
  fun _ h => by simp [lock, h]

lemma lock_same {σ τ α β} (h : Same σ τ) (g : Same α β) :
    Same (lock b i σ α) (lock b i τ β) := by
  intro k
  unfold lock
  split
  · exact h k
  · exact g k

end

omit p [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma regular_lock (σ) : Regular (lock b i σ) := by
  unfold lock
  exact RegularOn.pi (fun k => by by_cases h : b.slot k < i <;> simp [h] <;> fun_prop)

open Ticket
namespace Frame
variable (a : Frame b W Z)
include a

omit [Fintype I] [DecidableEq I] in
lemma flat_near {v} (hv : v ∈ flat b i) : ‖v‖ ≤ band b i := by
  refine hv.1.trans ?_
  unfold cost
  trop [a.band_pos i]

/-- Trace along a payload direction, freezing early offsets.

That is: for the earlier angles use the phases plus fixed offsets,
keeping the later angles independent. The earlier frequencies are
cheap enough for this at the payload scale. -/
lemma lock_disc (σ) {f : Field I E} (h : Good b W Z f)
    {x} (hx : x ∈ W) (θ) {v} (hv : v ∈ parcelDirs b i) :
    Disc (fun z => f (lock b i σ ((θ + z • v.2) - b.theta (x + z • v.1))) (x + z • v.1)) := by
  obtain ⟨w⟩ := wave a.t (a.w.sub hx)
  let y (z : 𝓡) := x + z • v.1
  let φ (z : 𝓡) := θ + z • v.2
  have step (z) (hz : ‖z‖ < 1) := a.step_ray (a.flat_step hv.1) x hz
  have front (z) (hz : ‖z‖ < 1) := small_front (step z hz).1.le
  let q z := lock b i (w.tone (y z) + σ) (φ z)
  have dq : Disc q := by
    apply Disc.pi
    intro k
    by_cases hk : b.slot k < i <;> simp only [lock, hk, ite_true, ite_false]
    · exact ((w.tone_disc (Disc.line _ _) front).add (.const σ)).apply k
    · exact (Disc.line _ _).apply k
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  refine (a.disc h hx (lock b i (w.tone x + σ) θ) (Disc.line _ _) step dq ?_).congr ?_
  swap
  · intro z hz
    exact (a.readout h (a.live hx (step z hz)) (by
      intro k
      by_cases hk : b.slot k < i
      · simpa [q, y, lock, hk] using w.same (front z hz) k
      · simp [q, φ, lock, hk])).symm
  · intro z hz
    refine (pi_norm_lt_iff (inv_pos.mpr dp)).mpr fun k => ?_
    rw [Pi.sub_apply]
    by_cases hk : b.slot k < i
    · simp only [q, lock, hk, ite_true, Pi.add_apply, add_sub_add_right_eq_sub]
      refine (a.early w (front z hz) ?_ k hk).trans_lt (by trop [])
      rw [add_sub_cancel_left]
      trop [hz, a.flat_near hv.1]
    · simp only [q, lock, hk, ite_false]
      exact (norm_le_pi_norm (φ z - θ) k).trans_lt (yaw_ray hv.2 θ hz)

end Frame

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma flat_diff {v} (hv : v ∈ flat b i) (x) {z t : 𝓡} (hz : ‖z‖ < 1) (ht : ‖t‖ < 1) :
    (x + z • v) - (x + t • v) ∈ flat b i := by
  rw [add_sub_add_left_eq_sub]
  exact ⟨by trop [hz, ht, hv.1], by simp [hv.2]⟩

namespace Raw
variable (s : Raw b W Z E F)

omit [FD F] in
/-- Exterior criterion at a late-angle shift. Clearance tested through
every source point in the masked support. -/
lemma echo {m} (w : Stamp b W i m) {σ τ} (pair : Pair b i σ τ)
    {y} (ok : ∀ x ∈ s.K, m x ≠ 0 → ∀ q, q - x ∈ flat b i → ∀ φ, Pair b i σ φ →
      ‖y - s.Y φ q‖ = ‖y - s.Y σ x‖) :
    s.part m σ y = s.part m τ y := by
  -- Test the integrand with earlier offsets frozen. Unrestricted early offsets
  -- could lose the separation assumed for the kernel disc test.
  let g : Field I F := fun κ x => m x • s.integrand (lock b i σ κ) y x
  have loop : Cycle W (seat b g) := by
    intro x hx θ k
    have same := lock_same (b := b) (i := i) (Same.refl σ)
      ((Same.once θ k).sub (Same.refl (b.theta x)))
    unfold seat g integrand
    rw [s.frame.roundtrip s.pane hx same, s.frame.roundtrip s.good hx same]
  suffices h : Parcel b W s.K i (seat b g) by
    have p := s.frame.echo_total s.stock h pair
    simpa only [receive, slice_seat, g,
      lock_self (b := b) (i := i) (σ := σ) (τ := σ) (fun _ _ => rfl),
      lock_self pair, part] using p
  refine ⟨?_, ?_, loop, ?_⟩
  · rw [← s.frame.t.ok.reg_slice_iff s.frame.op s.frame.w.sub loop]
    simp only [slice_seat]
    exact (w.reg.comp RegularOn.id.fst (fun _ hp => hp.1)).smul
      ((s.joint y).comp
        (((regular_lock (b := b) (i := i) σ).comp RegularOn.id.snd (fun _ _ => trivial)).prod
          RegularOn.id.fst) (fun _ hp => ⟨trivial, hp.1⟩))
  · exact fun p hp ne => ⟨((s.support_integrand _ _).smul m) hp.1 ne, trivial⟩
  · rintro ⟨x, θ⟩ hx v hv
    -- Need denominator safety if we intersect the (masked) source support
    -- at some t. Use clearance anchored at that particular point:
    -- every z on the test is at `flat` displacement from it.
    refine s.integrand_disc (fun _ hz => s.frame.live hx.1
      (s.frame.step_ray (s.frame.flat_step hv.1) x hz)) (.const y)
      (w.trace x hx.1 _ hv.1) (s.frame.lock_disc σ s.pane hx.1 θ hv)
      (s.frame.lock_disc σ s.good hx.1 θ hv) ?_
    intro t ht nz k z hz
    exact le_of_eq ((ok _ k nz _ (flat_diff hv.1 x hz ht) _ (pair_lock σ _)).trans
      (ok _ k nz _ (flat_diff hv.1 x (by simp) ht) _ (pair_lock σ _)).symm)

end Raw

/-! ## Aperture geometry for fixed-observer echoes -/

open Geo Metric
variable [CollarTheory]

namespace Raw
variable (s : Raw b W Z E F)

abbrev Lane (x : AsymptoticVector3) := LaneCard b W Z s.Y s.tall x

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀]
  [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
lemma lane {x} (hx : x ∈ W) : Nonempty (s.Lane x) := s.lanes _ hx

/-- Ordinary patch radius for the comparison placement. -/
abbrev patchSize : ℝ := (rate 320)⁻¹
omit [Scale] [HarmonicTransfer.FarApart] [CollarTheory] in
lemma patchSize_pos : 0 < patchSize := by trop []

namespace Lane
variable {s} {x} (l : s.Lane x)
include l

section

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory]

lemma pos : 0 < l.R := zero_lt_one.trans_le l.rose.deep

lemma stay' {q y} (hq : q ∈ l.U) (h : y - q ∈ step Z) : y ∈ l.U := by
  simpa using l.stay q hq _ h

lemma site : l.U ⊆ b.W := l.sub.trans s.frame.w.sub

end

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
lemma patch {d} (h : d ≤ patchSize) : ball x d ⊆ b.W :=
  (ball_subset_ball (h.trans (by trop []))).trans (s.frame.t.thick x (l.site l.loc))

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
lemma chart {d} (h : d ≤ patchSize) (σ) : IsChange (ball x d) (l.ext σ) :=
  (l.rose.pose σ).mono (.ball ..) (l.patch h)

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
/-- Collar: a local inverse estimate giving a physical ball. -/
lemma cover {d} (p : 0 < d) (h : d ≤ patchSize) (σ) :
    ball (l.ext σ x) (d / (rate 366 * l.R)) ⊆ l.ext σ '' ball x d := by
  refine CollarTheory.physical (A := 1) p (by trop [l.pos]) (by simp) (l.chart h σ) ?_ ?_
    _ (mem_image_of_mem _ (mem_ball_self p))
  · intro q hq y hy
    rw [Matrix.one_mulVec] at hy
    exact ball_shift hq hy
  · intro q hq
    rw [one_mul]
    exact l.rose.inverse σ q (l.patch h hq)

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
/-- Physical separation from label separation, paying the depth at x.
For labels in the same lane, we can use the comparison placement —
real workspace may be too thin for the ball argument. -/
lemma sep {d} (p : 0 < d) (h : d ≤ patchSize) {q} (hq : q ∈ W) (g : d ≤ ‖q - x‖) (σ) :
    d / (rate 366 * l.R) ≤ ‖s.Y σ x - s.Y σ q‖ := by
  by_cases e : q ∈ l.U
  · rw [l.agree _ l.loc, l.agree _ e, norm_sub_rev]
    by_contra! h'
    obtain ⟨y, hy, k⟩ := l.cover p h σ (mem_ball_iff_norm.mpr h')
    have eq := (l.rose.pose σ).inj (l.patch h hy) (l.site e) k
    exact g.not_gt (mem_ball_iff_norm.mp (eq ▸ hy))
  · trop [l.outside σ q hq e, h, l.rose.deep]

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀]
  [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
lemma lateral (σ) {y} (hy : y ∈ b.W) {v : AsymptoticVector3} (z : v 2 = 0) :
    ‖jacobianWithin univ (l.ext σ) y *ᵥ v‖ ≤ rate 366 / l.R * ‖v‖ := by
  have p : 0 ≤ rate 366 / l.R * ‖v‖ := by trop [l.pos]
  rw [Matrix.mulVec_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun j _ => ?_
  rw [op_smul_eq_smul]
  by_cases e : j = 2
  · simpa [e, z] using p
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (l.rose.horizontal σ y hy j e) (norm_le_pi_norm v j) (norm_nonneg _)
      (by trop [l.pos])

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
/-- Conversely, horizontal label cost pays physical cost. -/
lemma flat_price (σ) {q} (h : q - x ∈ flat b i) :
    ‖s.Y σ x - s.Y σ q‖ ≤ rate 366 / l.R * ‖q - x‖ := by
  have step := s.frame.flat_step h
  rw [l.agree σ l.loc, l.agree _ (l.stay' l.loc step), norm_sub_rev]
  refine walk (l.chart le_rfl σ).reg
    (mem_ball_self patchSize_pos) (mem_ball_iff_norm.mpr (step.1.trans (by trop []))) ?_
  intro y hy
  rw [← jacobianWithin_mulVec]
  exact l.lateral σ (l.patch le_rfl hy) h.2

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] [CollarTheory] in
/-- If separated from an observer y at the band scale (physical price),
can charge the payload-horizontal displacement and the change in
later offsets: observer distance is constant. -/
lemma clear {y σ} (gap : band b i / (rate 366 * l.R) ≤ ‖y - s.Y σ x‖)
    (q) (h : q - x ∈ flat b i) (φ) (pair : Pair b i σ φ) :
    ‖y - s.Y φ q‖ = ‖y - s.Y σ x‖ := by
  have g : ‖s.Y σ x - s.Y φ q‖ < band b i / (rate 366 * l.R) := by
    rw [← sub_add_sub_cancel _ (s.Y φ x)]
    have k := h.1
    unfold cost band at k
    unfold band
    trop [l.late i σ φ pair, l.flat_price φ h, k, l.pos, s.frame.t.long i]
  have e := g.trans_le gap
  rw [IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub _ _ _ e.ne',
    max_eq_left e.le]

end Lane

omit [FD F] [CollarTheory] in
/-- At an exterior observer, band-scale separation for every source.
Thus cancellation with no early angles. -/
lemma watcher {y σ} (hd : ∀ x ∈ s.K, (rate 380)⁻¹ ≤ ‖y - s.Y σ x‖) (τ) :
    s.output τ y = s.output σ y := by
  rw [← s.part_one, ← s.part_one]
  refine (s.echo ⟨.const _, fun _ _ _ _ => .const _⟩ (.zero _ _) ?_).symm
  intro x hx _
  obtain ⟨l⟩ := s.lane (s.stock.sub hx)
  exact l.clear (by trop [l.rose.deep, hd x hx, s.frame.band_small 0])

omit [FD F] in
/-- Internal observer: cancellation for a source tail, late angles.
Tail criterion: band-scale separation in label space. -/
lemma far {x} (hx : x ∈ W)
    {m} (w : Stamp b W i m) (away : ∀ q, m q ≠ 0 → band b i ≤ ‖q - x‖)
    {σ τ} (pair : Pair b i σ τ) :
    s.part m σ (s.Y σ x) = s.part m τ (s.Y σ x) := by
  refine s.echo w pair ?_
  intro q hq ne
  obtain ⟨l⟩ := s.lane (s.stock.sub hq)
  refine l.clear ?_
  rw [norm_sub_rev]
  exact l.sep (s.frame.band_pos i) ((s.frame.band_small i).trans (by trop [])) hx
    (by rw [norm_sub_rev]; exact away q ne) σ

end Raw

/-! ## Applying tail cancellation -/

/-- Label radial cutoff at radius r, with derivative budget. -/
structure Mask (x : AsymptoticVector3) (r : ℝ) where
  p : 0 < r
  m : AsymptoticVector3 → 𝓡
  reg : Regular m
  jet (q) : JetBound {v | ‖v‖ ≤ r} m q 1
  near {q} : m q ≠ 0 → ‖q - x‖ ≤ r
  far {q} : 1 - m q ≠ 0 → r ≤ ‖q - x‖

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma mask (x) {r} (p : 0 < r) : Nonempty (Mask x r) := by
  obtain ⟨m, h, j, k, u⟩ := exists_ballCut x p
  exact ⟨p, m, h, j, fun ne => by simpa [dist_eq_norm] using k ne,
    fun ne => le_of_not_gt (fun h => ne (by rw [u _ (mem_ball_iff_norm.mpr h), sub_self]))⟩

namespace Mask
variable {x r} (c : Mask x r)

def tail (q) := 1 - c.m q

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma regOn : RegularOn c.m W := c.reg.mono (subset_univ _)

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma disc {f} (d : Disc f) (h : ∀ z, ‖z‖ < 1 → ‖f z - f 0‖ ≤ r) :
    Disc (fun z => c.m (f z)) :=
  d.compose_cjet c.p h c.regOn (fun q _ => c.jet q)

omit [Fintype I] [DecidableEq I] [CollarTheory] in
/-- Tail cutoff fits multiplier test at the given band if radius adequate. -/
lemma stamp (a : Frame b W Z) (h : band b i ≤ r) : Stamp b W i c.tail where
  reg := (RegularOn.const _).sub c.regOn
  trace x _ v hv := by
    refine (Disc.const _).sub (c.disc (Disc.line _ _) ?_)
    intro z hz
    exact (a.flat_near (flat_diff hv _ hz (by simp))).trans h

end Mask

namespace Raw
variable (s : Raw b W Z E F)

omit [FD F] in
/-- Test a gate shift by splitting in label space at that band.
Tail: cancels. Nearer sources: gate invariance propagates. -/
lemma tag : b.TagSlice W (s.screen s.output) := by
  refine ⟨s.loop, ?_⟩
  intro x hx θ i τ g
  obtain ⟨c⟩ := mask x (s.frame.band_pos i)
  let σ := θ - b.theta x
  let κ := θ + τ - b.theta x
  have pair : Pair b i σ κ := fun k hk => by
    simp [σ, κ, s.frame.t.shift (s.frame.w.sub hx) g k hk.ne]
  have y : s.Y κ x = s.Y σ x := s.pane.tag.gate x hx θ i τ g
  change s.output κ (s.Y κ x) = s.output σ (s.Y σ x)
  rw [y, s.split c.regOn, s.split c.regOn]
  refine congrArg₂ _ (labelIntegral_congr ?_) (s.far hx (c.stamp s.frame le_rfl)
    (fun _ ne => c.far ne) pair).symm
  intro q hq
  dsimp only [σ, κ]
  by_cases h : c.m q = 0
  · rw [h, zero_smul, zero_smul]
  · rw [Raw.integrand, Raw.integrand, s.frame.hears s.pane hx g hq (c.near h),
      s.frame.hears s.good hx g hq (c.near h)]

end Raw
end PressureFeedback.VorticityClearance.Optical

end

end OAI.MathematicalPhysics.NavierStokes
