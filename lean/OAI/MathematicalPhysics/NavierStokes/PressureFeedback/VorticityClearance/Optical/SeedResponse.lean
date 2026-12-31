module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Optical.DiscTestAndPhaseLifts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Mass
import OAI.Analysis.AsymptoticField.ChartIntegration

/-!
# Payloads for oscillatory integration — exact independence

`Frame.echo_total`: integrate a modulated payload (`Parcel`) at phase offset
σ. Result (`receive`) is insensitive to offsets on all *late* phases (slot ≥
threshold `i`). With threshold zero (`seat_total`), besides direct use, we also
compare moments to transfer angular/vertical bounds (`sharpen`).

Here we use all of the triangular nonstationary-phase hypothesis
(`Ticket.triangular`). Argument by repeated integration by parts; no Fourier
series required. The payload class is closed under suitable multipliers and
derivatives at a contraction cost ε < 1 relative to the oscillation scale.
`conservation` is the one-step identity; `Post.kill` handles one previously
uncontrolled angle by applying it to contract an operator norm for
angular variation; `Frame.dart` supplies the vector field. The iteration
extends over ordinary n to give exact identities.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Optical
open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open PressureLaw (Source labelIntegral labelIntegral_congr labelIntegral_add labelIntegral_sum
  norm_labelIntegral_le)
open scoped FastCol Asymptotic.FastAngles


variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ}

open Metric Filter Topology

/-- Allowed cost of a horizontal derivative, given threshold `i`. -/
def cost (b : Banner I J) (i : Slot J) : ℝ := rate 449 / band b i

def flat (b : Banner I J) (i : Slot J) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ (cost b i)⁻¹ ∧ v 2 = 0}

variable {i : Slot J} {K : Set AsymptoticVector3}

namespace Frame
variable (a : Frame b W Z)
include a

section

omit [Fintype I] [DecidableEq I]

lemma expensive (i) : H < cost b i := by
  unfold cost
  trop [a.band_pos i, a.band_small i]

lemma cost_pos (i) : 0 < cost b i := hp.trans (a.expensive i)

lemma flat_step {v} (hv : v ∈ flat b i) : v ∈ step Z :=
  ⟨hv.1.trans_lt (by trop [a.expensive i]), by rw [hv.2]; simp [a.pos]⟩

end

end Frame

/-- Horizontal-and-angular displacements over which we'll require analyticity;
this both defines the payload class and controls derivatives. -/
def parcelDirs (b : Banner I J) (i : Slot J) : Set (Banner.Z I) :=
  flat b i ×ˢ {e | ‖e‖ ≤ angularRate⁻¹}

omit p [HarmonicTransfer.FarApart] in
/-- One Col-compact set of angles meets every class. -/
lemma reps (I : Type) [Fintype I] [DecidableEq I] :
    ∃ S : Set (Yaw I), KSet S ∧ ∀ σ, ∃ τ ∈ S, Same σ τ := by
  obtain ⟨S, k, s⟩ := exists_kSet_superset (B := closedBall (0 : Yaw I) 1)
    isBounded_closedBall
  refine ⟨S, k, fun σ => ⟨fun j => σ j - cfloor (σ j), s ?_, fun _ => by simp⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  exact col_unit_le (Ico_subset_Icc_self (sub_cfloor_mem _))

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]

/-- A payload need only have horizontal and angular disc bounds. -/
structure Parcel (b : Banner I J) (W K : Set AsymptoticVector3)
    (i : Slot J) (g : Banner.Z I → E) : Prop where
  reg : RegularOn g (W ×ˢ univ)
  support : MovingDomain.Inside (W ×ˢ univ) (K ×ˢ univ) g
  cycle : Cycle W g
  trace : ∀ p ∈ W ×ˢ univ, ∀ v ∈ parcelDirs b i, Disc (fun z => g (p + z • v))

/-- Amplitude bound for a payload; this will automatically control derivatives. -/
def Weight (W : Set AsymptoticVector3) (g : Banner.Z I → E) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ p ∈ W ×ˢ univ, ‖g p‖ ≤ A

omit p [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] in
lemma slope {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] {f : X → E} {S : Set X} (h : RegularOn f S)
    (o : IsOpen S) {x} (hx : x ∈ S) (v) :
    dirDerivWithin univ v f x = deriv (fun z : 𝓡 => f (x + z • v)) 0 :=
  (hasDerivAt_dirDerivWithin_line (h.diff.differentiableAt (o.mem_nhds hx)) v).deriv.symm

/-- Context for working at fixed `W`, `K`. -/
structure Post (b : Banner I J) (W K : Set AsymptoticVector3) (Z : ℝ) : Prop extends Frame b W Z where
  compact : KSet K
  sub : K ⊆ W

namespace Post
variable (a : Post b W K Z) {g : Banner.Z I → E} {A : ℝ}
include a

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma inset : MovingDomain.Inset W K := ⟨_, a.compact, Subset.rfl, a.sub⟩

omit [FD E] [HarmonicTransfer.FarApart] in
lemma weight (h : Parcel b W K i g) : ∃ A, Weight W g A := by
  obtain ⟨S, s, r⟩ := reps I
  obtain ⟨A, A0, bnd⟩ := (a.compact.prod s).exists_bound
    (h.reg.ni.mono (fun _ hp => ⟨a.sub hp.1, trivial⟩))
  refine ⟨A, A0, ?_⟩
  rintro ⟨x, θ⟩ hx
  by_cases e : g (x, θ) = 0
  · simpa [e] using A0
  obtain ⟨φ, hφ, same⟩ := r θ
  rw [h.cycle.same h.reg.ni hx.1 same]
  exact bnd _ ⟨(h.support hx e).1, hφ⟩

omit [DecidableEq I] in
lemma stays {p : Banner.Z I} (hp : p ∈ W ×ˢ univ) {v} (hv : v ∈ parcelDirs b i)
    (z : 𝓡) (hz : ‖z‖ < 1) : p + z • v ∈ W ×ˢ univ :=
  ⟨a.live hp.1 (a.step_ray (a.flat_step hv.1) _ hz), trivial⟩

section

omit [FD E]

/-- Closed under all derivatives; for the analytic test use the closure of
the disc class (`Disc.cd` applied to the family of parallel lines). -/
lemma deriv (h : Parcel b W K i g) (d) : Parcel b W K i (dirDerivWithin univ d g) := by
  have o := a.op.prod (isOpen_univ (X := Yaw I))
  refine ⟨h.reg.cds_univ o [d],
    h.support.cd (o.sdiff (a.compact.isClosed.prod isClosed_univ)) d, ?_, ?_⟩
  · intro x hx θ k
    have he : (fun p => g (p + Banner.e k)) =ᶠ[𝓝 (x, θ)] g := by
      filter_upwards [o.mem_nhds (show (x, θ) ∈ W ×ˢ univ from ⟨hx, trivial⟩)]
      rintro ⟨y, φ⟩ hy
      simpa [Banner.e] using h.cycle y hy.1 φ k
    have e := he.fderiv_eq (𝕜 := 𝓡)
    rw [fderiv_comp_add_right] at e
    rw [dirDerivWithin_univ, dirDerivWithin_univ, ← e]
    simp [Banner.e]
  · intro p hp v hv
    have tr := Disc.cd (f := fun z q => g (q + z • v))
      ((o.eventually_mem hp).mono fun _ hq => h.trace _ hq v hv)
      (fun z hz => (h.reg.comp (RegularOn.id.add (.const _))
        (fun _ hq => a.stays hq hv z hz)).regAt (o.mem_nhds hp)) d
    simpa only [dirDerivWithin_univ, fderiv_comp_add_right] using tr

/-- No cost differentiating along a payload displacement (disc Cauchy estimate). -/
lemma deriv_base (h : Parcel b W K i g) (w : Weight W g A)
    {d} (hd : d ∈ parcelDirs b i) : Weight W (dirDerivWithin univ d g) A := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have : CompleteSpace E := ModelVectorSpace.complete
  refine ⟨w.1, fun p hp => ?_⟩
  rw [slope h.reg (a.op.prod isOpen_univ) hp]
  exact ((h.trace p hp d hd).bdisc (fun z hz => w.2 _ (a.stays hp hd z hz))).norm_deriv_le
    (by simp)

lemma deriv_cost (h : Parcel b W K i g) (w : Weight W g A)
    {R : ℝ} (pos : 0 < R) (d) (hd : ∀ s : 𝓡, ‖s‖ = R⁻¹ → s • d ∈ parcelDirs b i) :
    Weight W (dirDerivWithin univ d g) (R * A) := by
  obtain ⟨s, e⟩ := NormSurj.exists_eq (K := 𝓡) (inv_pos.mpr pos)
  refine ⟨mul_nonneg pos.le w.1, fun p hp => ?_⟩
  have u := (a.deriv_base h w (hd s e)).2 p hp
  rwa [dirDerivWithin_smul_dir, norm_smul, e, inv_mul_le_iff₀ pos] at u

lemma yaw_cost (h : Parcel b W K i g) (w : Weight W g A) (k) :
    Weight W (dirDerivWithin univ (Banner.e k) g) (angularRate * A) := by
  refine a.deriv_cost h w dp _ (fun s e => ?_)
  simp [Banner.e, parcelDirs, flat, (a.cost_pos i).le, norm_smul, e, Pi.norm_single]

lemma horiz_cost (h : Parcel b W K i g) (w : Weight W g A) {j} (hj : j ≠ 2) :
    Weight W (dirDerivWithin univ (asymptoticUnitVec j, 0) g) (cost b i * A) := by
  refine a.deriv_cost h w (a.cost_pos i) _ (fun s e => ?_)
  simp [parcelDirs, flat, norm_smul, e, asymptoticUnitVec, Pi.norm_single, hj.symm, dp.le]

end

end Post

/-! ## Slice integrals -/

omit p [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] in
lemma source {f : AsymptoticVector3 → E} (i : MovingDomain.Inset W K)
    (r : RegularOn f W) (s : MovingDomain.Inside W K f) :
    Source W f := by
  obtain ⟨_, k, sub, m⟩ := i
  exact ⟨r, _, k, m, s.weaken sub⟩

/-- Test at offset σ: slice the independent-angle payload at angular
coordinates `theta(x)+σ` and integrate in x. -/
def receive (b : Banner I J) (W : Set AsymptoticVector3) (g : Banner.Z I → E) (σ) :=
  labelIntegral W (b.slice σ g)

namespace Post
variable (a : Post b W K Z) {g : Banner.Z I → E} {A : ℝ}
include a

omit [HarmonicTransfer.FarApart] [FD E] in
lemma slice (h : Parcel b W K i g) (σ) : RegularOn (b.slice σ g) W :=
  a.t.ok.reg_slice a.op a.w.sub h.cycle h.reg σ

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] a in
lemma contained (h : Parcel b W K i g) (σ) : MovingDomain.Inside W K (b.slice σ g) :=
  fun _ hx ne => (h.support ⟨hx, trivial⟩ ne).1

omit [HarmonicTransfer.FarApart] [FD E] in
lemma ships (h : Parcel b W K i g) (σ) : Source W (b.slice σ g) :=
  source a.inset (a.slice h σ) (Post.contained h σ)

omit [HarmonicTransfer.FarApart] [FD E] in
lemma bound (h : Parcel b W K i g) (w : Weight W g A)
    {R} (p : 0 ≤ R) (r : ∀ x ∈ K, ‖x‖ ≤ R) (σ) :
    ‖receive b W g σ‖ ≤ R ^ 3 * A :=
  norm_labelIntegral_le a.w.region (a.ships h σ) p w.1
    (fun _ hx ne => r _ (Post.contained h σ hx ne)) (fun _ hx => w.2 _ ⟨hx, trivial⟩)

omit [HarmonicTransfer.FarApart] [ModelVectorSpace E E₀] [FD E] a in
lemma loop (h : Parcel b W K i g) (σ k) :
    receive b W g (σ + Pi.single k 1) = receive b W g σ := by
  refine labelIntegral_congr (fun x hx => ?_)
  simpa [Banner.slice, add_assoc] using h.cycle x hx (b.theta x + σ) k

section

omit [HarmonicTransfer.FarApart] [FD E]

lemma joint (h : Parcel b W K i g) :
    RegularOn (fun p => b.slice p.1 g p.2) (univ ×ˢ W) := by
  have r := (a.t.ok.reg_slice_iff a.op a.w.sub h.cycle).mpr h.reg
  exact r.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hp => ⟨hp.2, trivial⟩)

lemma reg (h : Parcel b W K i g) : Regular (receive b W g) :=
  -- `congr` avoids expensive kernel defeq on the two integral expressions.
  (a.inset.reg_integral .univ a.w.region (a.joint h) (fun σ _ => Post.contained h σ)).congr
    (fun _ _ => labelIntegral_congr fun _ _ => rfl)

lemma dirDerivWithin_receive (h : Parcel b W K i g) (σ v) :
    dirDerivWithin univ v (receive b W g) σ = receive b W (dirDerivWithin univ (0, v) g) σ := by
  refine (a.inset.cds_integral .univ a.w.region (a.joint h) (fun σ _ => Post.contained h σ)
    (mem_univ σ) [v]).trans (labelIntegral_congr fun x hx => ?_)
  simp only [cds, Banner.slice]
  rw [slope (h.reg.comp ((RegularOn.const x).prod ((RegularOn.const _).add RegularOn.id))
    (fun _ _ => ⟨hx, trivial⟩)) isOpen_univ (mem_univ _),
    slope h.reg (a.op.prod isOpen_univ) ⟨hx, trivial⟩]
  simp [add_assoc]

end

end Post

/-! ## Integrating by parts

Given a suitable vector field `u(x)` (`ArrayOK`), form the spatial divergence
of `u` times the slice. This still integrates to zero by compact support.
Compute by the chain rule:

* Spatial derivative terms at fixed angle give slices of `pushX`.
* Angular derivative terms give slices of `pushYaw`, with `cross` the
  derivative of the phase along `u`. -/

/-- Scalar coefficients independent of yaw. -/
structure Stamp (b : Banner I J) (W : Set AsymptoticVector3)
    (i : Slot J) (c : AsymptoticVector3 → 𝓡) : Prop where
  reg : RegularOn c W
  trace : ∀ x ∈ W, ∀ v ∈ flat b i, Disc (fun z => c (x + z • v))

def stamp (c : AsymptoticVector3 → 𝓡) (g : Banner.Z I → E) (p : Banner.Z I) := c p.1 • g p

/-- Angle coefficient. -/
def cross (b : Banner I J) (u : AsymptoticVector3 → AsymptoticVector3) (k) (x) := u x ⬝ᵥ b.grad k x

def each (u : AsymptoticVector3 → AsymptoticVector3) (j) (x) := u x j

def xDir (j : Fin 3) : Banner.Z I := (asymptoticUnitVec j, 0)
def pushX (u) (g : Banner.Z I → E) (j) := dirDerivWithin univ (xDir j) (stamp (each u j) g)
def pushYaw (b : Banner I J) (u) (g : Banner.Z I → E) (k) :=
  dirDerivWithin univ (Banner.e k) (stamp (cross b u k) g)

omit [HarmonicTransfer.FarApart] [FD E] in
lemma Stamp.parcel {c} (s : Stamp b W i c) {g : Banner.Z I → E} (h : Parcel b W K i g) :
    Parcel b W K i (stamp c g) where
  reg := (s.reg.comp RegularOn.id.fst (fun _ hp => hp.1)).smul h.reg
  support := h.support.smul _
  cycle := fun x hx θ k => congrArg (c x • ·) (h.cycle x hx θ k)
  trace p hp v hv := by
    have : IsUltrametricDist E := ModelVectorSpace.ultraDist
    exact (s.trace _ hp.1 _ hv.1).smul (h.trace p hp v hv)

omit p [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] [FD E] in
lemma Weight.stamp {g : Banner.Z I → E} {A} (h : Weight W g A)
    {c : AsymptoticVector3 → 𝓡} {R} (rp : 0 ≤ R) (hb : ∀ x ∈ W, ‖c x‖ ≤ R) :
    Weight W (Optical.stamp c g) (R * A) := by
  refine ⟨mul_nonneg rp h.1, fun p hp => ?_⟩
  rw [Optical.stamp, norm_smul]
  exact mul_le_mul (hb _ hp.1) (h.2 p hp) (norm_nonneg _) rp

/-- Vector-field multiplier with all needed analytic regularity. -/
structure ArrayOK (b : Banner I J) (W : Set AsymptoticVector3)
    (i : Slot J) (u : AsymptoticVector3 → AsymptoticVector3) : Prop where
  cols (j) : Stamp b W i (each u j)
  jumps (k) : Stamp b W i (cross b u k)

omit p [HarmonicTransfer.FarApart] in
lemma tilt_sum (x) (j) :
    (asymptoticUnitVec j, b.tiltDir x (asymptoticUnitVec j)) =
      xDir j + ∑ k, b.grad k x j • Banner.e k := by
  ext
  · simp [xDir, Banner.e, Prod.fst_sum]
  · simp [Banner.tiltDir, asymptoticUnitVec, xDir, Banner.e, Prod.snd_sum, Pi.single_apply]

omit [FD E] p [HarmonicTransfer.FarApart] in
lemma tilt_dirDerivWithin {g : Banner.Z I → E} {p} {x} {j} :
    dirDerivWithin univ (asymptoticUnitVec j, b.tiltDir x (asymptoticUnitVec j)) g p =
    dirDerivWithin univ (xDir j) g p + ∑ k, b.grad k x j • dirDerivWithin univ (Banner.e k) g p := by
  rw [tilt_sum]
  simp [dirDerivWithin]

namespace Post
variable (a : Post b W K Z) {g : Banner.Z I → E} {A : ℝ}
include a

omit [HarmonicTransfer.FarApart] [FD E] in
lemma yaw_stamp (h : Parcel b W K i g) {c} (s : Stamp b W i c)
    {x} (hx : x ∈ W) (φ k) :
    dirDerivWithin univ (Banner.e k) (stamp c g)
      (x, φ) = c x • dirDerivWithin univ (Banner.e k) g (x, φ) := by
  have o := a.op.prod (isOpen_univ (X := Yaw I))
  rw [slope (s.parcel h).reg o ⟨hx, trivial⟩, slope h.reg o ⟨hx, trivial⟩,
    ← deriv_const_smul_field]
  congr 2
  funext z
  simp [stamp, Banner.e]

variable {u : AsymptoticVector3 → AsymptoticVector3}

omit [HarmonicTransfer.FarApart] [FD E] in
/-- Divergence expansion. -/
lemma point (h : Parcel b W K i g) (s : ArrayOK b W i u) (σ) {x} (hx : x ∈ W) :
    ∑ j, dirDerivWithin univ (asymptoticUnitVec j) (b.slice σ (stamp (each u j) g)) x =
    (∑ j, b.slice σ (pushX u g j) x) + ∑ k, b.slice σ (pushYaw b u g k) x := by
  have t (j) := (s.cols j).parcel h
  simp_rw [fun j => a.t.ok.dirDerivWithin_slice a.op a.w.sub
    (t j).cycle (t j).reg hx σ (asymptoticUnitVec j),
    tilt_dirDerivWithin, Banner.slice, pushX, pushYaw]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [fun j => a.yaw_stamp h (s.cols j) hx,
    fun k => a.yaw_stamp h (s.jumps k) hx]
  simp [cross, dotProduct, each, Finset.sum_smul, smul_smul, mul_comm]

section

omit [FD E]

lemma x_parcel (h : Parcel b W K i g) (s : ArrayOK b W i u) (j) :
    Parcel b W K i (pushX u g j) := a.deriv ((s.cols j).parcel h) _

lemma yaw_parcel (h : Parcel b W K i g) (s : ArrayOK b W i u) (k) :
    Parcel b W K i (pushYaw b u g k) := a.deriv ((s.jumps k).parcel h) _

/-- Integral identity testing other payloads generated using `u`. -/
lemma conservation (h : Parcel b W K i g) (s : ArrayOK b W i u) (σ) :
    (∑ j, receive b W (pushX u g j) σ) +
      ∑ k, receive b W (pushYaw b u g k) σ = 0 := by
  have o := a.w.region
  have x (j) := a.ships (a.x_parcel h s j) σ
  have y (k) := a.ships (a.yaw_parcel h s k) σ
  have t (j) := a.ships ((s.cols j).parcel h) σ
  unfold receive
  rw [← labelIntegral_sum o (fun j _ => x j), ← labelIntegral_sum o (fun j _ => y j),
    ← labelIntegral_add o (.sum fun j _ => x j) (.sum fun j _ => y j),
    ← labelIntegral_congr (fun _ => a.point h s σ),
    labelIntegral_sum o (fun j _ => (t j).deriv o (asymptoticUnitVec j))]
  exact Finset.sum_eq_zero fun j _ => (t j).integral_dirDerivWithin o _

end

end Post

/-! ## Contraction -/

/-- A small multiplier isolates the yaw derivative in one direction. -/
structure Aim (b : Banner I J) (W : Set AsymptoticVector3) (i : Slot J) (k : I)
    (u : AsymptoticVector3 → AsymptoticVector3) (ε : ℝ)
      (moot : I → Prop) : Prop extends ArrayOK b W i u where
  horizontal : ∀ x ∈ W, u x 2 = 0
  cheap : ∀ x ∈ W, ‖u x‖ ≤ ε / cost b i
  hit : ∀ x ∈ W, cross b u k x = 1
  miss : ∀ x ∈ W, ∀ j, j ≠ k → ¬ moot j → ‖cross b u j x‖ ≤ ε / angularRate

/-- Angle in which every test result has zero slope. -/
def Killed (E : Type) {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] (b : Banner I J) (W K : Set AsymptoticVector3) (i : Slot J) (k : I) : Prop :=
  ∀ g : Banner.Z I → E, Parcel b W K i g → ∀ σ,
    dirDerivWithin univ (Pi.single k 1) (receive b W g) σ = 0

omit p [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] [NormedSpace 𝓡 E] [FD E] in
lemma Weight.mono {g : Banner.Z I → E} {A B} (w : Weight W g A) (h : A ≤ B) :
    Weight W g B := ⟨w.1.trans h, fun _ p => (w.2 _ p).trans h⟩

omit p [HarmonicTransfer.FarApart] [DecidableEq I] [FD E] in
/-- To bound the derivative along a period, it's enough to bound its oscillation
along the period. Compare to the secant slope (zero). -/
lemma period_drop {f : Yaw I → E} (r : Regular f) (v) (period : ∀ x, f (x + v) = f x)
    {A : ℝ} (h : ∀ x (t : 𝓡), ‖t‖ ≤ 1 → ‖dirDerivWithin univ v f
      (x + t • v) - dirDerivWithin univ v f x‖ ≤ A)
    (x) : ‖dirDerivWithin univ v f x‖ ≤ A := by
  simpa [period] using r.ni.dc_segment (fun y hy => (r.diff y hy).hasFDerivWithinAt)
    (fun _ _ => trivial) (t := 1)
    (fun t ht => h x t (by simpa using dc_norm_step ht))

open Finset in
omit [Scale] p [HarmonicTransfer.FarApart] [NormedSpace 𝓡 E] [FD E] in
lemma single_yaw [IsUltrametricDist E] {X : Fin 3 → E} {U : I → E}
    {A : ℝ} (ha : 0 ≤ A) (hx : ∀ j, ‖X j‖ ≤ A)
    (k : I) (hu : ∀ j, j ≠ k → ‖U j‖ ≤ A)
    (e : (∑ j, X j) + ∑ j, U j = 0) : ‖U k‖ ≤ A := by
  rw [← sum_erase_add _ _ (mem_univ k), ← add_assoc] at e
  rw [eq_neg_of_add_eq_zero_right e, norm_neg]
  refine um_add ?_ ?_
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun j _ => hx j)
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun j h => hu j (mem_erase.mp h).1)

namespace Post
variable (a : Post b W K Z) {g : Banner.Z I → E} {A : ℝ}
include a

variable {k : I} {u : AsymptoticVector3 → AsymptoticVector3} {ε : ℝ}
variable (ep : 0 ≤ ε) (s : Aim b W i k u ε (Killed E b W K i))
include ep s

omit [FD E] in
/-- Each spatial term's payload amplitude gains a factor ε: the multiplier
more than offsets the derivative cost. (Vertical term absent.) -/
lemma pushX_bound (h : Parcel b W K i g) (w : Weight W g A) (j) :
    Weight W (pushX u g j) (ε * A) := by
  by_cases hj : j = 2
  · subst j
    have pos := mul_nonneg ep w.1
    refine ⟨pos, fun p hp => ?_⟩
    have e : stamp (each u 2) g =ᶠ[𝓝 p] 0 := by
      filter_upwards [(a.op.prod isOpen_univ).eventually_mem hp] with q hq
      simp [stamp, each, s.horizontal _ hq.1]
    rw [pushX, dirDerivWithin_univ, e.fderiv_eq]
    simpa using pos
  · have c := a.cost_pos i
    refine (a.horiz_cost ((s.cols j).parcel h)
      (w.stamp (div_nonneg ep c.le)
        (fun x hx => (norm_le_pi_norm (u x) j).trans (s.cheap _ hx))) hj).mono ?_
    rw [← mul_assoc, mul_div_cancel₀ ε c.ne']

omit [FD E] in
/-- Each off-target angular term is similarly cheap, or integrates exactly
to zero as an offset derivative in an angle already controlled. -/
lemma miss (h : Parcel b W K i g) (w : Weight W g A) {j} (hj : j ≠ k) :
    Weight W (pushYaw b u g j) (ε * A) ∨ ∀ σ, receive b W (pushYaw b u g j) σ = 0 := by
  have m := (s.jumps j).parcel h
  by_cases e : Killed E b W K i j
  · exact .inr fun σ => (a.dirDerivWithin_receive m σ _).symm.trans (e _ m σ)
  · refine .inl ((a.yaw_cost m
      (w.stamp (div_nonneg ep dp.le) (fun _ hx => s.miss _ hx j hj e)) j).mono ?_)
    rw [← mul_assoc, mul_div_cancel₀ ε dp.ne']

omit ep [HarmonicTransfer.FarApart] [FD E] in
/-- The remaining (target-angle) term integrates to the desired offset derivative. -/
lemma hit (h : Parcel b W K i g) (σ) :
    dirDerivWithin univ (Pi.single k 1) (receive b W g) σ = receive b W (pushYaw b u g k) σ := by
  have m := (s.jumps k).parcel h
  have e : receive b W (stamp (cross b u k) g) = receive b W g := by
    funext φ
    exact labelIntegral_congr (fun x hx => by simp [Banner.slice, stamp, s.hit x hx])
  rw [← e]
  exact a.dirDerivWithin_receive m σ _

omit [FD E] in
/-- With such a multiplier, the k-th angle is killed too. -/
lemma kill (small : ε < 1) : Killed E b W K i k := by
  obtain ⟨R, rp, r⟩ := a.compact.isBounded.exists_pos_norm_le
  let v : Yaw I := Pi.single k 1
  let L := R ^ 3 * angularRate
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  -- Bound the operator norm testing payloads, sup norm on the input,
  -- k-th derivative seminorm on the output. The zeroth step just needs
  -- this operator to be bounded; at each step we shrink the bound.
  have decay (n : ℕ) (g : Banner.Z I → E) (h : Parcel b W K i g)
      {A} (w : Weight W g A) (σ) :
      ‖dirDerivWithin univ v (receive b W g) σ‖ ≤ L * ε ^ n * A := by
    induction n generalizing A g σ with
    | zero =>
      rw [a.dirDerivWithin_receive h, pow_zero, mul_one, show L *
        A = R ^ 3 * (angularRate * A) by rw [← mul_assoc]]
      exact a.bound (a.deriv h _) (a.yaw_cost h w k) rp.le r σ
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_assoc _ ε A]
      have pos : 0 ≤ L * ε ^ n * (ε * A) := by
        have := w.1; have : 0 < L := mul_pos (by positivity) dp
        positivity
      -- Pass to oscillation of the slope.
      refine period_drop (a.reg h) v (fun x => Post.loop h x k) ?_ σ
      intro x t ht
      let diff (G : Banner.Z I → E) := receive b W G (x + t • v) - receive b W G x
      -- Small payloads have small test slope by induction, hence small test oscillation.
      have osc {G} (p : Parcel b W K i G) (q : Weight W G (ε * A)) :
          ‖diff G‖ ≤ L * ε ^ n * (ε * A) :=
        ((a.reg p).ni.dc_dirDerivWithin (a.reg p).diff (fun _ _ => trivial)
          (fun _ _ => ih _ p q _)).trans (mul_le_of_le_one_left pos ht)
      -- Apply the divergence identity to control oscillation of the target term
      -- (the slope), since each other term has small test oscillation.
      have bal : (∑ j, diff (pushX u g j)) + ∑ j, diff (pushYaw b u g j) = 0 := by
        unfold diff
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_add_sub_comm,
          a.conservation h s.toArrayOK, a.conservation h s.toArrayOK, sub_self]
      rw [a.hit s h, a.hit s h]
      refine single_yaw pos (fun j => osc (a.x_parcel h s.toArrayOK j)
        (a.pushX_bound ep s h w j)) k (fun j hj => ?_) bal
      rcases a.miss ep s h w hj with q | e
      · exact osc (a.yaw_parcel h s.toArrayOK j) q
      · unfold diff
        rwa [e, e, sub_self, norm_zero]
  intro g h σ
  obtain ⟨A, w⟩ := a.weight h
  rw [← norm_le_zero_iff]
  have : Tendsto (fun n => L * ε ^ n * A) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ep small).const_mul L).mul_const A
  exact ge_of_tendsto' this (fun n => decay n g h w σ)

end Post

/-! ## The multiplier from triangularity -/

def saving : ℝ := Real.exp (-0.01 * p.B 360)

namespace Frame
variable (a : Frame b W Z)
include a

omit [Fintype I] [DecidableEq I] in
lemma freq_mono {j k} (h : j ≤ k) : length b k ≤ length b j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · trop [a.t.long k, a.t.gap h]

omit [Fintype I] [DecidableEq I] in
lemma dart {moot : I → Prop} {k u}
    (r : i ≤ b.slot k)
    (d : Ticket.Dart b k {j | i ≤ b.slot j ∧ ¬ moot j} u) :
    Aim b W i k u saving moot := by
  have flow {f : AsymptoticVector3 → AsymptoticVector3} {A} (reg : RegularOn f b.W)
      (jet : ∀ x ∈ b.W, JetBound Ticket.pitchDirs f x A)
      {x} (hx : x ∈ W) {v} (hv : v ∈ flat b i) :
      Disc (fun z => f (x + z • v)) :=
    (BDisc.of_cjet_line a.t.region.isOpen reg jet
      (mem_closedBall_zero_iff.mpr ((a.flat_step hv).1.le.trans (by trop [])))
      (fun _ hz => a.w.sub (a.live hx (a.step_ray (a.flat_step hv) _ hz)))).disc
  have bound (x) (hx : x ∈ W) := (d.jet x (a.w.sub hx)).norm
  refine ⟨⟨?_, ?_⟩, fun _ hx => d.horizontal _ (a.w.sub hx), ?_,
    fun _ hx => d.own _ (a.w.sub hx), ?_⟩
  · exact fun j => ⟨(d.reg.mono a.w.sub).apply j,
      fun _ hx _ hv => (flow d.reg d.jet hx hv).apply j⟩
  · intro j
    unfold cross dotProduct
    constructor
    · have := d.reg.mono a.w.sub
      have g := (a.t.ok.reg j).mono a.w.sub
      fun_prop
    · intro x hx v hv
      have := flow d.reg d.jet hx hv
      have g := flow (a.t.ok.reg j) (a.t.pitch j) hx hv
      exact Disc.sum _ (fun k _ => (this.apply k).mul (g.apply k))
  · intro x hx
    unfold saving cost band
    trop [a.t.long (b.slot k), a.freq_mono r, bound x hx]
  · intro x hx j hj h
    unfold cross saving
    by_cases e : i ≤ b.slot j
    · exact (d.small _ (a.w.sub hx) j ⟨e, h⟩ hj).trans (by trop [])
    -- Early angle: use frequency separation.
    · have before := (not_le.mp e).trans_le r
      refine (norm_dotProduct_le ..).trans ?_
      trop [bound x hx, (a.t.pitch j x (a.w.sub hx)).norm, a.t.long (b.slot k), a.t.gap before]

end Frame

namespace Post
variable (a : Post b W K Z) {g : Banner.Z I → E} {A : ℝ}
include a

omit [FD E] in
/-- All late angles have to be killed: within those still uncontrolled,
triangularity could always handle one more. -/
lemma killed (j) (r : i ≤ b.slot j) : Killed E b W K i j := by
  by_contra e
  let T := {k | i ≤ b.slot k ∧ ¬ Killed E b W K i k}
  obtain ⟨k, ⟨p, n⟩, u, d⟩ := a.t.triangular (show T.Nonempty from ⟨j, r, e⟩)
  exact n (a.kill (Real.exp_pos _).le (a.dart p d) (by trop []))

end Post

/-- Agreeing in early offsets. -/
def Pair (b : Banner I J) (i : Slot J) (σ τ : Yaw I) : Prop :=
  ∀ k, b.slot k < i → σ k = τ k

omit p [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma Pair.zero (σ τ) : Pair b 0 σ τ :=
  fun _ h => False.elim ((not_lt_of_ge (Fin.zero_le _)) h)

omit [FD E] in
/-- Exact independence of the late offsets. -/
lemma Frame.echo_total (a : Frame b W Z) (stock : MovingDomain.Inset W K)
    {g : Banner.Z I → E} (h : Parcel b W K i g) {σ τ} (pair : Pair b i σ τ) :
    receive b W g σ = receive b W g τ := by
  obtain ⟨L, k, u, v⟩ := stock
  have p : Post b W L Z := ⟨a, k, v⟩
  replace h : Parcel b W L i g := { h with support := h.support.weaken (prod_mono u Subset.rfl) }
  have zero (φ) : dirDerivWithin univ (σ - τ) (receive b W g) φ = 0 := by
    rw [show σ - τ = ∑ j, (σ j - τ j) • Pi.single j 1 from
      funext fun j => by simp [Pi.single_apply]]
    simp only [dirDerivWithin, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    rcases lt_or_ge (b.slot j) i with e | e
    · rw [pair j e, sub_self, zero_smul]
    · exact smul_eq_zero_of_right _ (p.killed j e g h φ)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  simpa using (p.reg h).ni.segment_le (p.reg h).diff (x := τ) (v := σ - τ)
    (fun _ _ => trivial) (A := 0) (fun _ _ => by rw [zero, norm_zero])

/-! ## Sharpening a vertical cap -/

namespace Frame
variable (a : Frame b W Z)
include a

/-- Single-frame totals are independent of all offsets. -/
lemma seat_total {f : Field I E}
    (h : Good b W Z f) (stock : MovingDomain.Inset W K)
      (s : ∀ σ, MovingDomain.Inside W K (f σ)) (σ τ) :
    labelIntegral W (f σ) = labelIntegral W (f τ) := by
  have p : Parcel b W K 0 (seat b f) := by
    refine ⟨a.seat_reg h, fun _ hp ne => ⟨s _ hp.1 ne, trivial⟩, h.tag.loops, ?_⟩
    intro x hx v hv
    exact a.disc h hx.1 x.2 (Disc.line _ _) (fun _ hz =>
      a.step_ray (a.flat_step hv.1) _ hz)
      (Disc.line _ _) (fun _ hz => yaw_ray hv.2 _ hz)
  simpa [receive, slice_seat] using a.echo_total stock p (Pair.zero σ τ)

/-- The section at zero yaw-offset already sees the full amplitude
of a compact scalar. Compare all even moments. -/
lemma peak {f : Field I 𝓡}
    (h : Good b W Z f) (stock : MovingDomain.Inset W K) (s : ∀ σ, MovingDomain.Inside W K (f σ))
    {A} (hb : ∀ y ∈ W, ‖f 0 y‖ ≤ A) (σ x) (hx : x ∈ W) :
    ‖f σ x‖ ≤ A := by
  have ap := (norm_nonneg _).trans (hb x hx)
  by_contra! e
  obtain ⟨B, ab, bf⟩ := exists_between e
  have bp := ap.trans_lt ab
  -- Some fixed ball contributes at scale B > A; detect with a high even power.
  obtain ⟨r, rp, on⟩ := Metric.eventually_nhds_iff.mp
    ((a.op.eventually_mem hx).and (((a.reg h σ).continuousOn.continuousAt
      (a.op.mem_nhds hx)).norm.eventually (lt_mem_nhds bf)))
  obtain ⟨R, p, v⟩ := stock.isBounded.exists_pos_norm_le
  have lim : Tendsto (fun n : ℕ => R ^ 3 * ((A / B) ^ 2) ^ n) atTop (𝓝 0) := by
    have d := div_nonneg ap bp.le
    have q : (A / B) ^ 2 < 1 := pow_lt_one₀ d ((div_lt_one bp).mpr ab) (by decide)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) q).const_mul (R ^ 3)
  obtain ⟨n, np, c⟩ := ((eventually_gt_atTop 0).and (lim.eventually
    (gt_mem_nhds (pow_pos rp 3)))).exists
  let g : Field I 𝓡 := fun τ y => f τ y ^ (2 * n)
  have m : Good b W Z g := by unfold g; spool [h]
  have sg (τ) : MovingDomain.Inside W K (g τ) :=
    (s τ).of_imp (fun y _ e => by simp [g, e, np.ne'])
  have wrap (τ) := source stock (a.reg m τ) (sg τ)
  have low : B ^ (2 * n) * r ^ 3 ≤ ‖labelIntegral W (g σ)‖ := by
    refine lower_spaceIntegral rp ((wrap σ).space a.w.region) ?_ (x := x) ?_
    · intro y
      by_cases hy : y ∈ W
      · rw [indicator_of_mem hy]; unfold g; rw [pow_mul]; positivity
      · simp [hy]
    · intro y hy
      rw [indicator_of_mem (on hy).1]
      unfold g; rw [norm_pow]
      exact pow_le_pow_left₀ bp.le (on hy).2.le _
  rw [a.seat_total m stock sg σ 0] at low
  have lo := low.trans <| norm_labelIntegral_le a.w.region (wrap 0) p.le
    (pow_nonneg ap (2 * n)) (fun _ hy ne => v _ (sg 0 hy ne)) (fun y hy => by
      unfold g; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb y hy) _)
  apply c.not_ge
  rw [← pow_mul, div_pow, ← mul_div_assoc]
  exact (le_div_iff₀' (pow_pos bp _)).mpr lo

/-- Unit-price derivative transfer. Use peak matching on all derivatives;
these are still in the angular class. -/
lemma section_jet {f : Field I AsymptoticVector3} (h : Good b W Z f)
    (stock : MovingDomain.Inset W K) (s : ∀ σ, MovingDomain.Inside W K (f σ))
    {P A} (hb : ∀ x ∈ W, JetBound P (f 0) x A)
    (σ x) (hx : x ∈ W) : JetBound P (f σ) x A := by
  obtain ⟨L, k, sub, v⟩ := stock
  let g (ds) (τ) := cds univ ds (f τ)
  have iter (ds) : Good b W Z (g ds) ∧ ∀ τ, MovingDomain.Inside W L (g ds τ) := by
    induction ds with
    | nil => exact ⟨h, fun τ => (s τ).weaken sub⟩
    | cons d ds ih => exact ⟨a.deriv ih.1 d, fun τ => (ih.2 τ).cd (a.op.sdiff k.isClosed) d⟩
  refine ⟨(a.reg h σ).regAt (a.op.mem_nhds hx), fun ds hd =>
    (pi_norm_le_iff_of_nonneg (hb x hx).nonneg).mpr fun j => ?_⟩
  refine a.peak (f := fun τ y => g ds τ y j) ?_ (K := L) ⟨_, k, Subset.rfl, v⟩
    (fun τ => ((iter ds).2 τ).of_imp (fun _ _ e => by rw [e]; rfl))
    (fun y hy => (norm_le_pi_norm (g ds 0 y) j).trans ((hb y hy).bound ds hd)) σ x hx
  spool [(iter ds).1]

end Frame

omit [DecidableEq I] in
/-- Vertical displacement tilted by axial slope: this does not change
the phase offset (mod periods). -/
lemma up_same (a : Frame b W Z) {x} (hx : x ∈ b.W) {r} (hr : ‖r‖ < Z⁻¹) (θ)
    {z : 𝓡} (hz : ‖z‖ < 1) :
    Same (b.theta (x + z • up r) + (θ - b.theta x))
      (θ + z • (r • axial a.t)) := by
  obtain ⟨w⟩ := wave a.t hx
  have yf := small_front (a.step_ray (a.up_mem hr) x hz).1.le
  have h := w.angle (infront x) yf (θ - b.theta x)
  rw [show z • up r = up (z * r) from smul_smul ..] at *
  rwa [w.climb (infront x) yf, add_sub_cancel, mul_smul] at h

/-- Sharper vertical regularity on the reference section improves the vertical scale
of the angular class. Use the split test, with vertical probe tilted to follow a
fixed offset slice (controlled by `section_jet`). -/
lemma Frame.sharpen (a : Frame b W Z)
    {f : Field I AsymptoticVector3} {Z' A} (h : Good b W Z f)
    (stock : MovingDomain.Inset W K) (s : ∀ σ, MovingDomain.Inside W K (f σ))
    (w : Width b W Z')
    (hb : ∀ x ∈ W, ∀ r : 𝓡, ‖r‖ ≤ Z'⁻¹ → JetBound {up r} (f 0) x A) :
    Good b W Z' f := by
  have c : Frame b W Z' := ⟨a.t, w⟩
  obtain ⟨_, _, bound⟩ := h.bound
  refine c.via_disc (a.joint h).ni h.tag bound _ (climb_yaw c) ?_ ?_
  · intro x hx θ v hv z e he
    have d : v ∈ step Z := ⟨hv.1, by rw [z]; simp [a.pos]⟩
    exact a.disc h hx θ (Disc.line _ _) (fun _ hz => a.step_ray d x hz)
      (Disc.line _ _) (fun _ hz => yaw_ray (yaw_le he) θ hz)
  · intro x hx θ r hr
    have live := fun z hz => c.live hx (c.step_ray (c.up_mem hr) x (z := z) hz)
    exact (BDisc.of_cjet_line a.op (a.reg h _)
      (a.section_jet h stock s (fun y hy => hb y hy r hr.le) (θ - b.theta x)) rfl live).disc.congr
      fun z hz => a.readout h (live z hz) (up_same c (c.w.sub hx) hr θ hz)

end PressureFeedback.VorticityClearance.Optical

end

end OAI.MathematicalPhysics.NavierStokes
