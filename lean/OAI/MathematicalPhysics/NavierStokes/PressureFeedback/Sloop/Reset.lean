module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Helm.Companion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Escorts, passive costs and the flat-leg receipt

Lemmas to put together receipts (Paper III RX.e).

* Use different companions to get aperture certificates on
  different lanes (even if their depths differ).
* Local cost on passive labels following a thread.
* Get the full receipt on an ordinary (flat) leg, and prepare
  for the dip by allowing a shallow companion on a deeper slip.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open SmoothRepresentative Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Geometry receipts depend only on germs -/

@[expose] public noncomputable section
namespace PressureFeedback.Sloop

open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section Germs
open scoped Topology

variable [Scale]
variable {Y S Y' S' : Path} {p : 𝓡 × AsymptoticVector3}
  {t : 𝓡} {x : AsymptoticVector3} {d X Z l n : ℝ}

lemma normFrame_congr (e : Y' =ᶠ[𝓝 p] Y) : normFrame Y' d p = normFrame Y d p := by
  rw [normFrame, normFrame, MovingDomain.frame_congr e]

private lemma vel_congr (e : Y' =ᶠ[𝓝 p] Y) :
    normFrame (MovingDomain.dot Y') d p = normFrame (MovingDomain.dot Y) d p :=
  normFrame_congr ((eventually_eventually_nhds.mpr e).mono fun _ h => MovingDomain.dot_congr h)

variable [Params]

theorem Paid.congr (h : Paid Y t x d X Z l n) (e : Y' =ᶠ[𝓝 (t, x)] Y) :
    Paid Y' t x d X Z l n :=
  ⟨h.jet.congr e, h.frame.congr
    ((eventually_eventually_nhds.mpr e).mono fun _ g => normFrame_congr g),
    (normFrame_congr e).symm ▸ h.inv⟩

theorem Paired.congr (h : Paired Y t x d Z) (e : Y' =ᶠ[𝓝 (t, x)] Y) :
    Paired Y' t x d Z := by
  obtain ⟨l, a, n, b, c, h⟩ := h
  exact ⟨l, a, n, b, c, h.congr e⟩

theorem Stable.congr {Ω} (h : Stable Ω Y S t x d Z)
    (e : Y' =ᶠ[𝓝 (t, x)] Y)
    (f : ∀ y ∈ Ω, S' =ᶠ[𝓝 (t, y)] S) : Stable Ω Y' S' t x d Z := by
  intro y m k
  rw [normFrame_congr e, normFrame_congr (f y m), vel_congr e, vel_congr (f y m)]
  exact h y m k

theorem Near.congr (h : Near Y S t x d)
    (e : Y' =ᶠ[𝓝 (t, x)] Y) (f : S' =ᶠ[𝓝 (t, x)] S) :
    Near Y' S' t x d where
  pos := by rw [e.eq_of_nhds, f.eq_of_nhds]; exact h.pos
  vel := by rw [MovingDomain.dot_congr e, MovingDomain.dot_congr f]; exact h.vel
  mat := by rw [normFrame_congr e, normFrame_congr f]; exact h.mat
  mat_dot := by rw [vel_congr e, vel_congr f]; exact h.mat_dot

end Germs

/-! ## Companion receipts -/

section
variable [Scale] [p : Params]

wvariable LaunchLabels.Address Material.Farm

wvariable Day Act Encore Hall Interlude

variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : ℕ} (b : Banner I J)

/-- Ordinary receipt (flat leg, also for the resetting placement
itself in so far as the `Calm` pricing holds). -/
structure OnCourse (v : Voyage) (Y : Scroll I) : Prop where
  reg : RegularOn Y (v.leg.J ×ˢ stage I)
  size : ∀ x ∈ v.leg.J ×ˢ stage I, ‖Y x‖ ≤ 1
  wear {i t} : Calm v i t → ∀ σ τ, Wear workspace i (sectionAt Y σ) (sectionAt Y τ) t
  near {i t} : Calm v i t → ∀ σ, ∀ x ∈ workspace, ∀ c, Near (sectionAt Y σ) v.S t x (d₂ c i t)
  tack {i t} : Calm v i t → Tack b front i (sectionAt Y) t

end

namespace Helm

section Escorts

/-!
## The aperture certificate, lane by lane
-/

variable [Scale] [p : Params]

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
variable {V W : Set AsymptoticVector3} {Z : ℝ}

private lemma glue {f : VorticityClearance.Field I AsymptoticVector3}
    (v : Eyepiece b V Z) (w : Eyepiece b W Z)
    (h : Good b V Z f) (k : Good b W Z f) : Good b (V ∪ W) Z f := by
  obtain ⟨A, l⟩ := h.filed
  obtain ⟨B, r⟩ := k.filed
  refine ⟨⟨fun x mx => mx.elim (h.tag.loops x) (k.tag.loops x),
    fun x mx => mx.elim (h.tag.gate x) (k.tag.gate x)⟩,
    max A B, l.nonneg.trans (le_max_left ..), ?_, ?_⟩
  · change NearlyInternalOn _ ((V ∪ W) ×ˢ _)
    rw [union_prod]
    exact ((v.book.rules h).seat_reg.union (w.book.rules k).seat_reg
      (v.width.region.prod .univ) (w.width.region.prod .univ)).ni
  · intro x a ray
    rcases ray.mem.1 with m | m
    · have mx : x ∈ V ×ˢ univ := ⟨m, trivial⟩
      exact (l.mono (le_max_left ..)).extends' (v.sheet.ray mx
        (ray.dir.elim id (fun e => e ▸ v.sheet.zero mx)))
    · have mx : x ∈ W ×ˢ univ := ⟨m, trivial⟩
      exact (r.mono (le_max_right ..)).extends' (w.sheet.ray mx
        (ray.dir.elim id (fun e => e ▸ w.sheet.zero mx)))

variable {v : Voyage} {Y : Scroll I} {t : 𝓡}

wvariable LaunchLabels.Address Material.Farm

/-! ## Patching

A gate is an open label region, roomy enough to contain
the tested label shifts. On one or two such gates we can give
aperture receipts by comparison with the companion extensions.
-/

open scoped Topology

structure Gate (W : Set AsymptoticVector3) : Prop where
  sub : W ⊆ workspace
  op : OpenRep W
  soft {d x} : x ∈ W → Soft d → x + d ∈ W

section
wvariable YardLaws

wvariable ArcOK GridOK

abbrev room (c : Bool) := workspace ∩ lanes c

lemma room_gate (c) : Gate (room c) :=
  ⟨inter_subset_left, work_open.inter (ArcOK.lanes_open _),
    fun m h => ⟨h.work m.1, h.lanes m.2⟩⟩

omit p [YardLaws] [ArcOK] [Hall] [Encore] [GridOK] in
lemma rooms : front = room false ∪ room true := inter_union_distrib_left ..

lemma active_gate : Gate front := by
  rw [rooms]
  have a := room_gate false
  have b := room_gate true
  exact ⟨union_subset a.sub b.sub, a.op.union b.op, fun m h =>
    m.elim (fun mx => Or.inl (a.soft mx h)) (fun mx => Or.inr (b.soft mx h))⟩

end

wvariable Day Act Encore Hall

/-- Agreement with a companion on a gate, at an appropriate price. -/
structure Escort (b : Banner I J) (i : ℕ) (Y : Scroll I) (t : 𝓡)
    (W : Set AsymptoticVector3) (v : Voyage) (X : Scroll I) : Prop extends Companion b v X where
  date : t ∈ v.leg.J
  tall : v.Z ≤ secZ i
  base : v.R ≤ R₂ i
  gate : Gate W
  eq (σ) : EqOn (sectionAt Y σ) (sectionAt X σ) (v.leg.J ×ˢ W)

namespace Escort
variable {i : ℕ} {X : Scroll I} (e : Escort b i Y t W v X) {x : AsymptoticVector3}
include e

lemma germ (σ) (mx : x ∈ W) :
    sectionAt Y σ =ᶠ[𝓝 (t, x)] sectionAt X σ :=
  (e.eq σ).eventuallyEq_of_mem
    ((e.time.op.isOpen.prod e.gate.op.isOpen).mem_nhds ⟨e.date, mx⟩)

private lemma see_eq (σ) : EqOn (see Y t σ) (see X t σ) W :=
  fun x m => e.eq σ (show (t, x) ∈ _ from ⟨e.date, m⟩)

private lemma pos_good : Good b W (secZ i) (see Y t) :=
  ((e.good e.date).mono e.gate.sub e.zpos e.tall).congr e.see_eq

wvariable HarmonicTransfer.FarApart YardLaws

private lemma width (hz : secZ i ≤ Z) : Width b W Z :=
  have wax := e.wax.trans (e.tall.trans hz)
  have h := e.named.width wax
  ⟨h.tall, e.gate.sub.trans h.sub, e.gate.op,
    fun _ m _ hd => e.gate.soft m (soft_row wax (step_row hd))⟩

section
wvariable Optics

private lemma lens : Eyepiece b W (secZ i) :=
  Optics.lens e.named.ticket (e.width le_rfl)

end

wvariable ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

theorem cheap {d} (bk : Buckled v d) (σ) (mx : x ∈ W) :
    Low (sectionAt Y σ) t x d (secZ i) :=
  (e.low_price σ bk e.tall e.date (e.gate.sub mx)).congr (e.germ σ mx)

theorem steady {d} (bk : Buckled v d) (σ τ) (mx : x ∈ W) :
    Stable W (sectionAt Y σ) (sectionAt Y τ) t x d (secZ i) :=
  Stable.congr (fun _ my => e.stable σ bk e.tall τ e.date (e.gate.sub mx) _ (e.gate.sub my))
    (e.germ σ mx) (fun _ => e.germ τ)

theorem near {S d} (bk : Buckled v d) (σ) (mx : x ∈ W)
    (f : EqOn S v.S (v.leg.J ×ˢ W)) : Near (sectionAt Y σ) S t x d :=
  (e.toCompanion.near σ bk e.date (e.gate.sub mx)).congr (e.germ σ mx)
    (f.eventuallyEq_of_mem ((e.time.op.isOpen.prod e.gate.op.isOpen).mem_nhds ⟨e.date, mx⟩))

wvariable Optics

theorem join {v' X'} (e' : Escort b i Y t V v' X')
    (gap : W ≠ V → ∀ σ, ∀ x ∈ W, ∀ y ∈ V,
      (rate 310)⁻¹ ≤ ‖see Y t σ x - see Y t σ y‖) :
    Tack b (W ∪ V) i (sectionAt Y) t := by
  refine ⟨glue e.lens e'.lens e.pos_good e'.pos_good,
    fun {Z} hz extra => Or.inl ?_⟩
  intro x mx
  obtain ⟨U, u, X, c, m, sub, sep⟩ :
      ∃ U u X, Escort b i Y t U u X ∧ x ∈ U ∧ U ⊆ W ∪ V ∧
      (∀ σ, ∀ y ∈ W ∪ V, y ∉ U → (rate 310)⁻¹ ≤ ‖see Y t σ x - see Y t σ y‖) := by
    rcases mx with m | m
    · refine ⟨_, _, _, e, m, subset_union_left, fun σ y my n => ?_⟩
      have vy := my.resolve_left n
      exact gap (fun eq => n (eq ▸ vy)) σ x m y vy
    · refine ⟨_, _, _, e', m, subset_union_right, fun σ y my n => ?_⟩
      rw [norm_sub_rev]
      have wy := my.resolve_right n
      exact gap (fun eq => n (eq ▸ wy)) σ y wy x m
  have up := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.pos.le c.base 3)
    (show 0 ≤ rate 490 by positivity)
  refine ⟨U, u.R, see X t, m, sub, (c.width hz).move, c.see_eq,
    c.rose c.date (c.tall.trans hz) (fun _ => up.trans extra), sep,
    fun j σ τ _ => ?_⟩
  change ‖see Y t σ x - see Y t τ x‖ ≤ _
  rw [c.see_eq σ m, c.see_eq τ m]
  exact c.angles c.date j σ τ (c.gate.sub m)

theorem tack : Tack b W i (sectionAt Y) t := by
  simpa only [union_self] using join e e (fun n => (n rfl).elim)

end Escort

end Escorts

section Threads

/-!
## Passive price of following a thread

Material frame normalization stays at the split depth, the same for
the start of the crossing as for the paired receipt. Cost through
a narrower horizontal width with exponent .091: in physical units
the variations of the input to the thread then have exponent
≤ −.091 − .5 plus small slack; they fit the thread/gate widths in
spite of the .5900… deformation costs.

Here the local calculation. No support or matching issues.

-/

open Metric

variable [Scale]

/-- Input to a warp or ball. -/
def reeve (Y : Path) (a : 𝓡) : Path := fun q => Y (a, q.2)

/-- Spatial variation of a pose, via the normalized frame. -/
theorem feed {Y : Path} {a : 𝓡} {x : AsymptoticVector3} {d r A C : ℝ}
    {T : Set 𝓡} {P : Set AsymptoticVector3}
    (reg : RegularAt Y (a, x))
    (j : JetBound (T ×ˢ P) (normFrame Y d) (a, x) A)
    (zero : (0, 0) ∈ T ×ˢ P) (pd : 0 < d) (c : A * (r / d) ≤ C)
    (w : P ⊆ Geo.box d r)
    (t : 𝓡) :
    PositiveOrderJetBound (T ×ˢ P) (reeve Y a) (t, x) {v | ‖v‖ ≤ C} ∧
    JetBound (T ×ˢ P) (normFrame (reeve Y a) d) (t, x) A := by
  have snd := (PositiveOrderJetBound.id (x := (t, x)) zero .rfl).snd
  refine ⟨?_, j.comp (f := fun p : 𝓡 × AsymptoticVector3 => (a, p.2)) (x := (t, x))
    ((PositiveOrderJetBound.const a zero.1).prod snd)⟩
  have bj := j.comp ((PositiveOrderJetBound.const a zero.1).prod
    (PositiveOrderJetBound.id (x := x) zero.2 .rfl))
  suffices jx : CJetOffset P (MovingDomain.freeze Y a) x C from
    (jx.comp (f := Prod.snd) (x := (t, x)) snd).toMap
  have pc := mul_nonneg j.nonneg ((norm_nonneg _).trans (Geo.box_scaled pd (w zero.2)))
  refine JetBound.of_dirDerivWithin (reg.freeze.sub (.const _))
    (by rw [sub_self, norm_zero]; exact pc.trans c) ?_
  intro v hv
  refine ((bj.mulVec ((JetBound.const _).mono (Geo.box_scaled pd (w hv)))).mono c).congr ?_
  filter_upwards [reg.freeze.eventually] with y hy
  rw [hy.cdr.dirDerivWithin_sub (RegularAt.const _).cdr,
    dirDerivWithin_const, sub_zero, Matrix.mulVec_mulVec]
  change _ = (Geo.bar d (jacobianWithin univ (MovingDomain.freeze Y a) y) * _) *ᵥ _
  rw [Geo.bar_unscale, jacobianWithin_mulVec]

section
variable {z M : Path} {q : 𝓡 × AsymptoticVector3} {k : AsymptoticVector3 ≃ AsymptoticVector3} {A : ℝ}

/-- First warp, then follow the ball path. -/
def lead (k : AsymptoticVector3 ≃ AsymptoticVector3) (M z : Path) : Path := fun q => M (q.1, k (z q))

open scoped Topology

private lemma factor {d} (r : RegularAt z q) (w : Warp k A)
    (m : RegularAt M (q.1, k (z q))) :
    normFrame (lead k M z) d =ᶠ[𝓝 q]
      fun p => MovingDomain.frame M (p.1, k (z p)) *
        jacobianWithin univ k (z p) * normFrame z d p := by
  have kr x : RegularAt k x := w.reg.regAt Filter.univ_mem
  filter_upwards [r.eventually,
    ((kr _).comp r).along.diff.continuousAt.eventually m.eventually] with p rp mp
  have jk : MovingDomain.frame (k ∘ z) p = jacobianWithin univ k (z p) * MovingDomain.frame z p :=
    jacobianWithin_comp (f := MovingDomain.freeze z p.1) (kr _).diff rp.freeze.diff
  have eq : MovingDomain.frame (lead k M z) p = MovingDomain.frame M
    (p.1, k (z p)) * MovingDomain.frame (k ∘ z) p :=
    MovingDomain.frame_comp mp ((kr _).comp rp)
  unfold normFrame Geo.bar
  rw [eq, jk, ← mul_assoc, mul_assoc _ (MovingDomain.frame z p)]

end

open scoped MatRules

variable [p : Params]

/-- Maximum thread warp. -/
abbrev tilt := Real.exp (0.59001 * Cadence.delta)

/-- Dip vertical price. -/
abbrev headroom := Real.exp (2 * Cadence.delta)

/-- Direction cap used for the ball. -/
abbrev berth := closedBall (0 : 𝓡) spanT ×ˢ closedBall (0 : AsymptoticVector3) (neckL ^ 2)

/-- Physical variation width required at the input to the thread. -/
abbrev slack := tilt⁻¹ * neckL ^ 2

private abbrev dirs := levels paidX headroom

private lemma still_dirs : ((0, 0) : 𝓡 × AsymptoticVector3) ∈ dirs :=
  ⟨by simp; positivity, by simp; positivity, by simp; positivity⟩

variable [HarmonicTransfer.FarApart]

private lemma to_ball {z : Path} {q} {k : AsymptoticVector3 ≃ AsymptoticVector3} (w : Warp k tilt)
    (j : PositiveOrderJetBound dirs z q {v | ‖v‖ ≤ slack}) :
    PositiveOrderJetBound dirs (fun p => (p.1, k (z p))) q berth := by
  have small : CJetOffset {v | ‖v‖ ≤ slack} k (z q) (neckL ^ 2) :=
    (w.offset _).narrow (by tfast) (by tfast) (by tfast)
  exact ((PositiveOrderJetBound.id (x := q) still_dirs .rfl).fst.mono
    (fun _ h => mem_closedBall_zero_iff.mpr (le_trans h (by tfast)))).prod
      ((small.comp j).toMap.mono (fun _ h => mem_closedBall_zero_iff.mpr h))

/-- Fee overhead *per direction* (includes initial reset frame and
final ball velocity map's placement frame). -/
private abbrev load := Real.exp (0.00001 * Cadence.delta)

omit [Scale] in
private lemma fee {L} (l : L ∈ Icc 1 tilt) :
    L * load ∈ Icc 1 paidOne :=
  ⟨by trop [l.1], by trop [l.2]⟩

private lemma splice {z M : Path} {t x} {k : AsymptoticVector3 ≃ AsymptoticVector3}
    (w : Warp k tilt)
    (j : PositiveOrderJetBound dirs z (t, x) {v | ‖v‖ ≤ slack})
    (n : JetBound dirs (normFrame z splitDepth) (t, x) low)
    (b : ‖(normFrame z splitDepth (t, x))⁻¹‖ ≤ low)
    (m : JetBound berth M (t, k (z (t, x))) 1)
    (det : ‖(MovingDomain.frame M (t, k (z (t, x)))).det‖ = 1) :
    Paired (lead k M z) t x splitDepth headroom := by
  obtain ⟨L, l, R, r, product, pair, _⟩ := w.rates (z (t, x))
  have f := factor (d := splitDepth) j.reg w m.reg
  have u := to_ball w j
  have last : JetBound berth (MovingDomain.frame M) (t, k (z (t, x))) (1 / (neckL ^ 2)) :=
    m.jacobianWithin_slice (by tfast) fun _ h =>
      ⟨mem_closedBall_self (by tfast), mem_closedBall_zero_iff.mpr h⟩
  refine ⟨_, fee l, _, fee r, ?_, ?_, ?_, ?_⟩
  · rw [mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_right product (by positivity)).trans (by trop [])
  · exact m.comp (x := (t, x)) (f := fun p => (p.1, k (z p))) u
  · have first := last.comp (x := (t, x)) (f := fun p => (p.1, k (z p))) u
    have le : slack ≤ L⁻¹ := by trop [l.1, l.2]
    have mid := pair.forward.comp
      (j.mono fun _ h => le_trans (show _ ≤ _ from h) le)
    exact (((first.matMul mid).matMul n).mono (by trop [l.1])).congr f
  · rw [f.eq_of_nhds, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    trop [det, last.norm, b, (w.rear pair).norm, r.1]

private lemma restrict_dirs (Z) : levels paidX Z ⊆ levels secX Z :=
  prod_mono .rfl (fun _ m => ⟨m.1.trans (by tfast), m.2⟩)

/-- Paired fee entering through a low-cost placement, frozen at `a`. -/
theorem through_thread {Y M : Path} {a t x} {k : AsymptoticVector3 ≃ AsymptoticVector3}
    (w : Warp k tilt) (h : Low Y a x splitDepth headroom)
    (m : JetBound berth M (t, k (Y (a, x))) 1)
    (det : ‖(MovingDomain.frame M (t, k (Y (a, x)))).det‖ = 1) :
    Paired (lead k M (reeve Y a)) t x splitDepth headroom := by
  have reach : window paidX⁻¹ headroom⁻¹ ⊆ Geo.box splitDepth paidX⁻¹ := by
    intro v hv
    refine ⟨?_, hv.2.trans (by tfast)⟩
    rw [norm_asymptoticVector3]
    exact max_le hv.1 (hv.2.trans (by tfast))
  obtain ⟨j, n⟩ := feed (C := slack) (r := paidX⁻¹) h.jet.reg
    (h.frame.mono_set (restrict_dirs _)) still_dirs (by tfast) (by tfast) reach t
  exact splice w j n h.inv m det

theorem cheap_pair {Y : Path} {t x d Z} (h : Low Y t x d Z) : Paired Y t x d Z :=
  have s := restrict_dirs Z
  have l : low ∈ Icc 1 paidOne := ⟨by tfast, by tfast⟩
  ⟨low, l, low, l, by tfast, h.jet.mono_set s, h.frame.mono_set s, h.inv⟩

end Threads

section Flat

/-!
## Resetting the course

Run the panel with the solver's slip in labels; due to the slip
tolerances this gives a companion. Show how a companion earns the
geometry receipts of a flat leg.

-/

variable [Scale] [p : Params]

wvariable LaunchLabels.Address HarmonicTransfer.FarApart
  YardLaws ReferenceMotion.Plate.OnScreen LaunchLabels.AddressOK

variable {v : Voyage} {t : 𝓡} {R : ℝ}

theorem Smooth.drift (h : Smooth v) (g : Prices R v.Z) (r : v.R ≤ R)
    (ht : t ∈ v.leg.J) {x a} (hx : x ∈ workspace) (ha : a ∈ reach R) :
    ‖v.S (t, x + a) - v.S (t, x)‖ ≤ rate 494 / (R * v.R) :=
  have vr := h.pos
  have rp := g.pos
  h.lip ht hx ⟨by positivity, (g.soft ha).val, ha.1.trans (by trop [rp, vr]),
    ha.2.trans (by trop [r, vr])⟩

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {b : Banner I J}
variable {Y w : Scroll I}

wvariable Optics

section
wvariable Day Act GridOK

/-- Move a companion by a funded slip. The depth in the companion
may be shallower than in the slip; used for the dipping extension. -/
theorem Companion.flex (c : Companion b v Y)
    (g : Prices R v.Z) (r : v.R ≤ R)
    (fund : rate 494 / (R * v.R) ≤ error v)
    (hw : Funded spanT v.leg (stage I) (Stowed b v.Z R) w) :
    Companion b v (shift Y w) :=
  c.slipped g hw (fun _ ht σ => (slip c.named g (hw.spent ht) σ).1.injOn)
    (fun _ ht _ hx _ ha => (c.drift g r ht hx ha).trans fund)

/-- Resetting placement. -/
theorem reset (n : Named b) (h : Afloat v) (hw : Carried b v w) :
    Companion b v (reroute v w) :=
  (companion_panel n (seaworthy h)).flex h.toPrices le_rfl
    (by unfold error gear; trop [h.slim, h.deep]) hw

end

theorem reset_plot (n : Named b) {w : 𝓡 → Scroll I} (h : Afloat v)
    (hw : ∀ z, ‖z‖ < 1 → Carried b v (w z))
    (plot : Sig.Plot (v.leg.J ×ˢ stage I) w) :
    Sig.Plot (v.leg.J ×ˢ stage I) (fun z => reroute v (w z)) := by
  rintro ⟨t, σ, x⟩ m
  have c := companion_panel n (seaworthy h)
  have s := (c.section_tame σ).right (mem_of_mem_nhds c.region.nhds) m.1
  exact disc_shift h.zpos (fun _ _ => s) (fun _ _ => Disc.const _)
    (plot _ m)
    (fun z hz => h.reach_line (((hw z hz).spent m.1).bound _ m.2)) m.2.2

wvariable Day Act Encore Hall Interlude ArcOK GridOK

theorem Companion.course (c : Companion b v Y) : OnCourse b v Y := by
  have pass {i t} (h : Calm v i t) : Escort b i Y t front v Y :=
    ⟨c, h.date, h.tall, h.base, active_gate, fun _ _ _ => rfl⟩
  exact {
    reg := c.tame.reg
    size := fun _ m => c.tame.bound m
    wear := fun h σ τ => {
      active := fun m => c.low_price σ (h.clock _) h.tall h.date m.1
      shift := fun m y n => c.stable σ (h.clock _) h.tall τ h.date m.1 y n.1
      flat := fun _ _ hx => c.low_price σ (h.clock _) h.tall h.date hx
      warp := fun hx => cheap_pair (c.low_price σ (h.clock _) h.tall h.date hx) }
    near := fun h σ _ hx u => c.near σ (h.clock u) h.date hx
    tack := fun h => (pass h).tack }

end Flat

end Helm
end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
