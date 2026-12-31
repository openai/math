module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Seat
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Film
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Boat
public import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.PotentialTheory.BiotSavart.RepresentativeComparison
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Ascending to Col; exact projection and approximate agreement

This file connects the real booking to the ascent argument. Assume
a whole sequence, with fare meaningful in Col, and geometric
realization of a scene and placement (see `Carrier`).

* `Carrier.play`: use the jointly smooth packet film to make a
  regular label momentum in Col. It can also be read via a real proxy
  packet slice-by-slice (see `StillFrame`); forget the film once we
  have that. In particular, the raw inputs at offset zero read
  correctly within price; support is correct in Col (`Player.boat`).
* Its Col emission (projected slice density pulled along the
  placement) can **also** be read from those same proxy packets.
  Moreover, for offset zero we can read it within price using the
  raw physical densities. This uses stability for Leray projection
  through ascent (Kernel.Col.Match).
* We now invoke real-side packet regeneration of the emission from a
  proxy. Thus we also have real packets representing that Col emission.

See Film.lean for mollification and the slice-by-slice proxy trick.
It means that for emission match/regeneration here we work directly
with honest packets in the real inputs, even though our construction
of the Col momentum passed through smoothing.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Cargo
open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastNormed FastVector FastPacket FastCol Matrix Matrix.Norms.Elementwise

/-! ## Reading size across the asymptotic field -/

section

variable [Scale]

/-- Size of a real bill, in the asymptotic norm. -/
def Tab (U : RepresentativeSequence ℝ) (C : ℝ) := ∃ u : 𝓡, Represents U u ∧ ‖u‖ = C

namespace Tab
variable {U V : RepresentativeSequence ℝ} {C D : ℝ}

lemma npow (a) : Tab (scalePower a) (Real.exp a) :=
  ⟨_, represents_cpowN a, norm_cpowN a⟩

lemma a [Params] (q) : Tab (fun i => (bills i).a q) (fee q) :=
  npow _

lemma one : Tab (fun _ => 1) 1 :=
  ⟨_, .one, norm_one⟩

lemma zero : Tab (fun _ => 0) 0 :=
  ⟨_, .zero, norm_zero⟩

lemma congr (h : Tab U C) (e : Ev i, U i = V i) : Tab V C :=
  let ⟨_, r, n⟩ := h; ⟨_, r.congr e, n⟩

lemma mul (h : Tab U C) (g : Tab V D) : Tab (fun i => U i * V i) (C * D) := by
  obtain ⟨_, r, rfl⟩ := h
  obtain ⟨_, s, rfl⟩ := g
  exact ⟨_, r.mul s, norm_mul ..⟩

lemma nonneg (h : Tab U C) : 0 ≤ C := let ⟨_, _, e⟩ := h; e ▸ norm_nonneg _

lemma poly (h : Tab U C) : PolyGrowth U :=
  let ⟨_, r, _⟩ := h; r.poly

lemma inv (h : Tab U C) (n : 0 < C) : Tab (fun i => (U i)⁻¹) C⁻¹ := by
  obtain ⟨_, r, rfl⟩ := h
  exact ⟨_, r.inv (norm_pos_iff.mp n), norm_inv _⟩

lemma scale (h : Tab U C) {c : ℝ} (n : c ≠ 0) : Tab (fun i => c * U i) C := by
  simpa using (Tab.mul ⟨_, represents_fixed _, norm_fixed n⟩ h)

lemma pow (h : Tab U C) (n : ℕ) : Tab (fun i => U i ^ n) (C ^ n) := by
  obtain ⟨_, r, rfl⟩ := h
  exact ⟨_, r.pow n, norm_pow ..⟩

lemma a_rpow [p : Params] (q) (r : ℝ) :
    Tab (fun i => (bills i).a q ^ r) (fee q ^ r) := by
  rw [fee, ← Real.exp_mul]
  refine (npow _).congr (holds_of_all fun i => ?_)
  change scalePower _ _ = scalePower (p.B _) _ ^ _
  rw [scalePower, scalePower, Real.rpow_mul (Scale.pos _).le]

lemma le_abs (h : Tab U C) (j : Tab V D) (e : Ev i, ‖U i‖ ≤ ‖V i‖) : C ≤ D := by
  obtain ⟨_, r, rfl⟩ := h
  obtain ⟨_, s, rfl⟩ := j
  exact r.norm_le_norm_of_ev s e

lemma lt_abs (h : Tab U C) (j : Tab V D) (g : C < D) : Ev i, ‖U i‖ < ‖V i‖ :=
  by_contra fun n => g.not_ge (j.le_abs h ((holds_not.mpr n).mono fun _ => le_of_not_gt))

lemma le (h : Tab U C) (j : Tab V D) (e : Ev i, ‖U i‖ ≤ V i) : C ≤ D :=
  h.le_abs j (e.mono fun _ k => k.trans (le_abs_self _))

variable {z : RepresentativeSequence R3} {x : AsymptoticVector3}

lemma norm_vec (h : VRep z x) : Tab (fun i => ‖z i‖) ‖x‖ := by
  exact ⟨_, h.rep.cmag, (norm_cmag _).trans (LinearIsometryEquiv.norm_map _ _)⟩

lemma bounds (j : Tab U C) (h : VRep z x) (b : Ev i, ‖z i‖ ≤ U i) : ‖x‖ ≤ C :=
  (norm_vec h).le j (by simpa only [norm_norm])

lemma lift_vec (h : Tab U C) (b : Ev i, ‖z i‖ ≤ U i) : ∃ x, VRep z x :=
  VRep.of_poly (h.poly.mono (b.mono fun _ k => k.trans (le_abs_self _)))

end Tab

variable [p : Params] {q : ℚ}

lemma poly_le_x {E : Type} [SeminormedAddCommGroup E]
    {U : RepresentativeSequence E} (h : PolyGrowth U) (hq : 0 < q) :
    Ev i, ‖U i‖ ≤ (bills i).x q := by
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp h
  filter_upwards [ha, polynomial_le_x hq a] with i h k using h.trans k

lemma x_same {X Y : RepresentativeSequence R3} {x} (h : VRep X x) (hq : 0 < q)
    (e : Ev i, ‖X i - Y i‖ ≤ ((bills i).x q)⁻¹) : VRep Y x := by
  refine h.congr_rapid (rapid_iff_le_scalePower.mpr fun a => ?_)
  filter_upwards [e, polynomial_le_x hq (-a)] with i ei j
  rw [Pi.sub_apply, norm_sub_rev]
  exact ei.trans ((inv_anti₀ (scalePower_pos ..) j).trans_eq
    (by rw [scalePower_neg, Pi.inv_apply, inv_inv]))

end

/-! ## Replaying cargo on the asymptotic deck -/

variable [param : Params] [Scale] {s : Scene} {c : Cameras} {f : RepresentativeSequence Staff}
variable {p : Placement} {d : RepresentativeSequence Draft} {ε : ℝ} {k : PacketField}
variable {T : RepresentativeSequence ℝ} {t : 𝓡} {X : RepresentativeSequence R3}
  {x : AsymptoticVector3} {B : RepresentativeSequence Ang} {β : Relay.Ang}

abbrev fares (d : RepresentativeSequence Draft) := fun i => (d i).fare
abbrev viewer (f : RepresentativeSequence Staff)
    (d : RepresentativeSequence Draft) := fun i => (d i).car (f i)
abbrev films (f : RepresentativeSequence Staff)
    (d : RepresentativeSequence Draft) := fun i => film (bills i) (f i) (d i)

/-- Single booking and packet regeneration. -/
structure Raw {p : CostBounds} (c : Camera p) (f : Staff) (d : Draft) : Prop
    extends Booking c f d where
  ready : p.Ready
  regen : Regenerates c f

/-- Booking sequence, placed. -/
structure Carrier (s : Scene) (c : Cameras) (f : RepresentativeSequence Staff)
    (d : RepresentativeSequence Draft) (p : Placement) (ε : ℝ) : Prop extends House s where
  seats : Seats s c f
  raw : Ev i, Raw (c i) (f i) (d i)
  rigging : Rig s p s.rough
  view : Mimics s f (viewer f d) p
  fare : Tab (fares d) ε
  money : 0 < ε

lemma printed : Ev i, Printing (bills i) ∧ Floats (bills i) := by
  have b (U : ℝ) : Ev i, U ≤ (bills i).V :=
    (scalePower_tendsto (param.B_pos 1000)).eventually (eventually_ge_atTop _)
  exact ((b _).and ((b _).and ((b _).and (b _)))).mono fun _ j => ⟨⟨j.1, j.2.1, j.2.2.1⟩, j.2.2.2⟩

namespace Carrier
variable (g : Carrier s c f d p ε)
include g

lemma frames :
    ∃ r a, ∀ n, Ev i, ∀ z, JetBoundAt n 2 (scalePower r i) (films f d i) z (scalePower a i) := by
  let V := fee 1000 ^ 103
  have v : 0 < V := pow_pos (Real.exp_pos _) _
  have t : Tab (fun i => press (bills i) (d i)) (ε * V⁻¹) := by
    unfold press
    simp only [div_eq_mul_inv]
    exact g.fare.mul (((Tab.a 1000).pow 103).inv v)
  obtain ⟨r, h⟩ : ∃ r, Real.exp r < ε * V⁻¹ :=
    ⟨_, (Real.lt_log_iff_exp_lt (mul_pos g.money (inv_pos.mpr v))).mp (sub_one_lt _)⟩
  refine ⟨r, param.B 1000 + param.B 1000, fun n => ?_⟩
  filter_upwards [g.raw, printed, (Tab.npow r).lt_abs t h] with i b pr e z
  have := b.ready
  have x : 0 ≤ press (bills i) (d i) := by unfold press; spend [b.funds]
  rw [Real.norm_of_nonneg x, Real.norm_of_nonneg (scalePower_pos ..).le] at e
  rw [scalePower_add_apply, ← sq]
  exact (b.press_jet pr.1 n z trivial).mono le_rfl le_rfl e.le

end Carrier

section VC
omit [Params]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {U : Set X}

lemma toCol {x : X → AsymptoticVector3} (h : Modest x U) :
    Modest (fun y => toVc.symm (x y)) U :=
  let ⟨C, _, p, j⟩ := h.size
  let L : AsymptoticVector3 →L[𝓡] Col R3 := toVc.symm.toLinearIsometry.toContinuousLinearMap
  ⟨h.reg.clm L, ‖L‖ * C, _, p, fun y hy => (j y hy).clm L⟩

lemma toVec {x : X → Col R3} (h : Mild x U) :
    Mild (fun y => toVc (x y)) U :=
  let ⟨C, _, p, j⟩ := h.size
  let L : Col R3 →L[𝓡] AsymptoticVector3 := toVc.toLinearIsometry.toContinuousLinearMap
  ⟨h.reg.clm L, ‖L‖ * C, _, p, fun y hy => (j y hy).clm L⟩

end VC

/-- Descended film momentum; introduce the phase offset. -/
lemma Carrier.reel (g : Carrier s c f d p ε) :
    ∃ k : PacketField, Mild k (floorplan s univ) ∧
      ∀ ⦃T t X x B β⦄, Represents T t → VRep X x → Represents B β →
        VRep (fun i => films f d i (T i, X i, B i)) (k (t, x, s.g.phase x + β)) := by
  obtain ⟨r, a, j⟩ := g.frames
  obtain ⟨m, w, n⟩ := jetNorm_descend (𝓡 × Col R3 × Relay.Ang) (Col R3) j
  let u : Pt → 𝓡 × Col R3 × Relay.Ang :=
    fun z => (z.1, toVc.symm z.2.1, z.2.2 - s.g.phase z.2.1)
  refine ⟨fun z => toVc (m (u z)), ?_, ?_⟩
  · have l : Mild m univ := ⟨w.regOn, _, _, Real.exp_pos r, fun x _ => n x⟩
    have v := Modest.id (U := floorplan s univ)
    have e := v.snd.fst
    exact toVec (l.comp (v.fst.prod ((toCol e).prod (v.snd.snd.sub
        (g.phase_mild.modest.comp e (fun _ hz => hz.2.1)))))
      (fun _ _ => trivial))
  · intro T t X x B β ht hx hb
    simp only [u, add_sub_cancel_left]
    exact (w.repOn trivial (ht.prod (hx.rep.prod hb))).vc

namespace Carrier
variable (g : Carrier s c f d p ε)
include g

lemma span (w : Within f T t) : t ∈ s.rough.span :=
  ⟨g.seats.a.le w.1 (w.2.mono fun _ h => h.1), w.1.le g.seats.b (w.2.mono fun _ h => h.2)⟩

lemma first : Within f (fun i => (f i).a) s.enter :=
  ⟨g.seats.a, g.raw.mono fun _ b => ⟨le_rfl, b.woven.duration.le⟩⟩

lemma within (h : t ∈ s.rough.span) : ∃ T, Within f T t := by
  refine ⟨fun i => clip (f i).a (f i).b (reprSeq t i), ?_,
    g.raw.mono fun _ b => clip_mem b.woven.duration.le _⟩
  have w := g.seats.a.max ((represents_reprSeq t).min g.seats.b)
  change t ∈ Icc s.enter s.g.stop at h
  rwa [min_eq_left h.2, max_eq_right h.1] at w

end Carrier

/-- Proxy exposed at one time. -/
structure StillFrame (s : Scene) (c : Cameras) (d : RepresentativeSequence Draft)
    (T : RepresentativeSequence ℝ) (t : 𝓡) (k : PacketField)
      (U : RepresentativeSequence Cargo.Field) : Prop where
  snapshot : Ev i, Proxy (c i) (d i) (U i) ∧
      ∀ x, ‖U i (T i) (x, 0) - (d i).k (T i) (x, 0)‖ ≤ (bills i).S * fares d i
  traces : ∀ ⦃X x B β⦄, VRep X x → Represents B β →
    VRep (fun i => U i (T i) (X i, B i)) (k (t, x, s.g.phase x + β))

/-- Booking sequence, placed, and momentum with snapshot representatives. -/
structure Player (s : Scene) (c : Cameras)
    (f : RepresentativeSequence Staff) (d : RepresentativeSequence Draft)
    (p : Placement) (ε : ℝ) (k : PacketField) : Prop extends Carrier s c f d p ε where
  mild : Mild k (floorplan s univ)
  frame : ∀ ⦃T t⦄, Within f T t → ∃ U, StillFrame s c d T t k U

lemma Carrier.play [ImpulseTheory] (g : Carrier s c f d p ε) :
    ∃ k, Player s c f d p ε k := by
  obtain ⟨k, m, h⟩ := g.reel
  refine ⟨k, g, m, fun T t w => ?_⟩
  obtain ⟨U, v⟩ := holds_exists.mp (((g.raw.and printed).and w.2).mono fun i b =>
    letI := b.1.1.ready
    b.1.1.proxy_slice b.1.2.1 b.1.2.2 b.2)
  refine ⟨U, v.mono (fun _ a => ⟨a.1, a.2.1⟩), ?_⟩
  intro X x B β hx hb
  refine x_same (h w.1 hx hb) (show (0 : ℚ) < 1 by norm_num) ?_
  filter_upwards [v, poly_le_x (hx.rep.prod hb).poly
    (show (0 : ℚ) < 1 by norm_num)] with i j l
  exact j.2.2 _ l

section
omit [Params]
variable {Y : RepresentativeSequence R3} {C : ℝ}

lemma Tab.near {U} (h : Tab U C) (r : VRep Y x) (b : Ev i, ‖X i - Y i‖ ≤ U i) :
    VNear X x C := by
  obtain ⟨z, j⟩ := h.lift_vec (z := X - Y) b
  exact ⟨z + x, by simpa using j.add r, by rw [add_sub_cancel_right]; exact h.bounds j b⟩

end

lemma StillFrame.traces_zero {U} (u : StillFrame s c d T t k U) (r : VRep X x) :
    VRep (fun i => U i (T i) (X i, 0)) (k (t, x, s.g.phase x)) := by
  simpa only [add_zero] using u.traces r Represents.zero

namespace Player
variable (g : Player s c f d p ε k)
include g

lemma line (w : Within f T t) (r : VRep X x) :
    VNear (fun i => (d i).k (T i) (X i, 0)) (k (t, x, s.g.phase x)) (fee 700 * ε) := by
  obtain ⟨_, u⟩ := g.frame w
  exact ((Tab.a 700).mul g.fare).near (u.traces_zero r)
    (u.snapshot.mono fun _ a => (norm_sub_rev ..).trans_le (a.2 _))

lemma boat : Boat s p s.rough k := by
  refine g.rigging.from_span (b := 0) g.rough
    (g.mild.mono (fun _ hz => ⟨trivial, hz.2⟩)) ?_
  intro t ht x hx θ
  obtain ⟨_, w⟩ := g.within ht
  obtain ⟨U, u⟩ := g.frame w
  obtain ⟨X, r⟩ := VRep.exists_rep x
  have h := u.traces r (represents_reprSeq (θ - s.g.phase x))
  rw [add_sub_cancel] at h
  refine h.eq (VRep.zero.congr ?_)
  have n : Ev i, X i ∉ cabins (c i) 200 := holds_not.mpr fun a =>
    let ⟨_, j, v⟩ := g.seats.active X a; hx.2 (v.eq r ▸ j)
  filter_upwards [g.raw, u.snapshot, n] with i a j nx using
    ((j.1.lives _).mono (a.ok.cabins_mono (by norm_num)) _ nx _).symm

end Player

/-! ## Reading the compact density and its emission -/

/-- Representative positions. -/
abbrev tracks (f : RepresentativeSequence Staff) (d : RepresentativeSequence Draft) (T :
    RepresentativeSequence ℝ) (B : RepresentativeSequence Ang) (X : RepresentativeSequence R3) :=
  fun i => (viewer f d i).y (T i) (X i, B i)

abbrev evals (m : RepresentativeSequence Fiber) (X : RepresentativeSequence R3) := fun i => m i (X i)

/-- Exposure of a compact density via the snapshot. -/
structure Relief (s : Scene) (c : Cameras)
    (f : RepresentativeSequence Staff) (d : RepresentativeSequence Draft)
    (T : RepresentativeSequence ℝ) (t : 𝓡) (k : PacketField)
      (B : RepresentativeSequence Ang) (β : Relay.Ang)
    (m : RepresentativeSequence Fiber) (C : ℝ) : Prop where
  within : Within f T t
  rep : Represents B β
  beads : ∃ U W, StillFrame s c d T t k U ∧ Tab W C ∧
    (Ev i, Bead (c i) (viewer f d i) (U i) (T i) (B i) (m i) (W i))

namespace Relief

variable {m : RepresentativeSequence Fiber} {C : ℝ}
  {Y : RepresentativeSequence R3} {y : AsymptoticVector3}
variable (h : Relief s c f d T t k B β m C)
include h

lemma rapid (hx : VRep X x) (hy : VRep Y x) : Rapid (evals m X - evals m Y) := by
  obtain ⟨_, _, _, _, b⟩ := h.beads
  refine (hx.rapid_sub hy).mul_bound ((Tab.a 1000).pow 50).poly ?_
  filter_upwards [b] with i bi
  rw [mul_comm]
  refine (lipschitzWith_of_nnnorm_fderiv_le (bi.smooth.differentiable (by simp))
    (C := ⟨‖(bills i).V ^ 50‖, norm_nonneg _⟩) ?_).norm_sub_le _ _
  exact fun z => (bi.deriv z).trans (le_abs_self _)

variable (g : Player s c f d p ε k)
include g

lemma label (hx : x ∈ s.g.W) (r : VRep X x) :
    VNear (evals m (tracks f d T B X))
      (Cargo.slice s p k t β (cutAt s t β p.Y x)) C := by
  have a := g.rigging.float (g.span h.within)
  rw [a.at_slice k β hx]
  obtain ⟨U, W, j, w, b⟩ := h.beads
  obtain ⟨_, F, _⟩ := g.view h.within r hx h.rep
  have F' := (F.inverse (a.unit hx _).ne_zero).transp
  exact w.near (F'.apply (j.traces r h.rep))
    ((b.and (g.seats.workspace r hx)).mono fun _ v => v.1.fits _ v.2)

/-- Compare densities in physical space; compact exposure allows reducing to labels. -/
lemma mass (r : VRep Y y) : VNear (evals m Y) (Cargo.slice s p k t β y) C := by
  have a := g.boat.still (g.span h.within)
  by_cases n : y ∈ cutAt s t β p.Y '' s.active
  · obtain ⟨x, hx, rfl⟩ := n
    obtain ⟨X, j⟩ := VRep.exists_rep x
    have hx' := g.inner hx
    obtain ⟨_, u, w⟩ := h.label g hx' j
    have rapid := h.rapid r (g.view h.within j hx' h.rep).1
    exact ⟨_, u.congr_rapid rapid, w⟩
  rw [show Cargo.slice s p k t β y = 0 from by_contra fun e => n (a.support e)]
  obtain ⟨_, _, _, z, b⟩ := h.beads
  refine (VRep.zero.congr ?_).vNear z.nonneg
  by_contra j
  obtain ⟨X, v⟩ := holds_exists.mp ((b.and (holds_not.mpr j)).mono fun _ i =>
    i.1.compact (Ne.symm i.2))
  obtain ⟨x, hx, r'⟩ := g.seats.active X (v.mono fun _ => And.left)
  have r'' := (g.view h.within r' (g.inner hx) h.rep).1
  exact n ⟨x, hx, (VRep.congr (y := Y) r'' (v.mono fun _ => And.right)).eq r⟩

/-- Compare projected velocities. -/
lemma vel [ImpulseTheory] (r : VRep X x) (hx : x ∈ s.g.W) :
    VNear (fun i => pn (m i) (tracks f d T B X i)) (cutAt s t β (selfVel s p k) x) C := by
  rw [cutAt_selfVel]
  have a := g.boat.still (g.span h.within)
  obtain ⟨_, _, _, _, b⟩ := h.beads
  refine NearlyInternal.Conv.cLeray_match (a.slice_regular β) (a.bounded β) (fun u => h.mass g u)
    ⟨param.B 879, ?_⟩ (b.mono fun _ j => j.smooth) ?_ (g.view h.within r hx h.rep).1
  · filter_upwards [b, g.raw] with i bi o y hy
    have := o.ready
    exact mem_closedBall_zero_iff.mpr (bi.supported o.ok o.panel hy)
  · refine ⟨param.B 1000 * (↑(51 : ℕ)), ?_⟩
    rw [scalePower_mul_natCast]
    filter_upwards [b, g.raw] with i bi o
    have := o.ready
    exact bi.curl_bound

end Relief

section
variable {u : CostBounds} [u.Ready] {c : Camera u} {f : Staff} {d : Draft}

omit [Scale] [Params] in
lemma Booking.rebind (g : Booking c f d) {l : Cargo.Field} {t} (ht : t ∈ f.period)
    (e : ∀ x, ‖l t (x, 0) - d.k t (x, 0)‖ ≤ u.S * d.fare) :
    Bead c (d.car f) l t 0 (d.m t) (u.a 879.1 * d.fare) := by
  have b := g.bead t ht
  refine ⟨b.smooth, b.norm, b.deriv, b.compact, fun x hx => ?_⟩

  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (b.fits x hx) le_rfl).trans ?_)
  rw [norm_sub_rev, unpack, unpack, ← map_sub]
  exact (add_le_add le_rfl (norm_transp_apply ..)).trans
    (by spend [e x, g.panel.trim.inv t (x, 0) (big g.ok hx), g.funds])

end

/-- Read placement of the proxy via actual density. -/
lemma Player.relief (g : Player s c f d p ε k) (w : Within f T t) :
    Relief s c f d T t k 0 0 (fun i => (d i).m (T i)) (fee 879.1 * ε) := by
  obtain ⟨_, j⟩ := g.frame w
  refine ⟨w, Represents.zero, _, _, j, (Tab.a 879.1).mul g.fare, ?_⟩
  filter_upwards [j.snapshot, w.2, g.raw] with i a h b
  have := b.ready
  exact b.rebind h a.2

lemma StillFrame.real_vel [ImpulseTheory] {U} (j : StillFrame s c d T t k U)
    (g : Player s c f d p ε k) (w : Within f T t)
    (r : VRep X x) (hx : x ∈ s.g.W) (e : Represents B β) :
    VRep (fun i => velocity (c i) (viewer f d i) (U i) (T i) (X i, B i))
      (cutAt s t β (selfVel s p k) x) := by
  let m := fun i => send (c i) (viewer f d i) (U i) (T i) (B i)
  have h : Relief s c f d T t k B β m 0 := by
    refine ⟨w, e, U, _, j, Tab.zero, ?_⟩
    filter_upwards [j.snapshot, g.raw] with i a b
    have := b.ready
    exact send_bead b.ok b.panel (a.1.pass b.ok)
      ((a.1.lives _).mono (b.ok.cabins_mono (by norm_num))) le_rfl
  refine (h.vel g r hx).zero.congr ?_
  filter_upwards [g.raw, g.seats.workspace r hx] with i b h
  exact (velocity_send b.panel (big b.ok h) _).symm

/-- Official packet at one time; no support requirement here. -/
def ImageAt (s : Scene) (c : Cameras) (d : RepresentativeSequence Draft)
    (T : RepresentativeSequence ℝ) (t : 𝓡) (k : PacketField)
      (U : RepresentativeSequence Cargo.Field) : Prop :=
  (Ev i, Pass (c i) (d i).q (U i) ∧ Zoned (U i (T i)) ((c i).A 200)) ∧
  ∀ ⦃X x B β⦄, VRep X x → x ∈ s.g.W → Represents B β →
    VRep (fun i => U i (T i) (X i, B i)) (cutAt s t β k x)

def Hologram (s : Scene) (c : Cameras)
    (f : RepresentativeSequence Staff) (d : RepresentativeSequence Draft)
    (k : PacketField) : Prop :=
  ∀ ⦃T t⦄, Within f T t → ∃ U, ImageAt s c d T t k U

lemma StillFrame.image {U} (j : StillFrame s c d T t k U)
    (g : Player s c f d p ε k) : ImageAt s c d T t k U := by
  refine ⟨?_, fun _ _ _ _ x _ => j.traces x⟩
  filter_upwards [j.snapshot, g.raw] with i a b
  have := b.ready
  exact ⟨a.1.pass b.ok,
    (a.1.zoned _).mono (b.ok.A.mono (by norm_num))⟩

lemma Player.script (g : Player s c f d p ε k) : Hologram s c f d k :=
  fun _ _ w => let ⟨_, j⟩ := g.frame w; ⟨_, j.image g⟩

/-- Invoke packet regeneration. -/
lemma Player.recording [ImpulseTheory] (g : Player s c f d p ε k) :
    Hologram s c f d (selfVel s p k) := by
  intro T t w
  obtain ⟨_, j⟩ := g.frame w
  obtain ⟨V, r⟩ := holds_exists.mp ((g.raw.and j.snapshot).mono fun _ a =>
    a.1.regen _ a.1.valid _ a.2.1)
  refine ⟨V, r.mono (fun _ a => ⟨a.1, a.2.1 _⟩), fun X x B β v hx e =>
    x_same (j.real_vel g w v hx e) (show (0 : ℚ) < 1 by decide) ?_⟩
  filter_upwards [r, g.seats.workspace v hx, w.2] with i a z ht
  rw [norm_sub_rev]
  exact a.2.2 _ ht _ z _

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
