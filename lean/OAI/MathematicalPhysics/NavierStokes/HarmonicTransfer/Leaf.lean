module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MicroInk
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransport.InitialPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BackAPI
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Reading one leaf

How to recover packet lanes with **exact** horizontal equations
on `Book.trusted`, at the microscopic fixed point.

The scratch loop emits masked discrepancies (see `Ink`).
At a fixed point:

* Horizontal release has solved exactly in each strip with
  area = base + **veiled** area correction, and
  reduced pressure = base + reduction of **veiled** pressure correction.
  These *trial fields* are packet-valued; we recover the equation for
  packets by injectivity of play for narrow strips.
* On trusted, replacing by actual corrections gives **local agreement**
  (height, pressure gradients). Thus we can read off the horizontal
  equations for actual height and pressure, as well as pressure-increment
  formula using actual height there.

For recovered lanes (`Post.Leaf`) with an attested program:

* Bed's protection margin dominates the grating. Thus the mass is
  *positive* at startup.
* We have a good back frame (for later stability
  and persistence of quantitative positivity).
* At startup, the interior potential and axial impulse of Bed work
  here too.

This finishes verifying the per-strip equations of `Book`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub, map_zero → c_zero

variable [Scale]

open Micro Book World

/-! ## Recovery as packets; locality -/

namespace Lane

/-- Slow envelopes at the narrow bandwidth (for play to be injective). -/
structure Slow (l : Lane) : Prop where
  u : TSlow .narrow l.u
  v : TSlow .narrow l.v
  w : TSlow .narrow l.w
  m : TSlow .narrow l.m

variable {l : Lane} {f : Qpkt}

theorem Slow.D (h : l.Slow) (hf : TSlow .narrow f) : TSlow .narrow (l.D f) :=
  ((hf.dt.add (h.u.mul hf.dz)).add (h.v.mul hf.da)).add (h.w.mul (hf.pd _))

private theorem slow_two : TSlow .narrow (2 : Qpkt) := by
  rw [← one_add_one_eq_two]
  exact TSlow.one.add TSlow.one

private theorem slow_pow (hf : TSlow .narrow f) (n : ℕ) : TSlow .narrow (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact TSlow.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private theorem slow_inverse (hf : TSlow .narrow f) (h : ‖f - 1‖ < 1) :
    TSlow .narrow (Ring.inverse f) := by
  rw [← (hasSum_inverse h).tsum_eq]
  exact TSlow.tsum (slow_pow (TSlow.one.sub hf))

private theorem Slow.rr (h : l.Slow) (hf : TSlow .narrow f) (sm : ‖2 * f - 1‖ < 1) :
    TSlow .narrow (l.rr f) := by
  have inv := slow_inverse (slow_two.mul hf) sm
  have d := h.D hf
  exact (((h.D d).mul inv).sub (slow_pow (d.mul inv) _)).sub (slow_pow h.v _)

theorem Slow.recover_j (h : l.Slow) : deckQ.recover (play l).j = l.j := by
  rw [← play_j]
  exact deckQ.recover_play (h.m.mul h.u)

theorem Slow.recover_g (h : l.Slow) (hf : TSlow .narrow f) (sm : ‖2 * f - 1‖ < 1) :
    deckQ.recover ((play l).g (playQ f)) = l.g f := by
  rw [← play_g _ (near_unit sm)]
  exact deckQ.recover_play (h.m.mul (h.rr hf sm)).neg

private theorem recover_zero (hf : TSlow .narrow f) (z : playQ f = 0) : f = 0 :=
  (deckQ.play_inj hf TSlow.zero).mp (by simpa only [c_zero])

variable {Y p : Qpkt}

private theorem Slow.equations (h : l.Slow) (hy : TSlow .narrow Y)
    (hp : TSlow .narrow p) (sm : ‖2 * Y - 1‖ < 1)
    (r : (play l).res (playQ Y) (playQ (gz p)) (playQ (da p)) = 0)
    (c : ∀ x ∈ physQ.dom, x.2 ∈ qBand.rims → (play l).w x = 0) :
    l.Equations Y p := by
  simp only [play_res _ _ (near_unit sm), Prod.mk_eq_zero] at r
  exact {
    axial := recover_zero (((h.D h.u).add hp.gz).add ((h.rr hy sm).mul hy.dz)) r.1
    angular := recover_zero
      (((h.D ((slow_two.mul hy).mul h.v)).add hp.da).add ((h.rr hy sm).mul hy.da)) r.2.1
    continuity := recover_zero
      (((h.m.dt.add (h.m.mul h.u).dz).add (h.m.mul h.v).da).add ((h.m.mul h.w).pd _)) r.2.2
    collar i x hx hc := by
      refine deckQ.apply_zero h.w hx (fun s _ z hz e => c z hz ?_) i
      have q : z.2 = x.2 + s • (0 : 𝓡) := congrArg Prod.snd e
      rw [q, smul_zero, add_zero]
      exact hc
  }

end Lane

theorem Packet.Agree.dq {s : Set StripCoord} {f g : Qpkt} (e : Agree s f g) (hs : IsOpen s) :
    Agree s (HarmonicTransfer.dq f) (HarmonicTransfer.dq g) :=
  e.pd hs (0, 1)

/-- Same velocity components (not necessarily density) on a set. -/
structure Lane.Same (s : Set StripCoord) (l r : Lane) : Prop where
  u : Agree s l.u r.u
  v : Agree s l.v r.v
  w : Agree s l.w r.w

namespace Lane.Same

variable {s : Set StripCoord} {l r : Lane} {f g : Qpkt}

theorem refl (l : Lane) : Same s l l :=
  ⟨.refl _ _, .refl _ _, .refl _ _⟩

theorem D (h : Same s l r) (hs : IsOpen s)
    (e : Agree s f g) : Agree s (l.D f) (r.D g) := by
  unfold Lane.D
  with_reducible
    exact (((e.dt hs).add (h.u.mul (e.dz hs))).add (h.v.mul e.da)).add (h.w.mul (e.dq hs))

theorem rr (h : Same s l r) (hs : IsOpen s) (e : Agree s f g)
    (sf : ‖2 * f - 1‖ < 1) (sg : ‖2 * g - 1‖ < 1) :
    Agree s (l.rr f) (r.rr g) := by
  have d := h.D hs e
  have inv := (e.mul_left 2).inverse (near_unit sf) (near_unit sg)
  unfold Lane.rr
  with_reducible
    exact (((h.D hs d).mul inv).sub ((d.mul inv).pow _)).sub (h.v.pow _)

end Lane.Same

-- Startup region (stage) and some recovery helpers.
private theorem early_agree {a f c} (ha : TSlow .narrow a) (ea : playQ a = f)
    (hc : TSlow .narrow c) (hs : TrigonometricField.Silent (f - playQ c)) :
    Agree {x | Early (Frame.t x)} a c :=
  have s := (silent_playQ_iff (ha.sub hc)).mp (by simpa only [c_sub, ea])
  fun i x hx he => sub_eq_zero.mp (s i x hx he)

private abbrev stage : Set StripCoord := trusted ∩ {x | Early (Frame.t x)}

private theorem initial_sub : initial ⊆ stage :=
  fun x hx => ⟨hx.1, show Early (Frame.t x) from hx.2.symm ▸ early_start⟩

private theorem open_stage : IsOpen stage :=
  isOpen_trusted.inter (isOpen_early.preimage Frame.t.continuous)

private theorem Micro.Print.agree {a f k c} (h : Print a f k)
    (hc : TSlow .narrow c) (hs : TrigonometricField.Silent (f - playQ c)) :
    Agree stage a c :=
  (early_agree h.slow h.play hc hs).mono Set.inter_subset_right

private theorem Micro.Print.agree_zero {a f k} (h : Print a f k)
    (hs : TrigonometricField.Silent f) : Agree stage a 0 :=
  h.agree TSlow.zero (by rwa [c_zero, sub_zero])

private theorem bed_W [AxisymmetricTransport] (b i) : (AxisymmetricTransport.lane b i).W
    (AxisymmetricTransport.Y b i) = AxisymmetricTransport.emission.W b i := by
  simp only [Lane.W, Lane.D, AxisymmetricTransport.lane_v,
    AxisymmetricTransport.lane_w, zero_mul, add_zero]
  rfl

private theorem lane_small : laneRadius ≤ Real.exp limit := by unfold limit; tfast

/-! ## Reading out the exact fields from the closed iteration -/

/-- Playback candidate for a single strip. -/
def Motion.leaf (r : Motion) : Lane :=
  ((deckQ.recover r.u, deckQ.recover r.v), deckQ.recover r.w, deckQ.recover r.m)

namespace Post

private theorem small_iff {y : Qpkt} (hy : TSlow .narrow y) :
    ‖2 * y - 1‖ < 1 ↔ ‖2 * playQ y - 1‖ < 1 := by
  simp only [← deckQ.norm_play ((Lane.slow_two.mul hy).sub TSlow.one),
    c_sub, Deck.play_mul, Lane.playQ_two, Deck.play_one]

variable [Challenge] [AxisymmetricTransport] [Vacuum]

def yTrial (post : Post) (b : Block) (i : Strip) (A : Qpkt) :=
  (post.scene dry).Ybase b i + veil A

def pTrial (post : Post) (b : Block) (i : Strip) (B : Qpkt) :=
  (post.scene dry).pbase b i + red (veil B)

variable [Birth] [SceneRule]

/-- Pointwise consequences of the closed iteration on one strip.
`A B` are the ink values; `Y p` actual height, pressure (raw). -/
structure Leaf (post : Post) (b : Block) (i : Strip)
    (r : Motion) (A B Y p : Qpkt) : Prop where
  ok : post.Okay (track b i)
  weld : post.Weld b i dry r
  area : Small b i A
  pressure : Small b i B
  fix_Y : (post.scratch dry).Y = playQ (veil A)
  fix_p : (post.scratch dry).p = playQ (veil B)
  Y_eq : Y = (post.scene dry).Ybase b i + A
  p_eq : red p = (post.scene dry).pbase b i + red B
  dq_Y : dq Y = ((eta : 𝓒) * i.sgn) • r.leaf.m
  dq_p : dq p = ((eta : 𝓒) * i.sgn) • deckQ.recover (r.g (post.Y b i dry))

namespace Leaf

variable {post : Post} {b : Block} {i : Strip} {r : Motion} {A B Y p : Qpkt}
  (h : post.Leaf b i r A B Y p)

include h

private theorem playTrial : playQ (post.yTrial b i A) = post.Y b i dry := by
  simp only [yTrial, Post.Y, c_add, h.fix_Y]

private theorem play_gz : playQ (gz (post.pTrial b i B)) = post.pz b i dry := by
  simp only [pTrial, c_add, gz_red, playQ_dz, pz, h.fix_p]

private theorem play_da : playQ (da (post.pTrial b i B)) = post.pa b i dry := by
  simp only [pTrial, c_add, da_red, pa, h.fix_p, playQ_da (veil B)]
  rfl

section

theorem u : Print r.leaf.u r.u laneRadius := h.weld.u.print_recover
theorem v : Print r.leaf.v r.v laneRadius := h.weld.v.print_recover
theorem w : Print r.leaf.w r.w laneRadius := h.weld.w_fit.print_recover
theorem m : Print r.leaf.m r.m laneRadius := h.weld.m.print_recover

theorem slow : r.leaf.Slow :=
  ⟨h.u.slow, h.v.slow, h.w.slow, h.m.slow⟩

theorem play : Lane.play r.leaf = r :=
  Prod.ext (Prod.ext h.u.play h.v.play) (Prod.ext h.w.play h.m.play)

theorem real : star r.leaf = r.leaf :=
  Prod.ext (Prod.ext h.u.real h.v.real) (Prod.ext h.w.real h.m.real)

theorem recover_j : deckQ.recover r.j = r.leaf.j :=
  (congrArg (fun l : Motion => deckQ.recover l.j) h.play.symm).trans h.slow.recover_j

private theorem y_agree : Agree trusted Y (post.yTrial b i A) :=
  (Agree.of_eq h.Y_eq).trans ((Agree.refl _ _).add
    (h.area.fit.veil_agree h.area.slow).symm)

private theorem z_agree : Agree trusted (dz p) (gz (post.pTrial b i B)) := by
  simp only [← gz_red p, h.p_eq, pTrial, c_add, gz_red B, gz_red (veil B)]
  exact (Agree.refl _ _).add ((h.pressure.fit.veil_agree h.pressure.slow).symm.dz isOpen_trusted)

private theorem a_agree : Agree trusted (da p) (da (post.pTrial b i B)) := by
  simp only [← da_red p, h.p_eq, pTrial, c_add, da_red B, da_red (veil B)]
  exact (Agree.refl _ _).add (h.pressure.fit.veil_agree h.pressure.slow).symm.da

end

variable [SceneLaw] [BedEst]

private theorem slow_base : TSlow .narrow ((post.scene dry).Ybase b i) :=
  ((BedEst.base_Y b i).macro _).t.add
    (vert_liftQ.tSlow ((((SceneLaw.bounds h.ok.scene).dY b).clear.pale dry).macro.t))

theorem slow_Y : TSlow .narrow Y := by
  rw [h.Y_eq]
  exact h.slow_base.add h.area.slow

private theorem slow_trial : TSlow .narrow (post.yTrial b i A) :=
  h.slow_base.add (veil_slow h.area.slow)

private theorem slow_p : TSlow .narrow (post.pTrial b i B) :=
  (((BedEst.base_p b i).macro _).t.add
    (vert_liftQ.tSlow ((((SceneLaw.bounds h.ok.scene).dp b).clear.pale dry).macro.t))).add
      (veil_slow h.pressure.slow).red

private theorem fit_dev :
    TrackFit .narrow (track b i) (2 * playQ Y - 1) (Real.exp (-0.3)) := by
  simp only [h.Y_eq, c_add, mul_add, add_sub_right_comm]
  exact (h.ok.fit_Ybase dry).add_same ((TrackFit.two.mul h.area.fit).mono (by tfast))

theorem small_Y : ‖2 * Y - 1‖ < 1 :=
  (small_iff h.slow_Y).mpr (h.fit_dev.norm.trans_lt (by tfast))

private theorem small_trial : ‖2 * post.yTrial b i A - 1‖ < 1 := by
  rw [small_iff h.slow_trial, h.playTrial]
  exact h.ok.small_Y dry

theorem real_Y : star Y = Y := by
  have hf : TrackFit .narrow (track b i) (2 * playQ Y) 1 := by
    rw [← sub_add_cancel (2 * playQ Y) 1]
    exact (h.fit_dev.mono (by tfast)).add_same TrackFit.one
  exact hf.undouble.real_packet h.slow_Y

theorem real_W : star (r.leaf.W Y) = r.leaf.W Y := by
  rw [← Lane.W_star, h.real, h.real_Y]

private theorem rr : Agree trusted (r.leaf.rr Y) (r.leaf.rr (post.yTrial b i A)) :=
  (Lane.Same.refl _).rr isOpen_trusted h.y_agree h.small_Y h.small_trial

-- Now the trial fields are slow, so we can transport the exact equations
-- from the post solution. On `trusted`, replace by actual height/pressure.
private theorem equations :
    r.leaf.Equations (post.yTrial b i A) (post.pTrial b i B) := by
  refine h.slow.equations h.slow_trial h.slow_p h.small_trial ?_ ?_
  · simp only [h.play, h.playTrial, h.play_gz, h.play_da, h.weld.res]
    exact (h.ok.scratch dry).dry rfl
  · rw [h.play]
    exact h.weld.collar

theorem collar : Agree {x | x.2 ∈ qBand.rims} r.leaf.w 0 :=
  h.equations.collar

theorem continuity :
    dt r.leaf.m + dz r.leaf.j + da (r.leaf.m * r.leaf.v) + dq (r.leaf.m * r.leaf.w) = 0 :=
  h.equations.continuity

theorem axial :
    Agree trusted (r.leaf.D r.leaf.u + dz p + r.leaf.rr Y * dz Y) 0 := by
  with_reducible
    exact (((Agree.refl _ _).add h.z_agree).add (h.rr.mul (h.y_agree.dz isOpen_trusted))).trans
      (.of_eq h.equations.axial)

theorem angular :
    Agree trusted (r.leaf.D (2 * Y * r.leaf.v) + da p + r.leaf.rr Y * da Y) 0 := by
  have d := (Lane.Same.refl r.leaf).D isOpen_trusted
    ((h.y_agree.mul_left 2).mul_right r.leaf.v)
  with_reducible
    exact ((d.add h.a_agree).add (h.rr.mul h.y_agree.da)).trans
      (.of_eq h.equations.angular)

theorem recover_g :
    Agree trusted (r.leaf.g Y) (deckQ.recover (r.g (post.Y b i dry))) := by
  have z := h.slow.recover_g h.slow_trial h.small_trial
  rw [h.play, h.playTrial] at z
  exact ((h.rr.mul_left _).neg).trans (.of_eq z.symm)

private theorem radial :
    Agree trusted (dq p + r.leaf.rr Y * dq Y) 0 := by
  have a := h.recover_g.symm
  have z : Agree trusted (deckQ.recover (r.g (post.Y b i dry)) + r.leaf.m * r.leaf.rr Y) 0 :=
    (a.add (.refl _ _)).trans (.of_eq (neg_add_cancel _))
  simp only [h.dq_p, h.dq_Y, mul_smul_comm, mul_comm (r.leaf.rr Y) r.leaf.m, ← smul_add]
  intro k x hx ht
  exact (congrArg (fun v : 𝓒 => ((eta : 𝓒) * i.sgn) • v) (z k x hx ht)).trans (smul_zero _)

/-! ### Startup potential

On the open part of the startup region where equations are needed, we
have exactly the Bed velocity (including radial, since the actual height
agrees on startup as well). Thus the same initial potential works here.
-/

private theorem early_Y : Agree stage Y (AxisymmetricTransport.Y b i) := by
  apply (h.y_agree.mono Set.inter_subset_left).trans
  exact (early_agree h.slow_trial h.playTrial ((BedEst.base_Y b i).macro _).t (h.ok.sil_Y dry)).mono
    Set.inter_subset_right

omit [SceneLaw] in
private theorem same : Lane.Same stage r.leaf (AxisymmetricTransport.lane b i) :=
  ⟨h.u.agree (((BedEst.base_u b i).macro _).t) h.weld.sil_u,
    h.v.agree_zero h.weld.sil_v, h.w.agree_zero h.weld.sil_w⟩

variable [BedLaw]

private theorem early_W : Agree stage (r.leaf.W Y) (AxisymmetricTransport.emission.W b i) := by
  have e : Agree stage Y (AxisymmetricTransport.Y b i) := h.early_Y
  simp only [← bed_W, Lane.W]
  have inv := (e.mul_left 2).inverse (near_unit h.small_Y) (near_unit (BedLaw.law.norm_Y b i))
  with_reducible exact (h.same.D open_stage e).mul inv

variable [GratingSpectrum] [Capacity] [AxisymmetricTransport.Quill]

private theorem dz_phi :
    Agree initial (dz (AxisymmetricTransport.phi b i) + AxisymmetricTransport.impulse b i)
      (r.leaf.u - (U : 𝓒) • (1 : Qpkt) + r.leaf.W Y * dz Y) := by
  have u : Agree stage r.leaf.u (AxisymmetricTransport.u b i) := h.same.u
  refine ((AxisymmetricTransport.Quill.dz_phi b i).mono
    (show initial ⊆ _ from Set.inter_subset_right)).trans ?_
  have w := h.early_W.mul (h.early_Y.dz open_stage)
  with_reducible exact (((u.sub (.refl _ _)).add w).mono initial_sub).symm

private theorem dq_phi :
    Agree initial (dq (AxisymmetricTransport.phi b i)) (r.leaf.W Y * dq Y) := by
  rw [AxisymmetricTransport.Quill.dq_phi]
  exact ((h.early_W.mul (h.early_Y.dq open_stage)).mono initial_sub).symm

private theorem da_phi :
    Agree initial (da (AxisymmetricTransport.phi b i)) (2 * Y * r.leaf.v + r.leaf.W Y * da Y) := by
  rw [(AxisymmetricTransport.Quill.single_phi b i).sole.da_eq]
  have v : Agree stage r.leaf.v 0 := h.same.v
  have y : Agree stage (da Y) 0 :=
    h.early_Y.da.trans (.of_eq (BedLaw.law.single_Y b i).sole.da_eq)
  have a := (v.mul_left (2 * Y)).add (y.mul_left (r.leaf.W Y))
  simp only [mul_zero, add_zero] at a
  exact a.symm.mono initial_sub

end Post.Leaf

/-! ## Startup mass: margin over the injection, and collars -/

variable [Challenge] [AxisymmetricTransport] [Vacuum]

private theorem bed_single [BedLaw] (b i) : Single (AxisymmetricTransport.m b i) :=
  BedLaw.law.single_m b i

namespace Scene

variable [Capacity] [GratingSpectrum] [Birth] [BirthLaw] [AxisymmetricTransport.Quill]
    {s : Scene} (hg : Attested .narrow s.gr) (b : Block) (i : Strip)

include hg

omit [Challenge] in
private theorem no_collar :
    Agree {x | x.2 ∈ qBand.rims} (s.inject b i) 0 := by
  unfold inject
  split
  · exact AxisymmetricTransport.Quill.gr_collar hg.toGrating (BirthLaw.inject hg.toGrateShape)
  · exact .refl _ _

private theorem margin [BedLaw] {x} (hy : x ∈ qSlab.dom)
    (ht : Frame.t x = Time.start) (a) :
    0 < cre (eval x a (AxisymmetricTransport.m b i + s.inject b i)) ∧
    ‖eta‖ ≤ ‖cre (eval x a (AxisymmetricTransport.m b i + s.inject b i))‖ := by
  have m := bed_single b i
  obtain ⟨p, n⟩ := AxisymmetricTransport.Quill.pos b i hy ht
  have hpos := lt_of_lt_of_le (show 0 < ‖eta‖ from by tfast) n
  have small : ‖eval x a (s.inject b i)‖ < ‖AxisymmetricTransport.m b i 0 x‖ := by
    unfold inject
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      refine (eval_bound
        (AxisymmetricTransport.Quill.gr_margin hg
          (BirthLaw.inject hg.toGrateShape) _ hy ht)).trans_lt ?_
      exact mul_lt_of_lt_one_left hpos (by tfast)
    · rwa [map_zero, norm_zero]
  have real : ‖cre (AxisymmetricTransport.m b i 0 x)‖ = ‖AxisymmetricTransport.m b i 0 x‖ := by
    rw [← norm_algebraMap' 𝓒, m.cre_eq]
  rw [← real] at small n
  have tiny := (norm_cre_le _).trans_lt small
  have ev : eval x a (AxisymmetricTransport.m b i) = AxisymmetricTransport.m b i 0 x :=
    (congrArg (eval x a) m.sole.single).trans (by simp)
  rw [map_add, ev, map_add, um_add_eq_left tiny]
  exact ⟨neg_lt_iff_pos_add.mp (col_lt p.le (by rwa [norm_neg])), n⟩

end Scene

/-! ## Verification of a single leaf -/

variable [Birth] [SceneRule]

namespace Post.Leaf

variable {post : Post} {b : Block} {i : Strip} {r : Motion} {A B Y p : Qpkt}
  (h : post.Leaf b i r A B Y p)

include h

variable {g : Motion.Back}
    (back : Motion.Back.Complete b i .narrow (track b i) g r)

variable [BedEst] [Capacity] [GratingSpectrum] [BirthLaw]
    (hg : Attested .narrow (post.scene dry).gr)
include hg

private theorem start {x} (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start) (k) :
    r.leaf.m k x = (AxisymmetricTransport.m b i + (post.scene dry).inject b i) k x := by
  have s := ((BedEst.base_m b i).macro .narrow).t.add
    (Scene.inject_early hg.toGrating b i).1
  have he : Early (Frame.t x) := ht.symm ▸ early_start
  exact early_agree h.m.slow h.m.play s h.weld.sil_m k x hx he

variable [BedLaw] [AxisymmetricTransport.Quill]

open Classical in
theorem seam (k) {x} (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start)
    (hc : x.2 ∈ qBand.rims) :
    r.leaf.m k x = if k = 0 then (eta : 𝓒) else 0 := by
  have z : (post.scene dry).inject b i k x = 0 := Scene.no_collar hg b i k x hx hc
  rw [h.start hg hx ht, Pack.add_apply, TrigonometricField.add_apply, z, add_zero]
  split
  · rename_i hk
    rw [hk, AxisymmetricTransport.Quill.collar b i hx ht hc]
  · rename_i hk
    rw [(bed_single b i).sole k hk]
    rfl

variable [SceneLaw]
include back

/-- Verification for a single leaf. -/
theorem valid (np : ‖p‖ ≤ Real.exp limit) :
    StripOK i r.leaf Y (r.leaf.W Y) p (AxisymmetricTransport.phi b i)
      (AxisymmetricTransport.impulse b i) where
  real := h.real
  real_Y := h.real_Y
  real_W := h.real_W
  norm_u := h.u.size.trans lane_small
  norm_v := h.v.size.trans lane_small
  norm_w := h.w.size.trans lane_small
  norm_m := h.m.size.trans lane_small
  small := h.small_Y
  norm_p := np
  norm_phi := (AxisymmetricTransport.Quill.norm_phi b i).trans (by unfold limit; tfast)
  pos x hx ht a := by
    rw [eval_congr (h.start hg hx ht)]
    exact Scene.margin hg b i hx ht a
  w_zero := h.collar
  brake := by
    rw [h.play]
    exact ⟨_, back.toGood,
      Prod.ext (funext (fun j => (back.fit_B j).real)) back.fit_d.real,
      max_le ((pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
        (fun j => (back.fit_B j).norm)) back.fit_d.norm⟩
  dq_Y := h.dq_Y
  flow := r.leaf.mul_W h.small_Y
  continuity := h.continuity
  axial := by rw [acc, ← Lane.rr_eq _ h.small_Y]; exact h.axial
  angular := by rw [acc, ← Lane.rr_eq _ h.small_Y]; exact h.angular
  radial := by rw [acc, ← Lane.rr_eq _ h.small_Y]; exact h.radial
  dz_phi := h.dz_phi
  da_phi := h.da_phi
  dq_phi := h.dq_phi
  da_impulse := (AxisymmetricTransport.Quill.single_impulse b i).sole.da_eq
  far_impulse := AxisymmetricTransport.Quill.far_impulse b i

end Post.Leaf
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
