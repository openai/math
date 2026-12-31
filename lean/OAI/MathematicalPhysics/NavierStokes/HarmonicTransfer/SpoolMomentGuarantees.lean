module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Flight
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderReconstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Spool moment guarantees

In Paper II we solve Euler by fixed points, with smaller solvers responsible
for subsystems of the equations. In particular, we solve the horizontal
system independently on each strip, with inputs allowing perturbations
of various sizes. Given this solver (`Spool`), the next job is to
integrate through each strip and see how this changes the moments (of
density, axial current and pressure increment) relative to those of
a quiet layer (`AxisymmetricTransport`). This file checks

* area bound for strip solver input on the full box;
* coarse output bounds, including thinness gains on inactive strips;
* analyticity of recovered moments;
* exact startup silence: zero change in the recovered moments on Early times.

See `Spool.returnStep` for the last two (`ReturnGood`).

The last is important — changes will go back into the wave solver in
boxes requiring *exact* silence. Here's how we get it:

* Although in the wide class the whole strip needn't be recovered from
  packets, on Early times it looks like Bed, with only the density
  changed by possible grating injection.
* Thus each integrand change is represented there by a packet, slow
  after removing temporal carriers, with any support at Early times
  at axial distance T and high frequencies. See `Scattered`,
  `Post.Weld.scattered_g` etc.
* Strip moments themselves, hence also this changed moment, satisfy
  macroscopic support restrictions — incompatible with the preceding.
  For comparing the two descriptions we use the early recovery lemma
  (play injective there for `TSlow`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

/-!
## Packet recovery and lifts at strip level

Even when physical profiles need to represent fat phases,
the integral along a strip recovers as a macroscopic packet.
This section bundles facts for the recovered value `PhysQ.sumQ`.
-/

open Analysis.AsymptoticField Packet
open scoped FastPack

section

variable [Scale] {w : Width}

variable {t : Track} {k : ℝ}

theorem Packet.Pale.fit_liftQ {f : Ypk} (hf : Pale w f k) :
    TrackFit w t (playQ (liftQ f)) k := by
  rw [playQ_liftQ]; exact hf.liftFit

namespace TrackFit

variable {f g : PhysQ} {l : ℝ}

private theorem sumQ_spec (hf : TrackFit w t f k) :
    Pale w (PhysQ.sumQ f) k ∧ playY (PhysQ.sumQ f) = qBand.total f := by
  obtain ⟨z, hz, he⟩ := hf.total
  rw [PhysQ.sumQ_eq hz.macro.t he]
  exact ⟨hz, he⟩

theorem sumQ (hf : TrackFit w t f k) : Pale w (PhysQ.sumQ f) k :=
  hf.sumQ_spec.1

theorem playY_sumQ (hf : TrackFit w t f k) : playY (PhysQ.sumQ f) = qBand.total f :=
  hf.sumQ_spec.2

theorem sumQ_sub (hf : TrackFit w t f k) (hg : TrackFit w t g l) :
    PhysQ.sumQ (f - g) = PhysQ.sumQ f - PhysQ.sumQ g := by
  apply PhysQ.sumQ_eq (hf.sumQ.macro.t.sub hg.sumQ.macro.t)
  rw [map_sub, map_sub, hf.playY_sumQ, hg.playY_sumQ]

end TrackFit

theorem Asymptotic.Disc.sumQ {f : 𝓡 → PhysQ} (hd : Disc f)
    (hf : ∀ z, ‖z‖ < 1 → TrackFit w t (f z) k) :
    Disc (fun z => PhysQ.sumQ (f z)) := by
  rw [← deckY.disc_play (fun z hz => (hf z hz).sumQ.macro.t)]
  exact (hd.map (qBand.total.restrictScalars 𝓡)).congr fun z hz => (hf z hz).playY_sumQ.symm

end

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub,
  map_neg → c_neg, map_zero → c_zero

section

variable [Scale]

/-! ## Play -/

namespace Lane

theorem playQ_dq (f : Qpkt) : playQ (dq f) = Motion.dq (playQ f) :=
  Ride.Kit.play_Grid_dq f

export Ride.Kit (playQ_two playQ_mul)

variable (l : Lane) {Y : Qpkt}

theorem play_D (f : Qpkt) :
    playQ (l.D f) = (play l).D (playQ f) := by
  simp only [D, c_add, playQ_mul, playQ_dt, playQ_dz, playQ_da, playQ_dq]
  rfl

theorem play_j :
    playQ l.j = (play l).j :=
  playQ_mul l.m l.u

theorem play_rr (hY : IsUnit (2 * Y)) :
    playQ (l.rr Y) = (play l).rr (playQ Y) := by
  have hp : playQ (Ring.inverse (2 * Y)) = Ring.inverse (playQ (2 * Y)) :=
    deckQ.play_inverse hY
  simp only [rr, Motion.rr, c_sub, sq, playQ_mul, hp, playQ_two, play_D]
  rfl

theorem play_g (hY : IsUnit (2 * Y)) :
    playQ (l.g Y) = (play l).g (playQ Y) := by
  simp only [g, c_neg, playQ_mul, play_rr l hY]
  rfl

/-- Playing intertwines horizontal equation residuals. -/
theorem play_res (p) (hy : IsUnit (2 * Y)) :
    (play l).res (playQ Y) (playQ (gz p)) (playQ (da p)) =
      (playQ (l.D l.u + gz p + l.rr Y * dz Y),
       playQ (l.D (2 * Y * l.v) + da p + l.rr Y * da Y),
       playQ (dt l.m + dz l.j + da (l.m * l.v) + dq (l.m * l.w))) := by
  simp only [c_add, play_D, playQ_mul, playQ_two, play_rr _ hy,
    playQ_dt, playQ_dz, playQ_da, playQ_dq, play_j]
  rfl

end Lane

theorem AxisymmetricTransport.play_lane [AxisymmetricTransport] (b i) :
    Lane.play (lane b i) = motion b i := by
  simp only [Lane.play, lane_u, lane_v, lane_w, lane_m, c_zero]
  rfl

/-! ## Input geometry -/

namespace Post

variable [Challenge] [SceneRule] [AxisymmetricTransport] [Vacuum]

variable [SceneRigLaw] (b : Block) (i : Strip) (w : World)

theorem rig_Y :
    RigOn (fun p : Post => p.Y b i w) (box b i) := by
  intro _ d ok
  have h := (SceneRigLaw.dY b d.fst (fun z hz => (ok z hz).scene)).apply w
  exact (((Disc.const (AxisymmetricTransport.Y b i)).add (h.cmap liftQ)).cmap playQ).add
    (d.snd.apply w).fst.fst

end Post

theorem Scene.yCost_le (b) : Scene.yCost b ≤ Real.exp (-0.3) := by
  unfold Scene.yCost; split <;> tfast

private theorem TrackFit.double {w t f k} (hf : TrackFit w t f k) :
    TrackFit w t (2 * f) k :=
  two_mul f ▸ hf.add_same hf

theorem TrackFit.undouble {w t f k} (hf : TrackFit w t (2 * f) k) :
    TrackFit w t f k := by
  have h := hf.smul ((2 : 𝓡)⁻¹)
  rwa [two_mul, ← two_smul 𝓡 f, inv_smul_smul₀ (by norm_num), norm_inv, norm_ofNat_col,
    inv_one, one_mul] at h

namespace Post.Okay

variable [Challenge] [SceneRule] [AxisymmetricTransport] [Vacuum] [BedEst] [SceneLaw]
  {p : Post} {b : Block} {i : Strip}

open BedEst

theorem fit_Ybase (hp : Okay (track b i) p) (w : World) :
    TrackFit w.width (track b i)
      (2 * playQ ((p.scene w).Ybase b i) - 1) (Real.exp (-0.3)) := by
  have bed : TrackFit w.width (track b i)
      (playQ (2 * AxisymmetricTransport.Y b i - 1)) (Real.exp (-0.3)) :=
    ((BaseQ.two.mul (base_Y b i)).sub .one).fit_of_le
      ((AxisymmetricTransport.norm_two_Y_sub_one b i).trans (by tfast))
  have po : playQ 1 = 1 := deckQ.play_one
  simp only [c_sub, po, Lane.playQ_mul, Lane.playQ_two] at bed
  simp only [Scene.Ybase, c_add, mul_add, add_sub_right_comm]
  exact bed.add_same
    ((((SceneLaw.bounds hp.scene).dY b).clear.pale w).fit_liftQ.double.mono (Scene.yCost_le b))

theorem fit_Y (hp : Okay (track b i) p) (w : World) :
    TrackFit w.width (track b i) (2 * p.Y b i w - 1) (Real.exp (-0.3)) := by
  simp only [Post.Y, mul_add, add_sub_right_comm]
  exact (hp.fit_Ybase w).add_same ((hp.scratch w).Y.double.mono (by tfast))

theorem small_Y (hp : Okay (track b i) p) (w : World) :
    ‖2 * p.Y b i w - 1‖ < 1 :=
  (hp.fit_Y w).norm.trans_lt (by tfast)

end Post.Okay

/-! ## Moment integrands -/

namespace Motion

variable {w : Width} {t : Track} {l : Motion}
  (hu : TrackFit w t l.u laneRadius)
  (hv : TrackFit w t l.v laneRadius)
  (hw : TrackFit w t l.w laneRadius)

include hu hv hw

theorem fit_D {f k} (hf : TrackFit w t f k) :
    TrackFit w t (l.D f) (Real.exp 1.01e30 * k) := by
  refine (((hf.dt.add (hu.mul hf.dz)).add (hv.mul hf.da)).add (hw.mul hf.dq)).mono ?_
  simp only [← mul_assoc]
  refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    exact mul_le_mul_of_nonneg_right (by tfast) hf.nonneg

theorem fit_rr {Y} (h : TrackFit w t (2 * Y) 1) (hy : ‖2 * Y - 1‖ < 1) :
    TrackFit w t (l.rr Y) (Real.exp 2.02e30) := by
  have dY := fit_D hu hv hw h.undouble
  have hi := h.inverse hy
  exact ((((fit_D hu hv hw dY).mul hi).sub ((dY.mul hi).pow 2)).sub (hv.pow 2)).mono (by tfast)

end Motion

namespace Post.Weld

variable [Challenge] [AxisymmetricTransport] [Vacuum] [Birth]
  {p : Post} {w : World} {b : Block} {i : Strip} {l : Motion}
  (hl : p.Weld b i w l)

include hl

theorem fit_j : TrackFit w.width (track b i) l.j (Real.exp 2e30) :=
  (hl.m.mul hl.u).mono (by tfast)

theorem thin_j (h : awake b i = false) :
    TrackFit w.width (track b i) l.j (Real.exp (-1.8e33)) :=
  ((hl.thin h).mul hl.u).mono (by tfast)

variable [SceneRule] [BedEst] [SceneLaw] (hp : Okay (track b i) p)

include hp

theorem fit_rr :
    TrackFit w.width (track b i) (l.rr (p.Y b i w)) (Real.exp 2.02e30) := by
  refine Motion.fit_rr hl.u hl.v hl.w_fit ?_ (hp.small_Y w)
  rw [← sub_add_cancel (2 * _) 1]
  exact ((hp.fit_Y w).mono (by tfast)).add_same TrackFit.one

theorem fit_g : TrackFit w.width (track b i) (l.g (p.Y b i w)) (Real.exp 5e30) :=
  (hl.m.mul (hl.fit_rr hp)).neg.mono (by tfast)

theorem thin_g (h : awake b i = false) :
    TrackFit w.width (track b i) (l.g (p.Y b i w)) (Real.exp (-1.8e33)) :=
  ((hl.thin h).mul (hl.fit_rr hp)).neg.mono (by tfast)

end Post.Weld

end

section

/-! ## Agreement at startup -/

variable [Scale]

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y}

namespace TrigonometricField
variable {f g : TrigonometricField a}

theorem Silent.sync (hf : Silent (f - g)) : Sync {t | Early t} f g :=
  fun x hx _ he => sub_eq_zero.mp (hf x hx he)

theorem Silent.sync_zero (hf : Silent f) : Sync {t | Early t} f (0 : TrigonometricField a) :=
  fun x hx _ he => hf x hx he

theorem Sync.silent (h : Sync {t | Early t} f g) : Silent (f - g) :=
  fun x hx he => sub_eq_zero.mpr (h x hx hx he)

end TrigonometricField

namespace Packet

/-- On startup times any support has taken a high frequency far away. -/
def Stray (f : Packet a) : Prop :=
  ∀ i x, x ∈ a.dom → Early (Frame.t x) → f i x ≠ 0 →
    ¬Label.low i ∧ ‖Frame.z x‖ = ‖emissionTimescale‖

variable {f g : Packet a}

theorem Silent.stray (hf : Silent f) : Stray f :=
  fun i x hx he hn => False.elim (hn (hf i x hx he))

theorem Stray.add (hf : Stray f) (hg : Stray g) : Stray (f + g) := by
  intro i x hx he hn
  by_cases h : f i x = 0
  · exact hg i x hx he (by simpa [h] using hn)
  exact hf i x hx he h

theorem Stray.neg (hf : Stray f) : Stray (-f) :=
  fun i x hx he hn => hf i x hx he (by simpa using hn)

theorem Stray.mul_sole (hf : Stray f) (hg : Sole g) : Stray (f * g) := by
  intro i x hx he hn
  rw [mul_comm, hg.mul_apply, TrigonometricField.mul_apply] at hn
  exact hf i x hx he (right_ne_zero_of_mul hn)

theorem Stray.silent {w} (hf : Stray f) (hc : Core w f) : Silent f := by
  intro i x hx he
  by_contra hn
  obtain ⟨hi, hz⟩ := hf i x hx he hn
  exact hi (hc.low_far hx (hz.symm ▸ (by tfast : ‖B‖ < ‖emissionTimescale‖)) hn)

end Packet

theorem Vert.stray {u : Packet a → Packet b} {f} (h : Vert u) (hf : Stray f) : Stray (u f) := by
  intro i y hy he hn
  by_contra hk
  apply hn
  rw [← norm_le_zero_iff]
  refine h.point f hy fun x hx ht hz => norm_le_zero_iff.mpr ?_
  by_contra hx'
  exact hk (hz ▸ hf i x hx (ht.symm ▸ he) hx')

theorem TrigonometricField.Sync.bandTotal (b : Band) {c : Tile X} {s}
    {f : TrigonometricField (a.prod b.tile)} {g : TrigonometricField (c.prod b.tile)}
    (h : Sync s f g) : Sync s (b.total f) (b.total g) := by
  intro x hx hx' he
  rw [b.total_apply _ hx, b.total_apply _ hx']
  exact intervalIntegral_congr fun q hq => h (x, q) ⟨hx, b.uIcc_dom hq⟩ ⟨hx', b.uIcc_dom hq⟩ he

end

/-- Existence of a slow Stray packet representing the field on Early times. -/
def Scattered (w : Width) (f : PhysQ) : Prop :=
  ∃ g : Qpkt, TSlow w g ∧ Stray g ∧ TrigonometricField.Sync {t | Early t} f (playQ g)

theorem Scattered.stray {w} {f : Qpkt} (hf : Scattered w (playQ f))
    (ht : TSlow w f) : Stray f := by
  obtain ⟨g, gt, gs, e⟩ := hf
  have h : Silent (f - g) := (silent_playQ_iff (ht.sub gt)).mp (by
    simpa only [c_sub] using e.silent)
  simpa only [sub_add_cancel] using h.stray.add gs

theorem Scattered.good_sumQ {w t f k}
    (hf : Scattered w f) (h : TrackFit w t f k) : Good w (PhysQ.sumQ f) := by
  obtain ⟨g, gt, gs, e⟩ := hf
  have p := h.sumQ
  -- The recovered moment (physical field integrated over the strip,
  -- recovered as a packet) and the integral of g look the same in the
  -- physical domain at startup. Both have the requisite temporal
  -- envelope slowness for equality there as packets.
  have s : Silent (PhysQ.sumQ f - intQ g) :=
    (silent_playY_iff (p.macro.t.sub (vert_intQ.tSlow gt))).mp (by
      rw [c_sub, h.playY_sumQ, playY_intQ]
      exact (e.bandTotal qBand).silent)
  have u := s.stray.add (vert_intQ.stray gs)
  rw [sub_add_cancel] at u
  exact ⟨p.macro, u.silent p.macro.core, p.real⟩

theorem Scattered.congr {w f g} (hf : Scattered w f) (h : TrigonometricField.Sync {t | Early t} g f) :
    Scattered w g :=
  let ⟨_, ht, hs, e⟩ := hf
  ⟨_, ht, hs, h.left e⟩

theorem Scattered.neg {w f} (hf : Scattered w f) : Scattered w (-f) :=
  let ⟨_, ht, hs, e⟩ := hf
  ⟨_, ht.neg, hs.neg, by simpa only [c_neg] using e.neg⟩

theorem Scattered.mul_base {w f g} (hf : Scattered w f) (hg : BaseQ g) :
    Scattered w (f * playQ g) := by
  obtain ⟨_, ht, hs, e⟩ := hf
  exact ⟨_, ht.mul (hg.macro w).t, hs.mul_sole hg.sole,
    by rw [Lane.playQ_mul]; exact e.mul .refl⟩

theorem GrateInjection.k_or_d [GratingSpectrum] {w b g}
    (h : GrateInjection w b g) (hb : GrateShape w b)
    {i} (hi : g i ≠ 0) : i.isK ∨ i.isD :=
  hb.k_or_d (fun eq => hi (by simpa [eq] using h.norm i))

theorem GrateInjection.stray [GratingSpectrum] {w b g}
    (h : GrateInjection w b g) (hb : Grating w b) : Stray g := by
  intro i x hx he hn
  refine ⟨?_, h.early hb.silent i x hx he hn⟩
  have hi : g i ≠ 0 := fun eq => hn (by rw [eq]; rfl)
  rcases h.k_or_d hb.toGrateShape hi with hk | hd
  · exact hk.not_low
  · exact hd.not_low

theorem Scene.inject_early [GratingSpectrum] [AxisymmetricTransport] [Birth] [BirthLaw]
    {s : Scene} {w} (hg : Grating w s.gr) (b i) :
    TSlow w (s.inject b i) ∧ Stray (s.inject b i) := by
  have h := BirthLaw.inject hg.toGrateShape
  unfold inject; split
  · exact ⟨fun k => (h.compact k).t, h.stray hg⟩
  · exact ⟨.zero, Silent.zero.stray⟩

theorem Scattered.good_diff {w t f g k}
    (hs : Scattered w (f - playQ g)) (hf : TrackFit w t f k) (hg : BaseQ g) :
    Good w (PhysQ.sumQ f - PhysQ.sumQ (playQ g)) :=
  hf.sumQ_sub hg.fit ▸ hs.good_sumQ (hf.sub hg.fit)

/-! ## Scattering of integrands -/

variable [AxisymmetricTransport]

namespace AxisymmetricTransport

theorem play_j (b i) : playQ (m b i * u b i) = (motion b i).j :=
  Lane.playQ_mul ..

theorem play_rr (b i) (hy : IsUnit (2 * Y b i)) :
    playQ (emission.rr b i) = (motion b i).rr (playQ (Y b i)) := by
  simp only [← lane_rr, Lane.play_rr _ hy, play_lane]

theorem play_g (b i) (hy : IsUnit (2 * Y b i)) :
    playQ (emission.g b i) = (motion b i).g (playQ (Y b i)) := by
  simp only [← lane_g, Lane.play_g _ hy, play_lane]

end AxisymmetricTransport

namespace Post

variable [Challenge] [Vacuum] {b : Block} {i : Strip} {p : Post}

theorem Okay.sil_Y [SceneRule] [SceneLaw] (hp : Okay (track b i) p) (w : World) :
    TrigonometricField.Silent (p.Y b i w - playQ (AxisymmetricTransport.Y b i)) := by
  rw [Y, Scene.Ybase, c_add, add_assoc, add_sub_cancel_left]
  exact (vert_liftQ.silent (((SceneLaw.bounds hp.scene).dY b).good w).silent).playQ.add
    (hp.scratch w).sil_Y

namespace Weld

variable [Birth] {l : Motion} {w : World}
  (h : p.Weld b i w l)

include h

theorem sync_rr [SceneRule] [SceneLaw] [BedEst] (hp : Okay (track b i) p) :
    TrigonometricField.Sync {t | Early t} (l.rr (p.Y b i w))
      (playQ (AxisymmetricTransport.emission.rr b i)) := by
  rw [AxisymmetricTransport.play_rr _ _ (near_unit (AxisymmetricTransport.small_Y b i))]
  -- Mass may have changed at startup, but is not involved in rr.
  let clear (l : Motion) : Motion := (l.1, l.w, 0)
  have sync : ContinuationToEmission.MotionSync {t | Early t}
    (clear l) (clear (AxisymmetricTransport.motion b i)) :=
    ⟨h.sil_u.sync, h.sil_v.sync_zero, h.sil_w.sync_zero, TrigonometricField.Sync.zero⟩
  refine sync.rr isOpen_early ⟨(hp.sil_Y w).sync, near_unit (hp.small_Y w), ?_⟩
  rw [← Lane.playQ_two, ← Lane.playQ_mul]
  exact (near_unit (AxisymmetricTransport.small_Y b i)).map deckQ.playAlg

variable [GratingSpectrum] [BirthLaw]
  (hg : Grating w.width (p.scene w).gr)
include hg

theorem scattered_m : Scattered w.width (l.m - playQ (AxisymmetricTransport.m b i)) := by
  obtain ⟨t, s⟩ := Scene.inject_early hg b i
  exact ⟨_, t, s, TrigonometricField.Silent.sync (by rw [sub_sub, ← c_add]; exact h.sil_m)⟩

variable [BedEst]

theorem scattered_j : Scattered w.width
    (l.j - playQ (AxisymmetricTransport.m b i * AxisymmetricTransport.u b i)) := by
  refine ((h.scattered_m hg).mul_base (BedEst.base_u b i)).congr ?_
  rw [Lane.playQ_mul, sub_mul]
  exact (.mul .refl h.sil_u.sync : TrigonometricField.Sync _ (l.m * _) _).sub .refl

variable [SceneRule] [SceneLaw]
  (hp : Okay (track b i) p)
include hp

theorem scattered_g : Scattered w.width
    (l.g (p.Y b i w) - playQ (AxisymmetricTransport.emission.g b i)) := by
  refine ((h.scattered_m hg).mul_base (AxisymmetricTransport.base_rr b i)).neg.congr ?_
  simp only [sub_mul, AxisymmetricTransport.Sheet.g, c_neg, Lane.playQ_mul]
  rw [neg_sub']
  exact (.mul .refl (h.sync_rr hp) : TrigonometricField.Sync _ (l.m * _) _).neg.sub .refl

theorem good : Mom.Good w.width (p.returnMom b i w l) := by
  have j := (h.scattered_j hg).good_diff h.fit_j
    ((BedEst.base_m b i).mul (BedEst.base_u b i))
  have g := (h.scattered_g hg hp).good_diff (h.fit_g hp) (AxisymmetricTransport.base_g b i)
  rw [AxisymmetricTransport.play_j] at j
  rw [AxisymmetricTransport.play_g _ _ (near_unit (AxisymmetricTransport.small_Y b i))] at g
  have r := g.red
  rw [c_sub] at r
  exact ⟨(h.scattered_m hg).good_diff h.m (BedEst.base_m b i), j, r⟩

end Post.Weld

end

/-! ## Return guarantees -/

namespace Spool

theorem returnStep :
    WStep (Law SceneLaw SceneRigLaw SceneEngineLaw BedEst ElasticDrive.Flight BirthLaw)
      (: ReturnGood) := by
  filter_upwards
  intros
  constructor
  · intro b i
    have hs := Law.service b i
    intro p d ok
    refine Disc.pi fun w => ?_
    have v := (hs.rig d ok).apply w
    have g z (hz : ‖z‖ < 1) := hs.weld _ (ok z hz) w
    have r := Motion.disc_g v (Post.rig_Y b i w d ok)
      fun z hz => Post.Okay.small_Y (ok z hz) w
    have a := Asymptotic.Disc.sumQ v.snd.snd fun z hz => (g z hz).m
    have j := Asymptotic.Disc.sumQ (Motion.disc_j v) fun z hz => (g z hz).fit_j
    have c := Asymptotic.Disc.sumQ r fun z hz => (g z hz).fit_g (ok z hz)
    exact (a.prodMk (j.prodMk (c.cmap red))).sub (Disc.const _)
  · intro b i p hp w
    exact ((Law.service b i).weld p hp w).good
      ((ElasticDrive.Flight.tuned (SceneEngineLaw.full hp.scene) w).input.gr) hp

end Spool
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
