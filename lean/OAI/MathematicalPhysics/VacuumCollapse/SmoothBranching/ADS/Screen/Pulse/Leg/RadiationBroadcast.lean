module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationDialtone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasRotation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Broadcasting: WKB along the two long legs and coupling by reflection

ADS, the long-region and tail parts.
We work in actual space (not frequency), with fast and slow variables
and with the exact residual on the packet.

Main results:
* `Harmony.broadcast`: solver on both legs, given optical hypotheses;
* `SetUp.harmony`: optical hypotheses met.

Route:
* First do the complementary correction, then the major wave.
* Solve the resulting transport problem and close it through reflection.
* Verify the optical comparisons and differential identities used above.

## Complementary correction

First, we can handle an approximately consistent residual which pairs
small with the transverse traceless testers. This uses the complementary
inverse of the principal symbol. The Ward identity gives approximate
transversality: we peel off a fast derivative, and use the frequency
gap to take a primitive. The field correction itself is small, but
cancels the (possibly order zero) residual to price eps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Wave Wave.Lab Ext
open Echo.Rays (Dir)
open scoped Matrix FastAdd

-- Use assembly lists for internal theorems

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]

variable {R : Radio} {T : BandSpec} {σ : Dir} {f h : Rail M}

def tuneFreq (T : BandSpec) (x : K) := T.N * K.cos x

def emptyLab (y : KV 4) := g (angleAt y)

namespace Spot

variable {S : Stage} (r : Spot S T σ)

/-- Empty reference world. -/
def blank : World :=
  ⟨scene kZ emptyLab r.u, p σ r.x r.n, dp σ r.x r.n⟩

end Spot

/-- Comparison data for computing an actual residual by comparison to an
empty one. Use a `Spot` (point on a broad leg with fast variable within
support range). -/
structure Pairing (r : Spot R.stage T σ) : Prop where
  stereo : Stereo σ r.x r.n r.blank
  twin : Twin eps (K.sin r.x) (tuneFreq T r.x) (r.world R.g) r.blank
  mom : PA gem (r.world R.g).p (p σ r.x r.n)
  phase : HolAt r.phase r.u
  lens : Lens (pad r.x) 0 r.u (r.line R.g)

/-- Comparison available at each spot. -/
structure Rig (R : Radio) (T : BandSpec) : Prop extends SetUp R T where
  eye {σ : Dir} (r : Spot R.stage T σ) : Pairing r

variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory] [IntegrationTheory]
  [GenericTheory] [TimeTheory] [Channel.Theory] [ParcelTheory]
  [WidthTheory] [Kin.BridgeTheory] [Portal] [HearTheory] [PayloadTheory]
  [DetuneTheory] [LinearTheory] [SW.Theory]

namespace Rig

variable (B : Rig R T)
include B

lemma current (hf : Wire R.stage T σ f) (r : Spot R.stage T σ) :
    r.keyed (back R T σ f) =
      (r.world R.g).J (r.film f) (K.sin r.x) (tuneFreq T r.x) := by
  rw [r.answer]
  exact r.action (B.eye r).lens.germ (B.eye r).phase hf.long

section

variable (hf : Wire R.stage T σ f) (hf' : Load T 0 f) (cf : Consistent R T σ f)
include hf hf' cf

lemma trans_fast (r : Spot R.stage T σ) :
    Price gem (r.keyed f.dq *ᵥ p σ r.x r.n) := by
  let e := B.eye r
  have h : Price gem ((r.keyed f.dq)ᵀ *ᵥ (r.world R.g).p) :=
    r.transversality e.lens e.twin.field.inv.left e.phase hf.long hf'
      (fun _ _ _ => rfl) (cf r)
  rw [r.sym (hf.dq B.hs B.ht)] at h
  have k := PA.vecmul (.refl (Load.point (hf'.dq hf.long.toStave) r)) e.mom
  simpa using k.symm.diff.add h

/-- Transversality of an approximately consistent source. -/
lemma transverse (r : Spot R.stage T σ) :
    Price eps (r.keyed f *ᵥ p σ r.x r.n) := by
  let L := ((Matrix.mulVecBilin K K).flip (p σ r.x r.n)).comp
    (LinearMap.lsmul K M (key T r.x))
  change Price eps (L (f r.q r.θ r.x r.n))
  rw [← pre_dq hf.long.toStave r.band B.lower _ _ _ r.here.track, Rail.pre,
    ← congrFun (lop_map _ L _) _]
  have st := (hf.dq B.hs B.ht).long.toStave
  refine (lop_price (p := gem) ((st.lifts_q _ _ r.here.track _).linear L)
    (fun q _ => ?_)).mono (by price [])
  by_cases h : f.dq q r.θ r.x r.n = 0
  · rw [h, map_zero]; exact .zero
  exact B.trans_fast hf hf' cf {r with q, fast := (st.string _ _ r.here.track _).support _ h}

end
end Rig

/-! ## The small correction -/

/-- Complementary inverse in empty geometry. -/
def chop (σ : Dir) (x : K) (n : KS2) :=
  SW.complement (g x) (p σ x n) time

lemma chop_linear (σ x n) : IsLinearMap K (chop σ x n) :=
  SW.lin_complement _ _ _

lemma chop_price (σ x n) {y} (hy : Price 0 y) :
    Price 0 (chop σ x n y) :=
  (PA.complement (e := 0) (.refl (price_g _)) (.refl (price_p σ x n))
    (.refl price_time) (.refl hy)).left

lemma Fair.chop {f : KS2 → M} {x} (h : Fair f) (σ) (hx : Main x) :
    Fair (fun n => chop σ x n (f n)) := by
  constructor
  · intro n
    exact (SW.Theory.slice_complement
      (setup (one_add_cos_pos hx.sector).ne').gauge _ _).1
  · intro n
    rw [h.even]
    unfold Leg.chop
    rw [p_neg, ← rev_complement, rev_g, rev_time]

/-- Target fast second derivative. -/
def tip (T : BandSpec) (σ : Dir) (f : Rail M) : Rail M :=
  fun q θ x n => (-(a x)⁻¹ ^ 3 * K.cos x ^ 2 * T.N⁻¹ ^ 2) • chop σ x n (f q θ x n)

/-- Minor leg correction. Two fast primitives. -/
def fine (T : BandSpec) (σ : Dir) (f : Rail M) :=
  (tip T σ f).pre.pre

lemma Mute.tip {d} (h : Mute T d f) (σ) : Mute T d (tip T σ f) :=
  fun _ hx hs q θ n => by rw [Leg.tip, h hx hs, (chop_linear ..).map_zero, smul_zero]

lemma Mute.fine {d} (h : Mute T d f) (σ) : Mute T d (fine T σ f) :=
  Mute.pre (Mute.pre (h.tip σ))

lemma Wire.tip {S : Stage} (hf : Wire S T σ f) (hs : S.OK) (ht : T.OK) :
    Wire S T σ (tip T σ f) := by
  let l : Lamp S T σ := ⟨hs, ht⟩
  exact ⟨l.scale (l.apply hf.long (fun _ x n => chop σ x n)
      (fun _ x n => chop_linear σ x n)
      (fun y => l.stereo.complement l.pp (l.const _) (l.const y)))
    (((l.ai.pow _).neg.mul (l.cos.pow _)).mul (l.const _)),
    fun q θ _ hx => ((hf.fair q θ hx).chop σ hx).smul _⟩

lemma tip_amp {x} (hx : Broad T x) (σ f q θ n) :
    loud T x • F x • tip T σ f q θ x n =
    (-(a x ^ 3)⁻¹) • chop σ x n (key T x • f q θ x n) := by
  rw [tip, loud, key, b, F, (chop_linear ..).map_smul]
  simp only [smul_smul]
  congr 1
  field_simp [nz T, hx.live.cs]

lemma tip_price (hf : Load T 0 f) (σ) :
    Amp T rim (tip T σ f) := by
  intro x hx q θ n
  have a := chop_price σ x n (hf hx q θ n)
  rw [← inv_smul_smul₀ hx.pl.ne_zero (F x • _), tip_amp hx]
  zprice [a, hx.pa, hx.large]

lemma Amp.pre {S : Stage} {v} (hf : Stave S T σ f) (p : Amp T v f) :
    Amp T (-21 + v) f.pre := by
  intro x hx q θ n
  rw [Rail.pre, ← Pi.smul_apply, ← lop_smul]
  exact lop_price ((LiftsOn.const _).smul (hf.lifts_q θ x hx.track n))
    (fun r _ => p hx r θ n)

lemma pre2 {S : Stage} (hf : Stave S T σ f) (hs : S.OK) (ht : T.OK) (l : T.lower)
    (q θ x) (hx : x ∈ track T.r) (n) :
    f.pre.pre.dq.dq q θ x n = f q θ x n := by
  rw [Rail.dq, show (fun q => f.pre.pre.dq q θ x n) = fun q => f.pre q θ x n
    from funext fun _ => (hf.pre hs ht).dq_pre ht l _ _ _ hx _]
  exact hf.dq_pre ht l _ _ _ hx _

lemma loud_eq (T : BandSpec) (x) : K.sin x * tuneFreq T x = loud T x := by
  unfold tuneFreq loud b; karith

namespace Rig
variable (B : Rig R T)
include B

lemma look {S : Rail M}
    (hf : Wire R.stage T σ f) (hg : Stave R.stage T σ S)
    (p : Amp T coin S) (h : Amp T gem (f - S))
    (r : Spot R.stage T σ) :
    Pair eps (K.sin r.x) (r.film f) (r.film S) :=
  r.look hf.long.toStave hg p h
    ((((hf.dq B.hs B.ht).dq B.hs B.ht).fair _ _ r.here.main).symm _)

lemma listen (hf : Wire R.stage T σ f) (h : Amp T gem f) (r : Spot R.stage T σ) :
    Pair eps (K.sin r.x) (r.film f) 0 := by
  rw [← r.film_zero]
  exact B.look hf (.zero B.hs B.ht) Amp.zero (by simpa) r

variable (hf : Wire R.stage T σ f)
include hf

lemma fine_wire : Wire R.stage T σ (fine T σ f) :=
  ((hf.tip B.hs B.ht).pre B.hs B.ht).pre B.hs B.ht

lemma fine_loud (r : Spot R.stage T σ) :
    (K.sin r.x * tuneFreq T r.x) • (r.film (fine T σ f)).dd =
      (-(a r.x ^ 3)⁻¹) • chop σ r.x r.n (r.keyed f) := by
  rw [loud_eq, (r.frame _).2, Spot.read, fine, pre2 (hf.tip B.hs B.ht).long.toStave
    B.hs B.ht B.lower _ _ _ r.here.track, tip_amp r.here]
  rfl

variable (pf : Load T 0 f)
include pf

lemma fine_tiny : Amp T gem (fine T σ f) :=
  let g := (hf.tip B.hs B.ht).long.toStave
  Amp.mono (Amp.pre (g.pre B.hs B.ht) (Amp.pre g (tip_price pf σ))) (by price [])

lemma fine_symbol (r : Spot R.stage T σ) :
    PA eps (r.keyed (back R T σ (fine T σ f)))
      (EE.symbol (g r.x) (u r.x) (p σ r.x r.n) (chop σ r.x r.n (r.keyed f))) := by
  have h := B.fine_wire hf
  rw [B.current h r, ← (B.eye r).stereo.minor_input, ← B.fine_loud hf r]
  refine (B.eye r).twin.minor (B.listen h (B.fine_tiny hf pf) r) ?_
  rw [B.fine_loud hf]
  zprice [r.here.pa, chop_price σ r.x r.n (pf.point r)]

/-- Fine solve. -/
lemma fine_solves (cf : Consistent R T σ f)
    (tt : ∀ (r : Spot R.stage T σ) (C), Free r.n C → Price 0 C →
      Price eps (EE.pair (shore C) (r.keyed f))) :
    Holds R T σ (fine T σ f) f := by
  have hf' := (B.fine_wire hf).return_wire B.toSetUp
  refine of_spots (hf.sub hf' B.hs B.ht) B.hs fun r => ?_
  rw [r.keyed_sub]
  exact (correct (σ := σ) r.here.pa (r.sym hf) (B.transverse hf pf cf r)
    (tt r)).sub_trans (B.fine_symbol hf pf r).symm.diff

end Rig

/-! ## Major wave

Take a free angular amplitude alone on a leg. Rotate this polarization to
the symbol kernel on the **reference front**. We will be cancelling
the large principal term calculated in that geometry. We need not shift
the front by the fast time offset.

Below `GT`, `P` are this metric and covector (extended across the
endpoints). In particular they do *not* depend on fast time. -/

abbrev Pol := KMat 3 3

/-- Free TT signal in long coordinates, prior to the metric-dependent rotation. -/
structure Score (S : Stage) (T : BandSpec) (σ : Dir) (f : Rail Pol) : Prop where
  stave : Stave S T σ f
  free (q θ) {x} : x ∈ track T.r → ∀ n, Free n (f q θ x n)
  even (q θ) {x} : x ∈ track T.r → ∀ n, f q θ x (-n) = f q θ x n
  price (q θ) {x} : x ∈ track T.r → ∀ n, Price coin (f q θ x n)

structure Face where
  GT : Channel.Field M
  P : Channel.Field (KV 4)

abbrev extra (T : BandSpec) (x : K) := eps - (β x - T.r)

/-- Comparisons to principal term precision at a spot: extra accuracy,
or even exact agreement, where a factor of N sin x cos x could be lost. -/
structure Focus (d : Face) (r : Spot R.stage T σ) : Prop where
  setup : SW.Setup (d.GT r.θ r.x r.n) (d.GT r.θ r.x r.n)⁻¹ (r.world R.g).p time
  phase : d.P r.θ r.x r.n = (r.world R.g).p
  g : PA (extra T r.x) (r.world R.g).A.1.1 (d.GT r.θ r.x r.n)
  u : PA (extra T r.x) (r.world R.g).A.2.1 (d.GT r.θ r.x r.n)⁻¹
  null : Price (extra T r.x) (SW.sq (d.GT r.θ r.x r.n)⁻¹ (r.world R.g).p)

/-- Front data (independent of fast time) suited to rotating the polarization.
Includes comparisons outside the wave itself. -/
structure Framed (R : Radio) (T : BandSpec) (σ : Dir) (d : Face) : Prop where
  coolG : Channel.Cool R.stage.P σ T.r d.GT
  coolP : Channel.Cool R.stage.P σ T.r d.P
  evenG (θ) {x} : Main x → Fair (d.GT θ x)
  evenP (θ) {x} : Main x → ∀ n, d.P θ x (-n) = revV (d.P θ x n)
  gauge (θ) {x} : Main x → ∀ n, d.P θ x n ⬝ᵥ time = 1
  closeG (θ) {x} : Broad T x → ∀ n, PA gem (d.GT θ x n) (g x)
  closeP (θ) {x} : Broad T x → ∀ n, PA gem (d.P θ x n) (p σ x n)
  focus (r : Spot R.stage T σ) : Focus d r

/-- Major wave in the rotated polarization, with an endpoint cutoff. -/
def play (T : BandSpec) (d : Face) (f : Rail Pol) : Rail M :=
  fun q θ x n =>
    (F x)⁻¹ • SW.virtualTop (d.GT θ x n) (d.P θ x n) time
      ((a x)⁻¹ ^ 2 • T.keep 1 x • shore (f q θ x n))

/-- Major wave as for empty AdS, with the same cutoff. -/
def plain (T : BandSpec) (f : Rail Pol) : Rail M :=
  fun q θ x n => (F x)⁻¹ • a x ^ 2 • T.keep 1 x • shore (f q θ x n)

variable {m : Rail Pol}

lemma shore_keep {S} (m : Rail Pol) (l : Lamp S T σ) (hm : Stave S T σ m) :
    Long S T σ (fun q θ x n => T.keep 1 x • shore (m q θ x n)) :=
  (hm.linear l.hs l.ht (linear_shore.mk' _)).keep l.hs l.ht le_rfl (by zprice [])

lemma plain_stave {S} (l : Lamp S T σ) (hm : Stave S T σ m) :
    Stave S T σ (plain T m) :=
  (l.shrink (l.scale (shore_keep _ l hm) (l.aa.pow 2))).toStave

lemma bare_note {x} (hx : Broad T x) (m : Rail Pol) (q θ n) :
    F x • plain T m q θ x n = a x ^ 2 • shore (m q θ x n) := by
  rw [plain, hx.keep, one_smul, smul_inv_smul₀ hx.pF.ne_zero]

lemma Score.amp {S} (hm : Score S T σ m) :
    Amp T coin (plain T m) := by
  intro x hx q θ n
  rw [bare_note hx]
  zprice [hx.pa, price_shore (hm.price q θ hx.track n)]

lemma Mute.play {d} (h : Mute T d m) (e) : Mute T d (play T e m) :=
  fun _ hx hs q θ n => by rw [Leg.play, h hx hs, linear_shore.map_zero, smul_zero,
    smul_zero, (SW.lin_virtualTop ..).map_zero, smul_zero]

namespace Framed

variable {d} (a' : Framed R T σ d) (hm : Score R.stage T σ m)
include a' hm

lemma wire (l : Lamp R.stage T σ) : Wire R.stage T σ (play T d m) where
  long :=
    let cg : l.C d.GT := a'.coolG
    l.shrink <| l.apply (l.scale (shore_keep _ l hm.stave) (l.ai.pow 2))
      (fun θ x n => SW.virtualTop (d.GT θ x n) (d.P θ x n) time)
      (fun _ _ _ => SW.lin_virtualTop ..)
      (fun y => cg.virtualTop a'.coolP (l.const _) (l.const y))
  fair q θ x hx := by
    unfold play
    apply Fair.smul
    refine ⟨fun n => (SW.Theory.slice_cut (a'.gauge θ hx n) _).1, fun n => ?_⟩
    rw [← rev_virtualTop, lin_rev.map_smul, lin_rev.map_smul, rev_shore, rev_time,
      (a'.evenG θ hx).even, a'.evenP θ hx, hm.even q θ hx.track]

lemma close : Amp T gem (play T d m - plain T m) := by
  intro x hx q θ n
  simp only [Pi.sub_apply, smul_sub, bare_note hx, play, hx.keep, one_smul,
    smul_inv_smul₀ hx.pF.ne_zero]
  let y := (a x)⁻¹ ^ 2 • shore (m q θ x n)
  have py : Price 0 y := by
    dsimp only [y]; zprice [hx.pa, price_shore (hm.price q θ hx.track n)]
  have e : SW.virtualTop (g x) (p σ x n) time y = a x ^ 2 • shore (m q θ x n) := by
    rw [show y = _ from rfl, (SW.lin_virtualTop ..).map_smul,
      (hm.free q θ hx.track n).virtualTop, smul_smul]
    congr 1
    field_simp [hx.live.aa]
  rw [← e]
  exact ((a'.closeG θ hx n).virtualTop (a'.closeP θ hx n) (.refl price_time) (.refl py)).diff

end Framed

lemma dq_play {S : Stage} (hm : Stave S T σ m) (ht : T.OK) (d)
    (q θ x) (hx : x ∈ track T.r) (n) :
    (play T d m).dq q θ x n = play T d m.dq q θ x n := by
  have aHol := (rail_time hm ht hx θ n q).at_disc mem_disc_self
  let L := ((SW.lin_virtualTop (d.GT θ x n) (d.P θ x n) time).mk' _).comp
    ((a x)⁻¹ ^ 2 • T.keep 1 x • linear_shore.mk' _)
  exact aHol.difZ_linear ((F x)⁻¹ • L) 1

lemma dq2_play {S : Stage} (hm : Stave S T σ m) (hs : S.OK) (ht : T.OK) (d)
    (q θ x) (hx : x ∈ track T.r) (n) :
    (play T d m).dq.dq q θ x n = play T d m.dq.dq q θ x n := by
  rw [Rail.dq]
  simp only [dq_play hm ht _ _ θ x hx n]
  exact dq_play (hm.dq hs ht) ht _ _ _ _ hx _

lemma price_get {S : Stage} (hm : Stave S T σ m) (ht : T.OK)
    (θ x) (hx : x ∈ track T.r) (n) {v}
    (p : ∀ q, Price v (m q θ x n)) (q) : Price v (m.dq q θ x n) :=
  ((rail_time hm ht hx θ n q).price_difZ_disc
    (fun r _ => p r) mem_disc_self Price.one).mono (by simp)

namespace Rig
variable (B : Rig R T) {d} (e : Framed R T σ d) (hm : Score R.stage T σ m)
include B e hm

/-- Major-wave residual agrees through price eps with the mid term of
the empty calculation. (This exploits both the rotation in `play` and
the extra accuracy in `Focus`, to suppress the principal term.) -/
lemma playing (r : Spot R.stage T σ) :
    PA eps (r.keyed (back R T σ (play T d m)))
      (r.blank.M1 (r.film (plain T m)) (K.sin r.x)) := by
  let a' := e.focus r
  let w := e.wire hm (B.lamp σ)
  have p : Price coin (r.read m.dq.dq) :=
    price_get (hm.stave.dq B.hs B.ht) B.ht r.θ r.x r.here.track r.n
      (price_get hm.stave B.ht r.θ r.x r.here.track r.n
        (fun q => hm.price q r.θ r.here.track r.n)) r.q
  rw [B.current w r]
  refine (B.eye r).twin.major (B.look w (plain_stave (B.lamp σ) hm.stave)
    hm.amp (e.close hm) r) ((loud_eq _ _).symm ▸ r.here.pl)
    a'.setup a'.null a'.g a'.u
    (y := (a r.x)⁻¹ ^ 2 • shore (r.read m.dq.dq)) ?_ ?_
  · zprice [r.here.pa, price_shore p]
  · rw [(r.frame _).2, Spot.read, dq2_play hm.stave B.hs B.ht _ _ _ _ r.here.track,
      play, smul_inv_smul₀ r.here.pF.ne_zero, r.here.keep, one_smul, a'.phase]
    rfl

lemma returns : Load T 0 (back R T σ (play T d m)) :=
  of_spots ((e.wire hm (B.lamp σ)).return_wire B.toSetUp) B.hs
    (fun r => (B.playing e hm r).left)

end Rig

/-! ## Putting the leg together -/

/-- Optical inputs independent of any choice of leg source. -/
structure Harmony (R : Radio) (T : BandSpec) : Prop extends Rig R T where
  faces (σ : Dir) : ∃ d, Framed R T σ d
  song {σ : Dir} {m : Rail Pol} (hm : Score R.stage T σ m) (r : Spot R.stage T σ) :
    Tune σ r.x r.n (r.film (plain T m)) (r.read m.dq.dx)

/-- The transport equation for a given leg source. -/
def Cued (T : BandSpec) (σ : Dir) (f : Rail M) (m : Rail Pol) : Prop :=
  ∀ ⦃x⦄, Broad T x → ∀ q θ n,
    action σ x • m.dq.dx q θ x n = project n (key T x • f q θ x n)

structure Part (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M) : Prop where
  wire : Wire R.stage T σ f
  load : Load T 0 f
  ward : Consistent R T σ f

/-- Solved a long leg: hit goal f, approximate amplitude m. -/
structure Played (R : Radio) (T : BandSpec) (σ : Dir)
    (f : Rail M) (m : Rail Pol) (h : Rail M) : Prop where
  score : Score R.stage T σ m
  wire : Wire R.stage T σ h
  close : Amp T gem (h - plain T m)
  solves : Holds R T σ h f
  mute (d) : Mute T d f → Mute T d m → Mute T d h

namespace Harmony
variable (B : Harmony R T)
include B

/-- Given transport, solve a long leg, including match and support. -/
lemma start (hf : Part R T σ f) (hm : Score R.stage T σ m) (cue : Cued T σ f m) :
    ∃ h, Played R T σ f m h := by
  obtain ⟨d, e⟩ := B.faces σ
  have major := e.wire hm (B.lamp σ)
  have sp := major.return_wire B.toSetUp
  have rest := hf.wire.sub sp B.hs B.ht
  have load := hf.load.sub (B.returns e hm)
  have ward := Consistent.sub B.toSetUp hf.wire sp hf.ward (major.consistent B.toSetUp)
  have minor := B.fine_wire rest
  refine ⟨_, hm, major.add minor B.hs B.ht, ?_, combine B.toSetUp major minor ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact (e.close hm).add (B.fine_tiny rest load)
  · refine B.fine_solves rest load ward fun r C hc pc => ?_
    have t := (B.eye r).stereo.transport (B.song hm r) hc
    have c : action σ r.x • r.read m.dq.dx = project r.n (r.keyed f) :=
      cue r.here ..
    rw [c, hc.pair_project] at t
    rw [Spot.keyed_sub, (SW.lin_pair (shore C)).map_sub, ← t, ← (SW.lin_pair (shore C)).map_sub]
    exact (price_pair (price_shore pc) (B.playing e hm r).symm.diff).mono (by simp)
  · intro dock u v
    exact (v.play d).add ((u.sub ((v.play d).returned B.toSetUp σ)).fine σ)

end Harmony

/-! ## Solving transport

We take a radial primitive of projected source, paying **no** price for
integrating with the logarithmic density. We can separately add a
constant of integration.
-/

lemma price_project' (n) {y v} (h : Price v y) : Price v (project n y) := by
  have k := price_project n (show Price 0 (mon (-v) • y) by zprice [h])
  rw [(linear_project n).map_smul] at k
  zprice [k]

def fret (n : KS2) : Pol →ₗ[K] Pol :=
  ((linear_project n).mk' _).comp (linear_shore.mk' _)

lemma free_iff (n y) : Free n y ↔ fret n y = y :=
  ⟨fun h => h.project_shore, fun h => by rw [← h]; exact free_project _ _⟩

lemma Free.add {n y z} (h : Free n y) (k : Free n z) : Free n (y + z) := by
  rw [free_iff] at *
  rw [map_add, h, k]

lemma Score.free_dq {S} (hm : Score S T σ m) (ht : T.OK)
    (q θ) {x} (hx : x ∈ track T.r) (n) :
    Free n (m.dq q θ x n) := by
  rw [free_iff, Rail.dq, ← ((rail_time hm.stave ht hx θ n q).at_disc
    mem_disc_self).difZ_linear]
  exact congrArg (fun g => difZ g q 1) (funext fun u => (free_iff ..).mp (hm.free u θ hx n))

/-- Price-normalized initial goal. -/
abbrev paid : ℝ := 2 * coin

/-- Part of source assigned to a long leg; also approximate Ward consistency. -/
structure Debit (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M) : Prop where
  wire : Wire R.stage T σ f
  load : Load T paid f
  ward : Consistent R T σ f
  mute (d) : Mute T d f

lemma Debit.part (hf : Debit R T σ f) : Part R T σ f :=
  ⟨hf.wire, Load.mono hf.load (by price []), hf.ward⟩

lemma Debit.outside (hf : Debit R T σ f) (ht : T.OK) {x}
    (hx : x ∈ track T.r) (hb : ¬Broad T x) (q θ n) :
    f q θ x n = 0 := by
  have : ¬ ∀ d, Low (-rim) (T.short d x) := fun h => hb ⟨ht, hx, h⟩
  obtain ⟨d, h⟩ := not_forall.mp this
  exact hf.mute d hx (by zprice [h]) ..

def pitch (T : BandSpec) (σ : Dir) (x : K) :=
  ((σ.val / 2) * (a x)⁻¹) * b x * T.N⁻¹

/-- Integrand. -/
def stride (T : BandSpec) (σ : Dir) (f : Rail M) : Rail Pol :=
  fun q θ x n => pitch T σ x • project n (f q θ x n)

lemma stride_step {x} (hx : Broad T x) (σ f q θ n) :
    action σ x • stride T σ f q θ x n = project n (key T x • f q θ x n) := by
  rw [stride, smul_smul, (linear_project n).map_smul]
  congr 1
  unfold action pitch key
  field_simp [hx.live.aa, nz T]
  rw [Dir.val_sq, one_mul]

/-- Radial primitive with zero base value. -/
def path (T : BandSpec) (σ : Dir) (f : Rail M) : Rail Pol :=
  fun q => Channel.prim 0 (stride T σ f q)

/-- Transport solution, zero initial constant. -/
def line (T : BandSpec) (σ : Dir) (f : Rail M) :=
  (path T σ f).pre

lemma free_path (T σ f q θ x n) : Free n (path T σ f q θ x n) := by
  rw [free_iff, path, Channel.prim, map_integralZ]
  exact integralZ_congr (fun _ _ => (free_iff ..).mp ((free_project ..).smul _))

lemma free_line (T σ f q θ x n) : Free n (line T σ f q θ x n) := by
  rw [free_iff, line, Rail.pre, ← congrFun (lop_map _ _ _) q]
  exact congrArg (fun g => lop (-21) g q) (funext fun _ => (free_iff ..).mp (free_path ..))

namespace Debit

variable (hf : Debit R T σ f) (B : SetUp R T)
include hf B

lemma stride_ok : Stave R.stage T σ (stride T σ f) :=
  let l := B.lamp σ
  (l.scale (l.apply hf.wire.long (fun _ _ n => project n)
    (fun _ _ _ => linear_project _) (fun y => (l.const y).project))
    ((((l.const _).mul l.ai).mul (l.sin.mul l.cos)).mul (l.const _))).toStave

lemma stride_price {x} (hx : x ∈ track T.r) (q θ n) :
    Price paid (b x • stride T σ f q θ x n) := by
  by_cases hb : Broad T x
  · have e : b x * pitch T σ x = (σ.val / 2 * (a x)⁻¹) * key T x := by
      unfold pitch key
      karith
    rw [stride, smul_smul, e, mul_smul, ← (linear_project n).map_smul]
    zprice [price_project' n (hf.load hb q θ n), σ.price_val, hb.pa]
  rw [stride, hf.outside B.ht hx hb, (linear_project n).map_zero, smul_zero, smul_zero]
  exact .zero

lemma stride_even {x} (hx : x ∈ track T.r) (q θ n) :
    stride T σ f q θ x (-n) = stride T σ f q θ x n := by
  rw [stride, stride]
  by_cases hb : Broad T x
  · rw [(hf.wire.fair q θ hb.main).even, project_rev]
  simp only [hf.outside B.ht hx hb, (linear_project _).map_zero]

omit hf B in lemma depth_lift {S} (hm : Stave S T σ m) (q θ n) :
    LiftsOn (fun x => m q θ x n) (track T.r) :=
  hm.lifts.comp (.pair (.const q) (.pair (.const θ) (.pair .id (.const n))))
    (fun _ hx => ⟨trivial, hx⟩)

lemma path_ok : Stave R.stage T σ (path T σ f) :=
  (hf.stride_ok B).prim B.hs B.ht .center

lemma path_price {x} (hx : x ∈ track T.r) (q θ n) :
    Price paid (path T σ f q θ x n) :=
  (hf.stride_ok B).price_prim B.hs B.ht q θ n
    (fun _ hy => hf.stride_price B hy q θ n) _ track_zero _ hx

lemma path_even {x} (hx : x ∈ track T.r) (q θ n) :
    path T σ f q θ x (-n) = path T σ f q θ x n := by
  refine integralZ_congr (fun y hy => hf.stride_even B
    (track_ord.uIcc_subset track_zero hx ((boxZ_set_k ..) ▸ hy)) ..)

lemma line_score : Score R.stage T σ (line T σ f) where
  stave := (hf.path_ok B).pre B.hs B.ht
  free _ _ _ _ _ := free_line ..
  even q θ _ hx n := by
    simp only [line, Rail.pre]
    exact congrArg (fun g => lop (-21) g q) (funext fun u => hf.path_even B hx u θ n)
  price q θ _ hx n := by
    simp only [line, Rail.pre]
    exact (lop_price ((hf.path_ok B).lifts_q θ _ hx n)
      (fun r _ => hf.path_price B hx r θ n)).mono (by price [])

end Debit

/-! ## Adding a ringing tail -/

/-- Tails in circulation. -/
abbrev Ring (R : Radio) (T : BandSpec) (t : Tail) : Prop :=
  Ringing R.P.p T coin t

def echoRail (t : Tail) : Rail Pol :=
  fun q _ _ => t q

def endnote (d : Dock) (m : Rail Pol) : Tail :=
  fun q => m q 0 d.home

lemma home_track {v} (d : Dock) : d.home ∈ track v :=
  match d with
  | .center => track_zero
  | .wall => track_wall

lemma home_outer (P : Echo.Plan) (d : Dock) : d.home ∉ Channel.middle P :=
  match d with
  | .center => (Channel.center_zero P).not_middle
  | .wall => (Channel.edge_wall P).not_middle

lemma Score.endnote (hm : Score R.stage T σ m) (d) : Ring R T (endnote d m) where
  even _ _ := hm.even _ _ (home_track d) _
  symm _ _ := (hm.free _ _ (home_track d) _).symm
  normal _ _ := (hm.free _ _ (home_track d) _).normal
  trace _ _ := (hm.free _ _ (home_track d) _).trace
  lifts := hm.stave.lifts.comp
    (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair ((LiftsOn.const d.home).pair LiftsOn.id.snd)))
    (fun _ _ => ⟨trivial, home_track d⟩)
  angle q _ := (hm.stave.cool q).angle _ (home_track d) (home_outer _ _) _ _
  band _ := hm.stave.string _ _ (home_track d) _
  price _ _ := hm.price _ _ (home_track d) _

/-- Neutrality: phase drops out at an endpoint. -/
lemma Score.read_end (hm : Score R.stage T σ m) (d : Dock) (q θ n) :
    m q θ d.home n = Leg.endnote d m q n :=
  (hm.stave.cool q).neutral _ (home_track d) (home_outer _ _) _ _ _

lemma Score.add {S} {g : Rail Pol} (hf : Score S T σ m) (hg : Score S T σ g)
    (hs : S.OK) (ht : T.OK) : Score S T σ (m + g) where
  stave := hf.stave.add hg.stave hs ht
  even _ _ _ hx _ := congrArg₂ (· + ·) (hf.even _ _ hx _) (hg.even _ _ hx _)
  free _ _ _ hx _ := (hf.free _ _ hx _).add (hg.free _ _ hx _)
  price _ _ _ hx _ := (hf.price _ _ hx _).add (hg.price _ _ hx _)

lemma Score.smul {S} (hf : Score S T σ m) (hs : S.OK) (ht : T.OK)
    {c : K} (hc : Price 0 c) : Score S T σ (c • m) where
  stave := hf.stave.linear hs ht (LinearMap.lsmul _ _ c)
  even q θ _ hx n := congrArg (c • ·) (hf.even q θ hx n)
  free q θ _ hx n := (hf.free q θ hx n).smul _
  price q θ _ hx n := (hc.smul (hf.price q θ hx n)).mono (by simp)

variable {t : Tail}

lemma Ring.rail (h : Ring R T t) (B : SetUp R T) (σ) :
    Score R.stage T σ (echoRail t) where
  stave := .angular B.hs B.ht h.lifts h.band h.price h.angle
  even q _ _ _ n := h.even q n
  free q _ _ _ n := ⟨h.symm q n, h.normal q n, h.trace q n⟩
  price q _ _ _ n := h.price q n

namespace SetUp
variable (B : SetUp R T)
include B

lemma ring_add {u} (a : Ring R T t) (b : Ring R T u) :
    Ring R T (t + u) :=
  ((a.rail B .plus).add (b.rail B .plus) B.hs B.ht).endnote .center

lemma ring_smul (h : Ring R T t) {c : K} (hc : Price 0 c) :
    Ring R T (c • t) :=
  ((h.rail B .plus).smul B.hs B.ht hc).endnote .center

lemma ring_neg (h : Ring R T t) : Ring R T (-t) := by
  simpa using B.ring_smul h Price.one.neg

lemma ring_sub {u} (a : Ring R T t) (b : Ring R T u) : Ring R T (t - u) := by
  rw [sub_eq_add_neg]
  exact B.ring_add a (B.ring_neg b)

end SetUp

/-- Amplitude with chosen integration constant. -/
def chart (T : BandSpec) (σ : Dir) (f : Rail M) (t : Tail) :=
  line T σ f + echoRail t

namespace Debit

variable (hf : Debit R T σ f) (B : SetUp R T)
include hf B

lemma score (a : Ring R T t) : Score R.stage T σ (chart T σ f t) :=
  (hf.line_score B).add (a.rail B _) B.hs B.ht

lemma dq_chart (a : Ring R T t) (q θ) {x} (hx : x ∈ track T.r) (n) :
    (chart T σ f t).dq q θ x n =
      path T σ f q θ x n + difZ (fun q => t q n) q 1 := by
  have l := (hf.line_score B).stave
  have e := (a.rail B σ).stave
  calc
    _ = (line T σ f).dq q θ x n + difZ (fun q => t q n) q 1 :=
      ((rail_time l B.ht hx θ n q).at_disc mem_disc_self).difZ_add
        ((rail_time e B.ht hx θ n q).at_disc mem_disc_self) 1
    _ = _ := by rw [line, (hf.path_ok B).dq_pre B.ht B.lower _ _ _ hx]

lemma cue (a : Ring R T t) : Cued T σ f (chart T σ f t) := by
  intro x hx q θ n
  rw [← stride_step hx, Rail.dx]
  refine congrArg _ (HasDifZ.difZ ?_)
  have p : HasDifZ (fun y => path T σ f q θ y n) x 1 (stride T σ f q θ x n) :=
    hasDifZ_primitive (depth_lift (hf.stride_ok B) q θ n)
      (track_ord.uIcc_subset track_zero hx.track) ⟨_, track_stay hx.track⟩
  have da := p.add (HasDifZ.const (difZ (fun u => t u n) q 1))
  rw [add_zero] at da
  exact da.congr ⟨T.r, fun _ hy => (hf.dq_chart B a _ _ (track_stay hx.track hy) n).symm⟩

omit hf in lemma muted_interval {x d} (hx : x ∈ track T.r)
    (hp : Price (-rim) (T.short d x)) {y} (hy : y ∈ Set.uIcc d.home x) :
    Price (-rim) (T.short d y) := by
  have sx := track_sector (r₀ B.ht) hx
  have sy := track_sector (r₀ B.ht) (track_ord.uIcc_subset (home_track d) hx hy)
  cases d
  · change y ∈ Set.uIcc 0 x at hy
    have p : |y| ≤ |x| := by
      rw [abs_le]
      rcases Set.mem_uIcc.mp hy with ⟨h, k⟩|⟨h, k⟩ <;> constructor <;>
        karith [h, k, le_abs_self x, neg_le_abs x]
    rw [BandSpec.short] at hp ⊢
    zprice +sign [hp, p, val_rho sx, val_rho sy]
  · change y ∈ Set.uIcc wallAngle x at hy
    have p : |depth y| ≤ |depth x| := by
      rw [abs_le]
      unfold depth
      rcases Set.mem_uIcc.mp hy with ⟨h, k⟩|⟨h, k⟩ <;> constructor <;>
        karith [h, k, le_abs_self (wallAngle - x), neg_le_abs (wallAngle - x)]
    rw [BandSpec.short] at hp ⊢
    zprice +sign [hp, p]

/-- No movement all along a muted region. -/
lemma path_constant {x d} (hx : x ∈ track T.r) (hp : Price (-rim) (T.short d x)) (q θ n) :
    path T σ f q θ x n = path T σ f q θ d.home n := by
  let j := fun y => stride T σ f q θ y n
  have e : integralZ (boxZ d.home x) j = 0 := by
    rw [← integralZ_zero (μ := boxZ d.home x)]
    refine integralZ_congr fun y hy => ?_
    rw [boxZ_set_k] at hy
    change stride _ _ _ _ _ _ _ = 0
    rw [stride, hf.mute d (track_ord.uIcc_subset (home_track d) hx hy)
      (muted_interval B hx hp hy), (linear_project _).map_zero, smul_zero]
  change integralZ (boxZ 0 x) j = integralZ (boxZ 0 d.home) j
  rw [← boxZ_add_k (b := d.home), e, add_zero]
  exact (depth_lift (hf.stride_ok B) q θ n).mono
    (Set.union_subset (track_ord.uIcc_subset track_zero (home_track d))
      (track_ord.uIcc_subset (home_track d) hx))

lemma line_constant {x d} (hx : x ∈ track T.r) (hp : Price (-rim) (T.short d x)) (q θ n) :
    line T σ f q θ x n = endnote d (line T σ f) q n := by
  rw [← (hf.line_score B).read_end d q θ n, line, Rail.pre, Rail.pre]
  exact congrArg (fun g => lop (-21) g q) (funext fun u => hf.path_constant B hx hp u θ n)

lemma chart_mute (d) : Mute T d (chart T σ f (-endnote d (line T σ f))) := by
  intro x hx hp q θ n
  change line T σ f q θ x n + -_ = _
  rw [hf.line_constant B hx hp, add_neg_cancel]

end Debit

/-! ## Leg tiles

On a middle and two end tiles, we use three solutions, differing in
their leading TT waves only by constants of integration. We require
the end-tile solution to vanish near the respective end. The
discrepancy between middle and end is given to leading order by a
tail, to match to a short-scale solution.
-/

structure Pass (R : Radio) (T : BandSpec) (σ : Dir) (f h : Rail M) : Prop where
  wire : Wire R.stage T σ h
  amp : Amp T coin h
  solves : Holds R T σ h f

theorem Played.pass (g : Played R T σ f m h) : Pass R T σ f h := by
  refine ⟨g.wire, ?_, g.solves⟩
  simpa using (g.close.mono (by price [])).add g.score.amp

structure Tiles where
  mid : Rail M
  ankle : Dock → Rail M

/-- Major + complementary answers on all three tiles, matching via the tails. -/
structure Traverses (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M)
    (tails : Dock → Tail) (tiles : Tiles) : Prop where
  mid : Pass R T σ f tiles.mid
  ankle (d) : Pass R T σ f (tiles.ankle d)
  mute (d) : Mute T d (tiles.ankle d)
  gap (d) : Amp T gem (tiles.mid - tiles.ankle d - plain T (echoRail (tails d)))

/-- Free shift of the transport tail from one end to the other. -/
def deltaTail (T : BandSpec) (σ : Dir) (f : Rail M) :=
  endnote .wall (line T σ f) - endnote .center (line T σ f)

lemma Debit.shift (hf : Debit R T σ f) (B : SetUp R T) :
    Ring R T (deltaTail T σ f) :=
  B.ring_sub ((hf.line_score B).endnote _) ((hf.line_score B).endnote _)

lemma plain_sub (T) (m n) : plain T (m - n) = plain T m - plain T n := by
  funext q θ x y
  simp only [plain, Pi.sub_apply, linear_shore.map_sub, smul_sub]

lemma Played.gap {k n} (a : Played R T σ f m h) (b : Played R T σ f n k) :
    Amp T gem (h - k - plain T (m - n)) := by
  rw [plain_sub, sub_sub_sub_comm]
  exact a.close.sub b.close

lemma Harmony.tiles (B : Harmony R T) (hf : Debit R T σ f)
    {tails : Dock → Tail}
    (c : Ring R T (tails .center))
    (w : tails .wall = tails .center + deltaTail T σ f) :
    ∃ tiles, Traverses R T σ f tails tiles := by
  let b := B.toSetUp
  let e (d) := endnote d (line T σ f)
  let r (d) : Ring R T (e d) := (hf.line_score b).endnote d
  have solve {t} (h : Ring R T t) := B.start hf.part (hf.score b h) (hf.cue b h)
  obtain ⟨mid, a⟩ := solve (b.ring_sub c (r .center))
  choose ankle k using (fun d => solve (b.ring_neg (r d)))
  refine ⟨⟨mid, ankle⟩, a.pass, fun d => (k d).pass,
    fun d => (k d).mute d (hf.mute d) (hf.chart_mute b d), fun d => ?_⟩
  have eq : tails d = (tails .center - e .center) - -e d := by
    cases d
    · abel
    · rw [w]
      change _ + (e .wall - e .center) = _
      abel
  have q := a.gap (k d)
  rw [chart, chart, add_sub_add_left_eq_sub] at q
  rw [eq]
  exact q

/-- The tails we require from a leg, given center and wall forced data
and center and wall free incoming data. The outgoing law reverses the
sign at center, keeps the sign at wall. -/
def ports (c w i j : Tail) : Dir → Dock → Tail
  | .minus, .center => i
  | .plus, .center => c - i
  | .plus, .wall => j
  | .minus, .wall => j + w

lemma SetUp.port (B : SetUp R T) {c w i j} (hc : Ring R T c) (hw : Ring R T w)
    (hi : Ring R T i) (hj : Ring R T j) (σ d) :
    Ring R T (ports c w i j σ d) := by
  cases σ <;> cases d <;> simp only [ports]
  all_goals first | assumption | exact B.ring_add hj hw | exact B.ring_sub hc hi

/-- Choose incoming data keeping ports consistent along each leg.
Return multiplier −1. -/
lemma SetUp.scatter (B : SetUp R T) {c w : Tail} {δ : Dir → Tail}
    (hc : Ring R T c) (hw : Ring R T w) (hδ : ∀ σ, Ring R T (δ σ)) :
    ∃ i j, Ring R T i ∧ Ring R T j ∧
      ∀ σ, ports c w i j σ .wall = ports c w i j σ .center + δ σ := by
  let u := (c + w) + (δ .plus - δ .minus)
  let i := (2⁻¹ : K) • u
  have two : i + i = u := by
    rw [← two_smul K]
    exact smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0) u
  have hi := B.ring_smul (c := (2⁻¹ : K))
    (B.ring_add (B.ring_add hc hw) (B.ring_sub (hδ .plus) (hδ .minus))) (by zprice [])
  refine ⟨i, c - i + δ .plus, hi, B.ring_add (B.ring_sub hc hi) (hδ .plus), ?_⟩
  rintro (_|_) <;> simp only [ports]
  calc c - i + δ .plus + w
    _ = u - i + δ .minus := by dsimp only [u]; abel
    _ = _ := by rw [← two, add_sub_cancel_right]

/-- Long-leg solver with arbitrary forced tails. -/
theorem Harmony.broadcast (B : Harmony R T) {f : Dir → Rail M} {c w : Tail}
    (hf : ∀ σ, Debit R T σ (f σ)) (hc : Ring R T c) (hw : Ring R T w) :
    ∃ i j, Ring R T i ∧ Ring R T j ∧
      ∃ tiles : Dir → Tiles, ∀ σ, Traverses R T σ (f σ) (ports c w i j σ) (tiles σ) := by
  obtain ⟨i, j, hi, hj, h⟩ := B.scatter hc hw (fun σ => (hf σ).shift B.toSetUp)
  choose t ht using fun σ => B.tiles (hf σ) (B.port hc hw hi hj σ _) (h σ)
  exact ⟨i, j, hi, hj, t, ht⟩

end

/-!
# Reading the front

We verify the optical hypotheses used by the leg solver. First, metric
prices. We use the stain estimate, comparison with the regular filling,
and slow widths from payload. The metric shift from the reference front
to the offset `q` costs little, *even at the precision of the principal
term*.
-/

open ZoomCalc Wave Wave.Lab Ext
open Echo.Rays (Dir)
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom]
variable {T : BandSpec} {S : Stage} {σ : Dir}
variable {x : K}

-- Internal lemmas

set_option linter.unusedSectionVars false

lemma bg (t n) (hx : x ∈ sector) : kBg (pt t x n) = g x := by
  simp only [kBg, factor_pt _ _ hx, g, diag]
  congr 1
  funext i
  cases i using Fin.cases
  · rfl
  · simp; rfl

variable [KmanTheory]

lemma Broad.empty_lens (h : Broad T x) (t n) : Lens 0 0 (pt t x n) emptyLab where
  hol := by
    have a : Hol kBg (disc 0 (pt t x n)) :=
      tightZ_kBg.hol.mono fun _ hy => ⟨_, tube (h.shell ..), hy⟩
    refine a.congr fun y hy => ?_
    have hx : angleAt y ∈ Pulse.sector := by
      have v := val_angleAt_sub y (pt t x n)
      rw [h.ang] at v
      exact sector_stay h.sector (show High 0 _ by zprice [hy, v])
    rw [emptyLab, ← bg (y 0) (dirAt y) hx, pt_at]
  bound _ _ := price_g _

variable [ArcTheory] [ElemTheory] [GlyphTheory]

namespace Broad

variable (h : Broad T x) (hs : S.OK)
include h hs

lemma readGlyph {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Rail A} (hf : Glyph S.P S.Q S.w σ f)
    (θ t n) {q : KV 4 → K}
    (hq : Hol q (disc (pad x) (pt t x n)))
    (pq : ∀ y ∈ disc (pad x) (pt t x n), High 0 (q y)) :
    Hol (fun y => f (q y) θ (angleAt y) (dirAt y)) (disc (pad x) (pt t x n)) :=
  (hf.hol_far hs.good 0 Price.zero θ _ (h.far _) n).comp
    (hq.pair ((Hol.const θ).pair ((h.hol_x ..).pair (h.hol_n ..))))
    fun y hy => ⟨show High 0 (q y - 0) by simpa using pq _ hy, mem_kBall,
      relBall_anti (by price []) (h.angle_rel hy),
      kBall_anti (by price [hs.good.tier.2]) (h.dir_move hy)⟩

lemma phase (σ θ t n) : Hol (ru S σ θ) (disc (pad x) (pt t x n)) :=
  (Hol.id.apply 0).sub (h.readGlyph hs (hs.glyph σ) θ t n (Hol.const 0)
    (fun _ _ => High.zero))

lemma glass (σ : Dir) (θ n) :
    Price (s 570) (S.G.face σ θ x n - σ.val * x) :=
  hs.price _ _ _ _ h.main.track

lemma field {m : LabTen} (hm : Linseed S m)
    (σ : Dir) (θ t n) (ht : High (c 165) (t - σ.val * x)) :
    Hol (stamp S.ν m θ) (disc (pad x) (pt t x n)) := by
  let d := mon (c 165)
  refine (h.readGlyph hs (hm.stretch σ) θ t n
    ((Hol.const d⁻¹).mul (h.phase hs σ θ t n)) ?_).congr fun y _ => ?_
  swap
  · dsimp only [d]
    rw [Stage.pull, Stage.on, ← mul_assoc, mul_inv_cancel₀ (mon_pos _).ne',
        one_mul, ru, add_sub_cancel, pt_at]
  · intro y hy
    have e : High (c 165) (ru S σ θ y) := by
      have v := (h.move hy).1.glass hs σ θ (dirAt y)
      have dy : High (pad x) (y 0 - t) := high_pi_iff.mp (mem_disc.mp hy) 0
      refine (dy.mono (by price [h.span])).sub_trans (ht.sub_trans ?_)
      refine High.sub_symm (v.high (by price []) |>.sub_trans ?_)
      rw [← mul_sub]; zprice [σ.price_val, h.angle_move hy, h.span]
    dsimp only [d]; zprice [e]

end Broad

lemma Spot.hot (r : Spot S T σ) : High (c 165) (r.time - σ.val * r.x) := by
  rw [time, add_sub_right_comm]
  refine ((r.here.glass r.ok σ _ _).high (by price [])).add ?_
  zprice [r.fast, r.band.buffer.2, pN T, r.band.high]

variable [Tidy] [Solo] [Kiosk.Feedback] [BoxTheory]
variable {R : Radio}

/-- Compact metric of the regular filling at the reference front. -/
def cloud (R : Radio) (σ : Dir) : Channel.Field M :=
  fun θ x n => R.stage.on R.reg θ (R.stage.G.face σ θ x n) x n

lemma Broad.gdet (h : Broad T x) : Low 0 (g x).det := by
  rw [det_g]; zprice [h.pa]

lemma Broad.extra_pos (h : Broad T x) : 0 < extra T x := by price [h.span]

namespace SetUp

variable (B : SetUp R T)
include B

lemma stain (h : Broad T x) (θ t n) :
    Price (s 469 + T.r - α x)
      (R.stage.on R.g θ t x n - R.stage.on R.reg θ t x n) := by
  have p := B.test.payload.light θ t x n (h.far _)
  rw [Stage.stain, bodyR] at p
  zprice [p, h.prho, margin B.ht]

lemma clear (h : Broad T x) (θ t n) :
    PA (s 570) (R.stage.on R.reg θ t x n) (g x) := by
  refine PA.mkRight (by price []) (price_g _) ?_
  rw [← bg t n h.sector]
  exact B.test.payload.close θ t x n (B.hs.good.far_sub (h.far _))

lemma blue (h : Broad T x) (θ t n) :
    PA (s 469) (R.stage.on R.g θ t x n) (g x) :=
  PA.mkRight (by price []) (price_g _)
    (((B.stain h θ t n).mono (by price [h.span])).sub_trans ((B.clear h θ t n).diff.mono (by price [])))

lemma cloudPA (h : Broad T x) (σ θ n) :
    PA gem (cloud R σ θ x n) (g x) :=
  (B.clear h ..).mono (by price [])

lemma cloudDet (h : Broad T x) (σ θ n) :
    Low 0 (cloud R σ θ x n).det :=
  (B.cloudPA h σ θ n).det.low (by price []) h.gdet

variable [Portal] [HearTheory] [PayloadTheory] [ParcelTheory]

lemma slow : Linseed R.stage R.g :=
  B.stock.linseed B.test.full

lemma timed (h : Broad T x) (θ t n) :
    Lens (c 160) (s 469) t (fun u => R.stage.on R.g θ u x n - g x) :=
  ⟨(B.slow.time θ _ _ (gate_sub_sea (h.shell t n))).sub (.const _),
    fun _ _ => (B.blue h ..).diff⟩

/-- Comparison with the front at principal-symbol precision. -/
lemma extraPA (r : Spot R.stage T σ) :
    PA (extra T r.x) (r.val R.g) (cloud R σ r.θ r.x r.n) := by
  refine PA.mkRight r.here.extra_pos.le (B.cloudPA r.here ..).left ?_
  let t := R.stage.G.face σ r.θ r.x r.n
  have p : Price (T.r - T.β) (r.time - t) := by
    rw [Spot.time, add_sub_cancel_left]; zprice [pN T, r.fast]
  have l := B.timed r.here r.θ t r.n
  have e := l.hol.price_sub_disc l.bound
    (p.high (by price [B.ht.buffer.2, B.ht.high])) mem_disc_self p
  rw [sub_sub_sub_cancel_right] at e
  exact (e.mono (by price [r.here.span, B.ht.buffer.2])).sub_trans
    ((B.stain r.here r.θ t r.n).mono (by price [r.here.span]))

variable (r : Spot R.stage T σ)

lemma point (y) (hy : y ∈ disc (pad r.x) r.u) :
    PA (s 469) (r.line R.g y) (emptyLab y) := by
  have h := B.blue (r.here.move hy).1 r.θ (y 0) (dirAt y)
  rw [Stage.on, pt_at] at h
  exact h

lemma lens : Lens (pad r.x) 0 r.u (r.line R.g) :=
  ⟨r.here.field B.hs B.slow σ _ _ _ r.hot,
    fun _ hy => (B.point r _ hy).left⟩

lemma haze : Lens (pad r.x) (s 469) r.u (r.line R.g - emptyLab) :=
  ⟨(B.lens r).hol.sub ((r.here.empty_lens r.time r.n).narrow (by price [r.here.span])).hol,
    fun _ hy => (B.point r _ hy).diff⟩

lemma metric : Metric (r.world R.g).A :=
  scene_metric (B.fit.symm _ _ r.shell) (B.test.det _ _ r.shell).low

lemma beside : Beside eps (K.sin r.x) (r.world R.g).A r.blank.A := by
  have l : Lens 0 0 r.u emptyLab := r.here.empty_lens ..
  refine Leg.beside (by price []) ((lens_z r.shell).weighted (Price.sin _) ?_) ?_
  · rw [r.z]
    exact (B.haze r).compare l.germ
      (l.near r.here.pb.price le_rfl (by price [r.here.span]))
      r.here.pb.price (by price []) (by price []) (by price [])
  · rw [emptyLab, Spot.u, r.here.ang]; exact r.here.gdet

end SetUp

variable [Channel.Theory] [ParcelTheory] [TidyTheory] [Channel.Transfer]

lemma Lamp.C.tilt {l : Lamp S T σ} {v : Channel.Field (KV 3)}
    (hv : l.C v) (d ω) :
    l.C (fun θ x n => Collar.tilt d ω (v θ x n)) := by
  have s (i) : l.C (fun θ x n => -Collar.spin ω (v θ x n) i) := by
    have c (i) : l.C (fun θ x n => v θ x n i) := Channel.Color.apply hv i
    fin_cases i <;> simp [Collar.spin, -neg_sub] <;>
      exact (((l.const _).mul (c _)).sub ((l.const _).mul (c _))).neg
  apply Channel.Color.matrix; intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.tilt, Collar.block] <;> first | exact s _ | exact l.const _

lemma Lamp.bg (l : Lamp S T σ) (ν : Speed) :
    l.C (fun θ x n => S.on (bgT ν) θ (S.G.face σ θ x n) x n) := by
  have r : l.C (fun _ x n => (rho x / 2) • n.val) := by
    simp only [div_eq_mul_inv]; exact (l.rad.mul (l.const _)).smul l.dir
  have t := r.tilt ν.d0 ν.Ω
  refine ((t.transp.mm l.stereo).mm t).congr (fun θ x hx n => ?_)
  have e : Collar.tail (pt (S.G.face σ θ x n) x n) = (rho x / 2) • n.val :=
    show ksp _ = _ from ksp_ktx ..
  rw [← Leg.bg (S.G.face σ θ x n) n (track_sector (r₀ l.ht) hx), ← e]
  rfl

namespace SetUp

variable (B : SetUp R T)
include B

lemma lovelyReg : Lovely R.reg := by
  have h : FitG R.σ 0 R.reg :=
    (TidyTheory.fill B.ok.enabled.toBaseDoor.openDoor).metric.ready.toFitG
  have i : shell gate 1 ⊆ shell 0 1 := fun _ hx => ⟨krad_nonneg _, hx.2⟩
  exact .make (fun _ _ hx => h.symm _ _ (i hx)) (fun _ _ _ hx => h.invt _ _ _ (i hx))

lemma fairCloud (σ θ) (hx : Main x) : Fair (cloud R σ θ x) := by
  constructor
  · intro n
    exact (B.lovelyReg.on R.stage θ _ hx).symm _
  · intro n
    unfold cloud
    rw [B.face _ _ hx]
    exact (B.lovelyReg.on R.stage θ _ hx).even _

lemma coolFace (σ) : (B.lamp σ).C (R.stage.G.face σ) :=
  Channel.Cool.weaken (B.hs.cool σ) (by price [B.ht.high])

lemma coolCloud (σ) : (B.lamp σ).C (cloud R σ) := by
  have hf := (TidyTheory.fill B.ok.enabled.toBaseDoor.openDoor).metric.bulk
  have front := Channel.Transfer.restrict hf B.ok.enabled.valid B.hs.good.good
    B.hs.rate (B.coolFace σ) (by price [B.ht.high, B.ok.ceiling]) (w := s 570)
    (by price [B.ok.ceiling]) (fun _ _ hx _ => B.hs.price _ _ _ _ (subset_kThick hx))
  let l := B.lamp σ
  have cool : l.C (fun θ x n =>
      R.stage.on (R.reg - bgT R.σ) θ (R.stage.G.face σ θ x n) x n) :=
    Channel.Color.congr front l.ready (fun θ x hx n => by
      rw [← rho_half_eq (track_sector (r₀ B.ht) hx)]; rfl)
  refine (cool.add (l.bg R.σ)).congr fun θ x _ n => ?_
  change cloud R σ θ x n - _ + _ = _
  exact sub_add_cancel _ _

end SetUp

/-! ## Momentum -/

open WGeo

/-- Spherical gradient of the phase front. -/
def slope (S : Stage) (σ : Dir) : Channel.Field (KV 3) :=
  fun θ x n => KS2.grad (S.G.face σ θ x) n

/-- Spatial differential, extended to the endpoint. -/
def tangent (S : Stage) (σ : Dir) : Channel.Field (KV 3) :=
  fun θ x n =>
    (a x * difZ (fun y => S.G.face σ θ y n) x 1) • n.val +
    a x • Channel.peelSin (slope S σ) θ x n

/-- Stamped momentum with spatially odd extension. -/
def beam (S : Stage) (σ : Dir) : Channel.Field (KV 4) :=
  fun θ x n => ktx 1 ((2⁻¹ : K) • (tangent S σ θ x (-n) - tangent S σ θ x n))

lemma beam_gauge (S σ θ x n) : beam S σ θ x n ⬝ᵥ time = 1 := by rw [time_pair]; rfl

lemma beam_rev (S σ θ x n) : beam S σ θ x (-n) = revV (beam S σ θ x n) := by
  rw [beam, beam, show - -n = n from Subtype.ext (neg_neg n.val), revV_ktx, ← smul_neg, neg_sub]

lemma conormal (S σ θ) (h : Broad T x) (n) :
    Glass.conormal (S.G.face σ θ) x n = ktx (-1) (tangent S σ θ x n) := by
  simp only [tangent, Channel.peelSin, ite_eq_right h.pos.ne', smul_smul, slope,
    Glass.conormal, a, Glass.radius, mul_inv_rev, inv_inv, div_eq_mul_inv]

namespace Lamp

variable (l : Lamp S T σ)

lemma C.cross {l : Lamp S T σ} {u v : Channel.Field (KV 3)}
    (hu : l.C u) (hv : l.C v) : l.C (fun θ x n => cross3 (u θ x n) (v θ x n)) := by
  have w (i j : Fin 3) : l.C (fun θ x n => u θ x n i * v θ x n j) :=
    C.mul (Channel.Color.apply hu i) (Channel.Color.apply hv j)
  apply Channel.Color.pi; intro i
  fin_cases i <;> simp [cross3] <;> exact (w _ _).sub (w _ _)

lemma slope_zero (hs : S.OK) (σ θ n) : slope S σ θ 0 n = 0 := by
  simp only [slope, KS2.grad, kRderiv, hs.start, difZ_const]
  funext i
  fin_cases i <;> simp [cross3]

lemma face : l.C (S.G.face σ) :=
  Channel.Cool.weaken (l.hs.cool σ) (by price [l.ht.high])

include l in
lemma bounded : Channel.Bounded (track T.r) (S.G.face σ) := by
  refine ⟨0, fun θ x hx n => ?_⟩
  have hx' := kThick_anti (show (c 160 : ℝ) ≤ T.r by price [l.ht.high]) hx
  simpa using ((l.hs.price σ θ x n hx').mono (by price [] : (0 : ℝ) ≤ s 570)).add
    (show Price 0 (σ.val * x) by
      zprice [σ.price_val, sector_price (track_sector (r₀ l.ht) hx)])

lemma slanted : l.C (slope S σ) := by
  have r : l.C (fun θ x n (i : Fin 3) => kRderiv i (S.G.face σ θ x) n) :=
    Channel.Color.pi (Channel.Color.kRderiv l.face l.ready l.bounded)
  exact r.cross l.dir

lemma tangentCool : l.C (tangent S σ) :=
  ((l.aa.mul (Channel.Color.radialDeriv l.face l.wide.broad l.bounded)).smul l.dir).add
    (l.aa.smul (Channel.Color.peelSin l.slanted l.wide.broad
      (fun _ => slope_zero l.hs σ)))

lemma coolBeam : l.C (beam S σ) :=
  (l.const 1).tx ((l.const _).smul
    (C.sub (Channel.Color.antipode l.tangentCool l.ready) l.tangentCool))

end Lamp

lemma price_tangent (hs : S.OK) (σ θ) (h : Broad T x) (n) :
    Price (s 570) (tangent S σ θ x n - (a x * σ.val) • n.val) := by
  rw [tangent, add_sub_right_comm, ← sub_smul, ← mul_sub]
  refine Price.add ?_ ?_
  · zprice [hs.radial σ θ _ n h.main.track, h.pa, KSph.exactPrice_val n]
  · rw [Channel.peelSin, ite_eq_right h.pos.ne', slope]
    zprice [hs.angular σ θ x n h.main.track, h.px, h.psin, h.pa]

lemma price_conormal (hs : S.OK) (σ θ) (h : Broad T x) (n) :
    Price (s 570)
      (-Glass.conormal (S.G.face σ θ) x n - p σ x n) := by
  rw [conormal _ _ _ h, p]
  intro i
  cases i using Fin.cases with
  | zero =>
    change Price _ (- -1 - (1 : K))
    rw [neg_neg, sub_self]; exact .zero
  | succ i =>
    simp only [Pi.sub_apply, Pi.neg_apply, ktx_succ, neg_mul]
    rw [neg_smul, mul_comm σ.val, Pi.neg_apply, ← neg_sub_neg]
    simpa using (price_tangent hs σ θ h n i).neg

variable [Portal] [HearTheory] [PayloadTheory]

structure InFocus (R : Radio) (T : BandSpec) : Prop where
  conormal {x : K} (h : Broad T x) (σ : Dir) (θ n) :
    beam R.stage σ θ x n = -Glass.conormal (R.stage.G.face σ θ) x n
  gradient {σ : Dir} (r : Spot R.stage T σ) :
    (r.world R.g).p = beam R.stage σ r.θ r.x r.n
  hess {σ : Dir} (r : Spot R.stage T σ) (i) :
    PA eps (K.sin r.x • (r.world R.g).dp i) (K.sin r.x • dp σ r.x r.n i)
  stereo {σ : Dir} (r : Spot R.stage T σ) : Stereo σ r.x r.n r.blank

def screen (R : Radio) (σ : Dir) : Face :=
  ⟨cloud R σ, beam R.stage σ⟩

namespace InFocus

variable (H : InFocus R T) (B : SetUp R T)
include H B

lemma close (h : Broad T x) (σ θ n) :
    PA gem (beam R.stage σ θ x n) (p σ x n) := by
  rw [H.conormal h]
  exact PA.mkRight (by price []) (price_p σ x n)
    ((price_conormal B.hs σ θ h n).mono (by price []))

lemma null (h : Broad T x) (σ θ n) :
    Price (extra T x) (SW.sq (cloud R σ θ x n)⁻¹ (beam R.stage σ θ x n)) := by
  rw [H.conormal h, SW.sq, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    cloud, Stage.on, pt, rho_half_eq h.sector]
  exact (B.ok.era.residual σ θ x n h.main.glass h.pos.ne').mono
    (by price [margin B.ht, h.span])

theorem framed (σ) : Framed R T σ (screen R σ) where
  coolG := B.coolCloud σ
  coolP := (B.lamp σ).coolBeam
  evenG θ _ := B.fairCloud σ θ
  evenP _ _ _ _ := beam_rev ..
  gauge _ _ _ _ := beam_gauge ..
  closeG θ _ h := B.cloudPA h σ θ
  closeP θ _ h := H.close B h σ θ
  focus r := by
    have l := B.cloudDet r.here σ r.θ r.n
    exact {
      phase := (H.gradient r).symm
      setup := by
        rw [H.gradient]
        exact ⟨(B.fairCloud σ _ r.here.main).symm _,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr l.ne_zero), beam_gauge ..⟩
      g := B.extraPA r
      u := (B.extraPA r).inverse r.here.extra_pos l
      null := by rw [H.gradient]; exact H.null B r.here σ r.θ r.n }

theorem rig : Rig R T where
  toSetUp := B
  eye {σ} r := by
    have mom : PA gem (r.world R.g).p (p σ r.x r.n) :=
      (H.gradient r).symm ▸ H.close B r.here ..
    exact {
      stereo := H.stereo r
      phase := (r.here.phase r.ok ..).at_disc mem_disc_self
      lens := B.lens r
      mom := mom
      twin := ⟨by price [], r.here.psin.ne_zero, Price.sin _,
        mul_ne_zero (nz _) r.here.pcos.ne_zero,
        by
          rw [show _ * tuneFreq T r.x = loud T r.x by unfold tuneFreq loud b; karith]
          exact r.here.large.mono (by price []),
        B.metric r, B.beside r, mom.mono (by price []), H.hess r⟩ }

end InFocus

/-! ## Differential readings -/

open Filter

namespace Broad
variable (h : Broad T x) (t : K) (n : KS2)
include h

lemma rad : krad (space (pt t x n)) = K.sin x / a x :=
  (krad_pt t n h.sector h.pos).trans (rho_half_eq h.sector)

lemma sp : space (pt t x n) ≠ 0 := by
  intro e
  have w := h.rad t n
  rw [e, krad_zero] at w
  exact div_ne_zero h.live.sn h.live.aa w.symm

lemma fac : 2 / (1 + krad (space (pt t x n)) ^ 2) = a x := by
  rw [krad_sq]
  exact factor_pt t n h.sector

lemma faceHol (hs : S.OK) (σ θ) :
    Hol (Function.uncurry (S.G.face σ θ)) (kBall (pad x) (x, n)) :=
  ((hs.glyph σ).hol_far hs.good 0 Price.zero θ x (h.far _) n).comp
    ((Hol.const _).pair ((Hol.const _).pair Hol.id)) fun y hy => by
      obtain ⟨a, b⟩ := mem_kBall_prod.mp hy
      refine ⟨mem_kBall, mem_kBall, ?_, kBall_anti (by price [hs.good.tier.2, h.span]) b⟩
      rw [mem_relBall]
      have d : High (pad x) (y.1 - x) := a
      dsimp only
      zprice [d, h.px, h.span]

lemma force (hs : S.OK) (σ θ v) :
    HasDifZ (ru S σ θ) (pt t x n) v (v 0 - tangent S σ θ x n ⬝ᵥ space v) := by
  refine ((HasDifZ.id (x := pt t x n) (v := v)).apply 0).sub ((hasDifZ_polar (h.sp t n)
    (by rw [h.ang, h.dir]; exact h.faceHol n hs σ θ) v).congr_value ?_)
  rw [h.ang, h.dir, h.fac, h.rad]
  simp only [smul_eq_mul, ← grad_dot, tangent, Channel.peelSin, ite_eq_right h.pos.ne',
    slope, add_dotProduct, smul_dotProduct]
  rw [inv_div]
  karith

lemma impulse (hs : S.OK) (σ θ) :
    grad (ru S σ θ) (pt t x n) = -Glass.conormal (S.G.face σ θ) x n := by
  ext i
  rw [grad, D, (h.force t n hs σ θ _).difZ, conormal _ _ _ h]
  cases i using Fin.cases with
  | zero =>
    have a : space (Leg.dir 0) = 0 := by ext; simp [space, Leg.dir]
    simp [a]; rfl
  | succ i =>
    have a : space (Leg.dir i.succ) = Pi.single i 1 := by
      ext; simp [space, Leg.dir, Pi.single_apply]
    rw [a, dotProduct_single, mul_one]
    simp [Leg.dir, Ne.symm (Fin.succ_ne_zero _)]

lemma push (hs : S.OK) (σ θ) :
    Price (s 570) (grad (ru S σ θ) (pt t x n) - p σ x n) := by
  rw [h.impulse _ _ hs]
  exact price_conormal hs σ θ h n

end Broad

lemma pt_rev (t x n) : revV (pt t x n) = pt t x (-n) := by
  rw [pt, pt, revV_ktx, ← smul_neg]; rfl

namespace SetUp
variable (B : SetUp R T) (h : Broad T x)
include B h

lemma flip (σ θ t n) :
    ru R.stage σ θ (revV (pt t x n)) = ru R.stage σ θ (pt t x n) := by
  rw [pt_rev, ru, ru, h.ang, h.ang, h.dir, h.dir, B.face σ θ h.main]; rfl

/-- Differentiate inversion parity of the phase, on a broad leg. -/
lemma odd (σ θ n) :
    tangent R.stage σ θ x (-n) = -tangent R.stage σ θ x n := by
  ext i
  let v := ktx (0 : K) (Pi.single i 1)
  have d : HasDifZ revV (pt 0 x n) v (revV v) :=
    HasDifZ.id.linear (Matrix.mulVecLin _)
  have c := d.comp (g := ru R.stage σ θ)
    (pt_rev 0 x n ▸ (h.phase B.hs σ θ 0 (-n)).at_disc mem_disc_self)
  have e := (c.congr (g := ru R.stage σ θ) (by
    filter_upwards [disc_mem_nhdsZ (pad x)] with y hy
    rw [← pt_at y]
    exact B.flip (h.move hy).1 σ θ _ _)).difZ
  rw [(h.force _ _ B.hs σ θ _).difZ, pt_rev, (h.force _ _ B.hs σ θ _).difZ] at e
  simp only [v, revV_ktx, ktx_zero, show space = @ksp _ 3 by rfl, ksp_ktx,
    dotProduct_neg, dotProduct_single, mul_one, zero_sub, neg_neg] at e
  exact e.symm

lemma normal (σ θ n) :
    beam R.stage σ θ x n = -Glass.conormal (R.stage.G.face σ θ) x n := by
  rw [conormal _ _ _ h, beam, B.odd h]
  ext i
  cases i using Fin.cases
  · simp
  · simp only [Pi.neg_apply, ktx_succ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; karith

end SetUp

/-- The empty momentum in Cartesian coordinates. -/
def sky (σ : Dir) (y : KV 4) := p σ (angleAt y) (dirAt y)

namespace Broad

variable (h : Broad T x) (t : K) (n : KS2)
include h

lemma sky (σ) : sky σ (pt t x n) = p σ x n := by rw [Leg.sky, h.ang, h.dir]

lemma zeta : Set.EqOn kZ (fun y => K.cos (angleAt y)) (disc (pad x) (pt t x n)) :=
  fun y hy => by simpa [pt_at] using (h.move hy).1.z (y 0) (dirAt y)

lemma skyHol (σ) : Hol (Leg.sky σ) (disc (pad x) (pt t x n)) := by
  have nHol : Hol (fun y => (dirAt y).val) (disc (pad x) (pt t x n)) :=
    fun _ hf d => (h.hol_n t n hf d).ksph_val
  have zHol := ((lens_z (h.shell t n)).narrow (show 0 ≤ pad x by price [h.span])).hol.congr
    (h.zeta t n)
  apply hol_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact Hol.const _
  | succ i =>
    simp only [Leg.sky, p, ktx_succ]
    exact ((Hol.const _).mul ((Hol.const _).add zHol)).mul (nHol.apply i)

lemma hazeD (hs : S.OK) (σ θ j) :
    Lens (pad x) (s 570) (pt t x n) (D j (ru S σ θ) - (Leg.sky σ · j)) :=
  ⟨((h.phase hs σ θ t n).hol_difZ_const (.disc _ _) _).sub ((h.skyHol t n σ).apply j),
    fun y hy => by
      have p := (h.move hy).1.push (y 0) (dirAt y) hs σ θ
      rw [pt_at] at p
      exact p j⟩

lemma dx (v) : HasDifZ angleAt (pt t x n) v (a x * (n.val ⬝ᵥ space v)) := by
  rw [← h.fac t n]
  refine (hasDifZ_angleAt (h.sp t n) v).congr_value ?_
  rw [h.dir, mul_div_right_comm]

lemma dz (v) : HasDifZ kZ (pt t x n) v (-K.sin x * (a x * (n.val ⬝ᵥ space v))) := by
  have d := (h.dx t n v).cos
  rw [h.ang] at d
  refine d.congr ?_
  filter_upwards [disc_mem_nhdsZ (pad x)] with y hy
  exact (h.zeta t n hy).symm

lemma da (v) : HasDifZ (fun y => a (angleAt y)) (pt t x n) v
    (-K.sin x * (a x * (n.val ⬝ᵥ space v))) := by
  have d := (HasDifZ.const 1).add (h.dx t n v).cos
  rw [h.ang, zero_add] at d; exact d

lemma dn (v) : HasDifZ (fun y => (dirAt y).val) (pt t x n) v
    ((a x / K.sin x) • (space v - (n.val ⬝ᵥ space v) • n.val)) := by
  simpa only [h.rad, inv_div, h.dir] using hasDifZ_dirAt (h.sp t n) v

omit h in
lemma dir_zero : space (Leg.dir 0) = 0 := by ext; simp [space, Leg.dir]

omit h in
lemma dir_succ (i : Fin 3) : space (Leg.dir i.succ) = Pi.single i 1 := by
  ext; simp [space, Leg.dir, Pi.single_apply]

lemma dSky (σ i j) :
    K.cos x * D i (Leg.sky σ · j) (pt t x n) = dp σ x n i j := by
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases <;> simp [Leg.sky, p, D, difZ_const, dp]
  | succ j =>
    have d := (((HasDifZ.const (-σ.val)).mul (h.da t n (Leg.dir i))).mul ((h.dn t n _).apply j)).difZ
    simp only [Leg.sky, p, ktx_succ, Pi.smul_apply, smul_eq_mul, D, d, h.dir, h.ang]
    cases i using Fin.cases with
    | zero => simp [dir_zero, dp]
    | succ i =>
      simp only [dir_succ, dotProduct_single, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, dp, Fin.cons_succ, ktx_succ, eq_comm (a := j) (b := i)]
      karith

lemma paid (σ i) : Price 0 (K.sin x • dp σ x n i) := by
  cases i using Fin.cases with
  | zero => simp [dp]
  | succ i =>
    intro j
    cases j using Fin.cases with
    | zero => simp [dp]
    | succ j =>
      simp only [dp, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ktx_succ]
      split <;> zprice [h.pa, h.psin, h.pcos, h.span, σ.price_val, KSph.price_zero n i,
        KSph.price_zero n j]

lemma hess (hs : S.OK) (σ θ i) :
    PA eps (K.sin x • K.cos x • hess (ru S σ θ) (pt t x n) i) (K.sin x • dp σ x n i) := by
  refine PA.mkRight (by price []) (h.paid n σ i) ?_
  intro j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Leg.hess, Matrix.of_apply]
  rw [← h.dSky t, ← mul_sub, ← mul_sub, ← D_sub
    (D_hol ((h.phase hs σ θ t n).at_disc mem_disc_self) _)
    (((h.skyHol t n σ).apply j).at_disc mem_disc_self)]
  zprice [h.psin, h.pcos, ((h.hazeD t n hs σ θ j).D i).price]

lemma back : emptyLab (pt t x n) = g x := by rw [emptyLab, h.ang]

lemma dLab (v) :
    difZ emptyLab (pt t x n) v =
    diag 0 (2 * a x * (-K.sin x * (a x * (n.val ⬝ᵥ space v)))) := by
  ext i j
  rw [← entry (h.empty_lens t n).germ]
  simp only [emptyLab, g, diag, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases with
    | zero => exact difZ_const _ _ _
    | succ i =>
      simp only [ktx_succ, ((h.da t n v).pow 2).difZ, h.ang]
      norm_num
  · exact difZ_const _ _ _

end Broad

/-- Weighted physical derivative. -/
def blow (f : KV 4 → M) (y v) :=
  kZ y • difZ f y v - (2 * difZ kZ y v) • f y

lemma diag_scale (k c d j e f : K) :
    k • diag c d - j • diag e f = diag (k * c - j * e) (k * d - j * f) := by
  ext i n
  simp only [diag, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases <;> simp
  · simp

namespace Broad
variable (h : Broad T x) (t : K) (n : KS2)
include h

lemma blowLab (i) :
    blow emptyLab (pt t x n) (Leg.dir i) = dg x n i := by
  rw [blow, h.dLab, h.z, (h.dz t n _).difZ, h.back, g, diag_scale]
  cases i using Fin.cases with
  | zero =>
    simp [dir_zero, dg]
    ext i j
    cases i using Fin.cases <;> simp [diag, Matrix.diagonal_apply]
  | succ i =>
    rw [dir_succ, dotProduct_single, dg, Fin.cons_succ]
    congr 1 <;> unfold a <;> karith

lemma vol : Cal.rt (g x).det = a x ^ 3 := by
  change K.sqrt |_| = _
  rw [det_g, abs_neg, abs_of_nonneg (sq_nonneg _), K.sqrt_sq]
  exact pow_nonneg (one_add_cos_pos h.sector).le _

end Broad

lemma Spot.stereo (r : Spot S T σ) : Stereo σ r.x r.n r.blank where
  live := r.here.live
  g := r.here.back ..
  dg := funext fun i => r.here.blowLab _ _ i
  u := by
    change (emptyLab (pt _ _ _))⁻¹ = _
    rw [r.here.back]
    exact Matrix.inv_eq_right_inv (gu r.here.live.aa)
  vol := by
    change Cal.rt (emptyLab (pt _ _ _)).det = _
    rw [r.here.back, r.here.vol]
  mom := rfl
  dp := rfl

lemma SetUp.sharp (B : SetUp R T) : InFocus R T where
  conormal h := B.normal h
  gradient r := by
    rw [B.normal r.here]
    exact r.here.impulse _ _ B.hs ..
  hess r := r.here.hess _ _ B.hs _ _
  stereo r := r.stereo

/-! ## Differentiating transversality -/

/-- Radial ray velocity in the empty geometry. -/
def pathV (σ : Dir) (y : KV 4) :=
  ktx (-1) ((-σ.val / (1 + kZ y)) • (dirAt y).val)

def riseD (σ : Dir) (y v) :=
  kZ y • difZ (pathV σ) y v + (2 * difZ kZ y v) • pathV σ y

lemma strike {f : KV 4 → M} {y} (hf : HolAt f y) (hp : HolAt (pathV σ) y)
    {p : KV 4 → KV 4} (e : (fun z => f z *ᵥ pathV σ z) =ᶠ[nhdsZ y] p) (v) :
    blow f y v *ᵥ pathV σ y + f y *ᵥ riseD σ y v = kZ y • difZ p y v := by
  have d : difZ p y v = difZ f y v *ᵥ pathV σ y + f y *ᵥ difZ (pathV σ) y v :=
    (((hf.hasDifZ v).bilinear (hp.hasDifZ v) (Matrix.mulVecBilin K K)).congr e).difZ
  rw [blow, riseD, d]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_add]
  abel

lemma blow_sum {f : KV 4 → M} {y} (hf : HolAt f y) (hz : HolAt kZ y) (v : KV 4) :
    ∑ i, v i • blow f y (dir i) = blow f y v := by
  have e : ∑ i, v i • dir i = v := by ext; simp [dir, Pi.single_apply]
  conv => rhs; rw [← e]
  simp only [blow, hf.difZ_dir_sum, hf.difZ_dir_smul, hz.difZ_dir_sum, hz.difZ_dir_smul,
    Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_sub, smul_comm (v i), smul_smul (v i), mul_left_comm, smul_eq_mul]

lemma blow_symm {f : KV 4 → M} {y} (hf : HolAt f y)
    (e : ∀ᶠ z in nhdsZ y, (f z).IsSymm) (v) : (blow f y v).IsSymm := by
  have a : (difZ f y v).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, ← entry hf, ← entry hf]
    refine difZ_congr ?_ _
    filter_upwards [e] with z ez
    exact ez.apply i j
  obtain ⟨r, d⟩ := e; have p : (f y).IsSymm := d mem_disc_self
  exact (a.smul _).sub (p.smul _)

namespace Broad

variable (h : Broad T x) (t : K) (n : KS2)
include h

lemma ray_path (σ) :
    pathV σ (pt t x n) = u x *ᵥ p σ x n := by rw [ray h.live.aa, pathV, h.z, h.dir]; rfl

lemma path_hol (σ) : HolAt (pathV σ) (pt t x n) := by
  have nHol : HolAt (fun y => (dirAt y).val) (pt t x n) :=
    ⟨pad x, fun _ hf d => (h.hol_n t n hf d).ksph_val⟩
  have a : 1 + kZ (pt t x n) ≠ 0 := by rw [h.z]; exact h.live.aa
  apply holAt_pi_iff.mpr; intro i; cases i using Fin.cases with
  | zero => exact .const _
  | succ i =>
    simp only [pathV, ktx_succ, Pi.smul_apply]
    exact ((HolAt.const _).div ((HolAt.const _).add (lens_z (h.shell t n)).germ) a).smul
      (holAt_pi_iff.mp nHol i)

lemma sky_vec (σ i) :
    K.cos x • difZ (Leg.sky σ) (pt t x n) (Leg.dir i) = dp σ x n i := by
  ext j
  have d := ((((h.skyHol t n σ).at_disc mem_disc_self).hasDifZ (Leg.dir i)).apply j).difZ
  rw [Pi.smul_apply, ← d]; exact h.dSky ..

lemma dRay (σ i) :
    SW.dRay (u x) (dg x n) (p σ x n) (dp σ x n) i = riseD σ (pt t x n) (Leg.dir i) := by
  have d := strike (h.empty_lens t n).germ (h.path_hol t n σ) (p := Leg.sky σ) (by
    filter_upwards [disc_mem_nhdsZ (pad x)] with y hy
    have k := (h.move hy).1
    rw [← pt_at y, k.back, k.ray_path, k.sky, Matrix.mulVec_mulVec, gu k.live.aa,
      Matrix.one_mulVec]) (Leg.dir i)
  rw [h.blowLab, h.back, h.z, h.sky_vec, h.ray_path] at d
  rw [SW.dRay, ← d, EE.linInv, EE.raise, Matrix.neg_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec _ (dg x n i), Matrix.mulVec_mulVec, ← mul_assoc, neg_add_cancel_left,
    Matrix.mulVec_mulVec, mul_eq_one_comm.mp (gu h.live.aa), Matrix.one_mulVec]

/-- Convert transversality in an open set into differentiated transversality in a jet. -/
lemma follows {f : KV 4 → M} (hf : HolAt f (pt t x n))
    (e : (fun z => f z *ᵥ pathV σ z) =ᶠ[nhdsZ (pt t x n)] fun _ => 0) (c : K) :
    SW.stays (u x) (dg x n) (p σ x n) (dp σ x n)
      (c • f (pt t x n)) (fun i => c • blow f (pt t x n) (Leg.dir i)) := by
  intro i
  rw [h.dRay t, ← h.ray_path t, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← smul_add, strike hf (h.path_hol t n σ) e, difZ_const, smul_zero, smul_zero]

end Broad

variable [IntegrationTheory] [GenericTheory] [TimeTheory]
  [WidthTheory] [Kin.BridgeTheory] [DetuneTheory] [LinearTheory] [SW.Theory]

def gait (σ : Dir) (x : K) (n : KS2) := u x *ᵥ p σ x n

def coat (x : K) := a x ^ 2 * (K.cos x * (K.sin x)⁻¹)

namespace Broad

variable (h : Broad T x) (t : K) (n : KS2)
include h

lemma space_gait (σ) :
    space (gait σ x n) = (-σ.val / a x) • n.val := by
  rw [gait, ray h.live.aa]
  exact ksp_ktx ..

lemma unit_gait (σ) :
    a x * (n.val ⬝ᵥ space (gait σ x n)) = -σ.val := by
  rw [h.space_gait, dotProduct_smul, n.property, smul_eq_mul, mul_one]
  field_simp [h.live.aa]

lemma dCoat (σ) :
    ∃ d, HasDifZ (fun y => coat (angleAt y)) (pt t x n) (gait σ x n) d ∧
      K.cos x * d - 2 * (-K.sin x * -σ.val) * coat x = -σ.val * reed x * coat x := by
  have dx := h.dx t n (gait σ x n)
  rw [h.unit_gait] at dx
  have da := h.da t n (gait σ x n)
  rw [h.unit_gait] at da
  have d := (da.pow 2).mul (dx.cos.mul (dx.sin.inv (by rw [h.ang]; exact h.live.sn)))
  rw [h.ang] at d
  refine ⟨_, d, ?_⟩
  unfold reed coat
  field_simp [h.live.sn, h.live.aa]
  rw [K.sin_sq_add_cos_sq]
  norm_num
  unfold a; karith

lemma f_coat : F x * coat x = a x ^ 2 := by
  unfold F coat
  field_simp [h.live.sn, h.live.cs]

lemma radial {f : KV 4 → M} {g : KV 4 → Pol} {C : Pol}
    (hf : HolAt f (pt t x n))
    (e : f =ᶠ[nhdsZ (pt t x n)] fun y => coat (angleAt y) • shore (g y))
    (dg : HasDifZ g (pt t x n) (gait σ x n) (-σ.val • C)) :
    Radial σ x n (F x • f (pt t x n))
      (fun i => F x • blow f (pt t x n) (Leg.dir i)) C := by
  have ef : f (pt t x n) = coat x • shore (g (pt t x n)) := by
    obtain ⟨_, d⟩ := e; simpa only [Set.mem_ofPred, h.ang] using d mem_disc_self
  obtain ⟨d, dc, c⟩ := h.dCoat t n σ
  have df : difZ f (pt t x n) (gait σ x n) =
      d • shore (g (pt t x n)) + coat x • shore (-σ.val • C) := by
    have w := ((dc.smul (dg.linear (linear_shore.mk' _))).congr e.symm).difZ
    rw [h.ang] at w; exact w
  unfold Radial
  simp only [smul_comm _ (F x), ← Finset.smul_sum]
  rw [blow_sum hf (lens_z (h.shell t n)).germ, ← gait, blow, df, linear_shore.map_smul, ef, h.z,
    (h.dz t n _).difZ, h.unit_gait]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  linear_combination (F x * shore (g (pt t x n)) i j) * c +
    (-σ.val * K.cos x * shore C i j) * h.f_coat

lemma walk (hs : S.OK) {m : Rail Pol} (hm : Stave S T σ m) (q θ) :
    HasDifZ (note θ m q) (pt t x n) (gait σ x n) (-σ.val • m.dx q θ x n) := by
  have a : Hol (Function.uncurry (m q θ)) (kBall (pad x) (x, n)) :=
    (hm.hol_depth hs h.band q θ x h.track n).comp
      ((Hol.const _).pair ((Hol.const _).pair Hol.id)) fun y hy => by
        obtain ⟨p, d⟩ := mem_kBall_prod.mp hy
        refine ⟨mem_kBall, mem_kBall, ?_, kBall_anti (by price [hs.good.tier.2, h.span]) d⟩
        change y.1 ∈ Channel.window x (_ * b x)
        rw [Channel.mem_window (mul_ne_zero (mon_pos _).ne' h.pb.ne_zero)]
        zprice [show High (pad x) (y.1 - x) from p, h.pb]
  refine (hasDifZ_polar (h.sp t n) (by rw [h.ang, h.dir]; exact a) _).congr_value ?_
  rw [h.fac, h.dir, h.ang, h.unit_gait, h.space_gait, kcross3_smul, kcross3_self]
  simp only [smul_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

end Broad

namespace Score

variable {m : Rail Pol} (H : Score S T σ m)
include H

variable (q : K) (θ : Phase)

def part (q : K) (θ : Phase) (T : BandSpec) (m : Rail Pol) :=
  note θ (plain T m).dq q

lemma coat_part (h : Broad T x) (t n) :
    part q θ T m (pt t x n) = coat x • shore (m.dq q θ x n) := by
  have c : (F x)⁻¹ * a x ^ 2 = coat x := by
    rw [← h.f_coat, inv_mul_cancel_left₀ h.pF.ne_zero]
  rw [part, h.note_at, Rail.dq]
  simp only [plain, h.keep, one_smul, smul_smul, c]
  exact ((rail_time H.stave h.band h.track θ n q).at_disc mem_disc_self).difZ_linear
    (coat x • linear_shore.mk' _) _

lemma tt (h : Broad T x) (t n) (c : K) :
    SW.TT (u x) (p σ x n) time (c • part q θ T m (pt t x n)) := by
  rw [H.coat_part q θ h, smul_smul, ← linear_shore.map_smul]
  exact ((H.free_dq h.band q θ h.track n).smul _).tt h.live.aa

lemma tt_one (h : Broad T x) (t n) :
    SW.TT (u x) (p σ x n) time (part q θ T m (pt t x n)) :=
  by simpa using H.tt q θ h t n 1

/-- All constraints for the mid-term TT transport computation. -/
lemma tune (r : Spot S T σ) :
    Tune σ r.x r.n (r.film (plain T m)) (r.read m.dq.dx) := by
  have h := r.here
  have l : Lamp S T σ := ⟨r.ok, r.band⟩
  have hf : HolAt (part r.q r.θ T m) (pt r.time r.x r.n) :=
    (h.hol r.ok ((plain_stave l H.stave).dq r.ok r.band) _ _ _ _).at_disc mem_disc_self
  constructor
  · exact H.tt _ _ h r.time _ _
  · intro i
    refine (blow_symm hf ?_ (dir i)).smul (F r.x)
    filter_upwards [disc_mem_nhdsZ (pad r.x)] with y hy
    rw [← pt_at y]
    exact (H.tt_one _ _ (h.move hy).1 _ _).1.1
  · refine h.follows _ _ hf ?_ _
    filter_upwards [disc_mem_nhdsZ (pad r.x)] with y hy
    rw [← pt_at y, (h.move hy).1.ray_path]
    exact (H.tt_one _ _ (h.move hy).1 _ _).2.1
  · refine h.radial _ _ hf ?_ (h.walk _ _ r.ok (H.stave.dq r.ok r.band) r.q r.θ)
    filter_upwards [disc_mem_nhdsZ (pad r.x)] with y hy
    have e := H.coat_part r.q r.θ (h.move hy).1 (y 0) (dirAt y)
    rw [pt_at] at e; exact e

end Score

/-- The optical hypotheses are satisfied. -/
theorem SetUp.harmony (B : SetUp R T) : Harmony R T where
  toRig := B.sharp.rig B
  faces σ := ⟨_, B.sharp.framed B σ⟩
  song hm := hm.tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
