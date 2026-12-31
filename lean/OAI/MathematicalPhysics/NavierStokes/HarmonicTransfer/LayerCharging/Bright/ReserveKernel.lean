module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Series
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.DirectionalJets
import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

namespace Bright

variable [Params] [FarApart]
-- Common context within each stage (including some hypotheses only needed later).

/-!
## Bare fields

On strips allowing only the zero label we can pass between lifted
packets and real-valued fields.
-/

section

/-- Read off the real part of the zero-label component. -/
def ear (f : Echo) (p : EchoPt) : 𝓡 := cre (f 0 p)

/-- Package a real-valued field as Echo. See `sing`. -/
def voice (r : EchoPt → 𝓡) : Echo :=
  sealImpl (Pack.embed (TrigonometricField.build drum (fun p => r p)))

theorem ear_reg (f : Echo) : RegularOn (ear f) drum.dom := (f 0).reg.cre

variable {d : Dial} {f g : Echo} {p : EchoPt} {x : PlainPt} {A : ℝ}

theorem ear_congr (h : Packet.ev p f = Packet.ev p g) : ear f p = ear g p := by
  rw [ear, ear, ← Packet.ev_apply, ← Packet.ev_apply, h]

theorem ear_sub (f g : Echo) (p) : ear (f - g) p = ear f p - ear g p :=
  map_sub cre (f 0 p) (g 0 p)

theorem ear_mul (g : Plain) (hp : p ∈ drum.dom) {c : 𝓡} (hc : g p.1 = c) :
    ear (call g * f) p = c * ear f p := by
  rw [ear, ← Packet.ev_apply, map_mul, call_apply _ hp, Pack.embed_eq, Pack.single_mul_apply,
    hc, cOfReal_apply, ← Algebra.smul_def, map_smul, sub_zero, Packet.ev_apply]
  rfl

theorem ear_zero (ha : d.At f x 0) (α) : ear f (x, α) = 0 :=
  norm_le_zero_iff.mp ((norm_cre_le _).trans (ha.val 0 α))

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

section
variable (hf : ClearEcho false d f)
include hf

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem ear_period : Function.Periodic (ear f) Frame.ez :=
  fun p => congrArg cre ((hf.tone 0).period p)

theorem ear_cycle : Function.Periodic (ear f) (0, d.period) :=
  fun p => congrArg cre ((hf.tone 0).cyclic p)

theorem ofReal_ear (p) : cOfReal (ear f p) = f 0 p :=
  TrigonometricField.ofReal_cre_apply (f := f 0)
    (by rw [← neg_zero (G := Label), ← Pack.star_apply, hf.real, neg_zero]) p

theorem bare_zero (hb : d.Bare) {i} (hi : i ≠ 0) : f i = 0 :=
  TrigonometricField.ext fun _ hp => (hf.tone _).vanishes hp fun h => hi (hb.only h)

theorem ev_ear (hb : d.Bare) (p) : Packet.ev p f = Pack.embed (cOfReal (ear f p)) := by
  rw [ofReal_ear hf, Pack.embed_eq]
  refine Pack.ext fun i => ?_
  obtain rfl | h := eq_or_ne i 0
  · rw [Packet.ev_apply, Pack.single_self]
  · rw [Pack.single_of_ne h, Packet.ev_apply, bare_zero hf hb h, TrigonometricField.zero_apply]

theorem at_ear (hb : d.Bare) (hx : x ∈ plain.dom)
    (h : ∀ α, ‖ear f (x, α)‖ ≤ A) : d.At f x A where
  mem := hx
  bound i α := by
    obtain rfl | hi := eq_or_ne i 0
    · rw [← ofReal_ear hf, cOfReal_apply, norm_algebraMap', LWeight.zero, mul_one]
      exact h α
    · rw [bare_zero hf hb hi, TrigonometricField.zero_apply, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (h α)) (LWeight.nonneg ..)

end

end

theorem ear_jet (hf : ClearEcho false d f) (hp : p ∈ drum.dom) :
    JetBound (d.cap false p) (ear f) p ‖f‖ := by
  have h := (hf.tone 0).norm_jet hp
  rw [unspin_zero, one_mul] at h
  exact h.cre.mono (Pack.norm_apply_le ..)

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] in
theorem bare_cap (hb : d.Bare) (p) :
    d.cap false p = plainCap false 1 p.1 ×ˢ {v | ‖v‖ ≤ 1} := by
  simp [Dial.cap, hb.qRate_one, hb.rate_one]

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem ear_disc {f : 𝓡 → Echo} (hf : Disc f) (hp : p ∈ drum.dom) :
    Disc (fun z => ear (f z) p) :=
  (TrigonometricField.disc_iff.mp (Pack.disc_iff.mp hf 0) p hp).map cre

/-- Substitution of an angle varying by unit size. -/
theorem ear_move {f : 𝓡 → Echo} (hb : d.Bare) (hx : x ∈ plain.dom)
    (hf : Disc f) (hc : ∀ z, ‖z‖ < 1 → ClearEcho false d (f z))
    {a : 𝓡 → 𝓡} (ha : Disc a) (h : ∀ z, ‖z‖ < 1 → ‖a z - a 0‖ ≤ 1) :
    Disc (fun z => ear (f z) (x, a z)) := by
  refine ha.compose_cjet_param (f := fun z α => ear (f z) (x, α)) zero_lt_one h
    (fun z _ => (ear_reg (f z)).comp ((RegularOn.const x).prod RegularOn.id)
      (fun _ _ => ⟨hx, trivial⟩))
    (fun _ _ => ear_disc hf ⟨hx, trivial⟩)
    (fun z hz => ⟨‖f z‖, fun α _ => ?_⟩)
  have hj := ear_jet (hc z hz) (p := (x, α)) ⟨hx, trivial⟩
  rw [bare_cap hb] at hj
  exact hj.right (fun _ h => ⟨zero_mem_plainCap le_rfl, h⟩)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem disc_ear {f : 𝓡 → Echo} (hb : d.Bare)
    (hc : ∀ z, ‖z‖ < 1 → ClearEcho false d (f z))
    (hd : ∀ p ∈ drum.dom, Disc (fun z => ear (f z) p)) :
    Disc f := by
  rw [Pack.disc_iff]
  intro i
  obtain rfl | hi := eq_or_ne i 0
  · exact TrigonometricField.disc_iff.mpr fun p hp =>
      (disc_real (hd p hp)).congr fun z hz => ofReal_ear (hc z hz) _
  · exact (Disc.const 0).congr fun z hz => (bare_zero (hc z hz) hb hi).symm

/-- Form an echo from a real-valued symbol supported on the angular region. -/
theorem sing {r : EchoPt → 𝓡}
    (hr : RegularOn r drum.dom)
    (hp : ∀ p ∈ drum.dom, r (p + Frame.ez) = r p)
    (hc : ∀ p ∈ drum.dom, r (p + (0, d.period)) = r p)
    (hz : ∀ p ∈ drum.dom, p.1.2 ∉ d.ang → r p = 0)
    (hj : ∀ p ∈ drum.dom, JetBound (d.cap false p) r p A) :
    ClearEcho false d (voice r) ∧ EqOn (ear (voice r)) r drum.dom := by
  have hb := build_drum (slow := false) (d := d) (i := 0) hr.ofReal
    (fun p hm => congrArg _ (hp p hm))
    (fun p hm => congrArg _ (hc p hm))
    (fun _ _ _ => AddSubgroup.zero_mem _)
    (A := A) (fun p hm => by simpa [unspin_zero] using (hj p hm).ofReal)
  rw [voice, sealImpl_eq, Pack.embed_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    obtain rfl | hi := eq_or_ne i 0
    · rw [Pack.single_self]; exact hb.2
    · rw [Pack.single_of_ne hi]; exact ClearAux.zero.tone i
  · rw [Pack.star_single, neg_zero]
    congr 1
    refine TrigonometricField.ext fun p hm => ?_
    rw [TrigonometricField.star_apply, TrigonometricField.build_apply hb.1 hm]
    simp
  · intro x hx ha i α β
    obtain rfl | hi := eq_or_ne i 0
    · rw [Pack.single_self, TrigonometricField.build_apply hb.1
        ⟨hx, trivial⟩, TrigonometricField.build_apply hb.1 ⟨hx, trivial⟩,
        hz _ ⟨hx, trivial⟩ ha, hz _ ⟨hx, trivial⟩ ha]
    · rw [Pack.single_of_ne hi]; simp
  · intro p hm
    rw [ear, Pack.single_self, TrigonometricField.build_apply hb.1 hm, cOfReal_apply, cre_ofReal]

end

/-!
## Local integral for the lifted through primitive, on reserve speeds

Using the fixed window on differences, define an integral operator on
the oscillatory part. The direction from which to integrate is selected
to preserve support. Later we will prove equality with the series
solution at high shear.
-/

open Skyline SkylineLaw

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law]

variable {b : Block} {s : Strip} {h : Plain} {x : PlainPt}
variable {f : Echo}

section

variable {p : EchoPt} {a w : 𝓡}

/-- Argument at speed-coordinate w on same fibre, keeping angle minus
phase constant. The nonperiodic part of phase cancels out. -/
def tilt (h : Plain) (p : EchoPt) (w : 𝓡) : EchoPt :=
  ((p.1.1, w), p.2 + (cre (h (p.1.1, w)) - cre (h p.1)))

def wedge (h : Plain) (f : Echo) (p : EchoPt) (w : 𝓡) : 𝓡 :=
  window (p.1.2 - w) * ear f (tilt h p w)

def arm (a : 𝓡) (h : Plain) (f : Echo) (p : EchoPt) : 𝓡 :=
  intervalIntegral a p.1.2 (wedge h f p)

/-- Blend of primitives from the two ends. -/
def chord (b : Block) (s : Strip) (h : Plain) (f : Echo) (p : EchoPt) : 𝓡 :=
  splice b s p.1.2 * arm qBand.lo h f p + (1 - splice b s p.1.2) * arm qBand.hi h f p

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem tilt_mem (hp : p ∈ drum.dom) (hw : w ∈ qBand.dom) :
    tilt h p w ∈ drum.dom :=
  ⟨⟨hp.1.1, hw⟩, trivial⟩

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem tilt_reg (h) :
    RegularOn (fun z => tilt h z.2 z.1) (qBand.dom ×ˢ drum.dom) :=
  (RegularOn.id.snd.fst.fst.prod RegularOn.id.fst).prod
    (RegularOn.id.snd.snd.add
      ((h.reg.cre.comp (RegularOn.id.snd.fst.fst.prod RegularOn.id.fst)
        (fun _ hz => ⟨hz.2.1.1, hz.1⟩)).sub
      (h.reg.cre.comp RegularOn.id.snd.fst (fun _ hz => hz.2.1))))

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Choir.Law] in
theorem wedge_reg (h f) :
    RegularOn (fun z => wedge h f z.2 z.1) (qBand.dom ×ˢ drum.dom) :=
  (window_regular.after (RegularOn.id.snd.fst.snd.sub RegularOn.id.fst)).mul
    ((ear_reg f).comp (tilt_reg h) (fun _ hz => tilt_mem hz.2 hz.1))

variable (ha : a ∈ qBand.dom)
include ha

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem wedge_mem (hp : p ∈ drum.dom) : uIcc a p.1.2 ⊆ qBand.dom :=
  qBand.ordConnected.uIcc_subset ha hp.1.2

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Choir.Law] in
theorem wedge_ni (h f) (hp : p ∈ drum.dom) : NearlyInternalOn (wedge h f p) (uIcc a p.1.2) := by
  have hn := (wedge_reg h f).ni.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const p))
    (fun _ (hw : _ ∈ uIcc a p.1.2) => ⟨wedge_mem ha hp hw, hp⟩)
  exact hn

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Choir.Law] in
theorem arm_reg (h f) : RegularOn (arm a h f) drum.dom :=
  ((wedge_reg h f).intervalIntegral_first qBand.tile.isOpen drum.isOpen qBand.ordConnected ha).comp
    (RegularOn.id.fst.snd.prod RegularOn.id) (fun _ hp => ⟨hp.1.2, hp⟩)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
private theorem arm_bound {A} (hp : p ∈ drum.dom)
    (hf : ∀ w ∈ qBand.dom, (dial b s).At f (p.1.1, w) A) : ‖arm a h f p‖ ≤ A :=
  (norm_intervalIntegral_le (wedge_ni ha h f hp) (A := A) (fun _ hw =>
    um_mul_left (window_cjet _).norm ((norm_cre_le _).trans
      ((hf _ (wedge_mem ha hp hw)).val 0 _)))).trans
    (mul_le_of_le_one_left (hf a ha).nonneg
      (um_sub (qBand.norm_le hp.1.2) (qBand.norm_le ha)))

omit ha

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
theorem chord_bound {A} (hp : p ∈ drum.dom)
    (hf : ∀ w ∈ qBand.dom, (dial b s).At f (p.1.1, w) A) : ‖chord b s h f p‖ ≤ A :=
  have hs := (splice_mask b s).norm_le p.1.2
  um_add (um_mul_left hs (arm_bound qBand.lo_mem hp hf))
    (um_mul_left (um_sub norm_one.le hs) (arm_bound qBand.hi_mem hp hf))

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
theorem chord_reg (b s h f) : RegularOn (chord b s h f) drum.dom := by
  have hs := (splice_mask b s).reg.after (RegularOn.id (S := drum.dom)).fst.snd
  exact (hs.mul (arm_reg qBand.lo_mem h f)).add
    (((RegularOn.const _).sub hs).mul (arm_reg qBand.hi_mem h f))

variable (hf : Solo (dial b s) f)
include hf

omit hf [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir] [Choir.Law] in
private theorem chord_congr {p'} (hq : p'.1.2 = p.1.2)
    (he : ∀ w, ear f (tilt h p' w) = ear f (tilt h p w)) :
    chord b s h f p' = chord b s h f p := by
  have e : wedge h f p' = wedge h f p := by
    funext w; rw [wedge, wedge, hq, he]
  simp only [chord, arm, hq, e]

omit [MovingLoop.Wind] [MovingLoop.Room] [ChargingGeometry.Selected] [SkylineLaw] [Choir.Law] in
theorem chord_period (ht : Steep b s h) :
    Function.Periodic (chord b s h f) Frame.ez := by
  intro p
  refine chord_congr (by simp [Frame.ez_prod]) fun w => ?_
  rw [← ear_period hf.clear (tilt h p w)]
  have addW : ((p + Frame.ez).1.1, w) = (p.1.1, w) + (Frame.ez : PlainPt) := by
    simp [Frame.ez_prod]
  have fst : (p + Frame.ez).1 = p.1 + Frame.ez := by simp [Frame.ez_prod]
  rw [tilt, tilt, addW, fst, ht.clear.period, ht.clear.period]
  simp [Frame.ez_prod]

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [SkylineLaw] [Choir.Law] in
theorem chord_cycle (h) : Function.Periodic (chord b s h f) (0, (dial b s).period) := by
  rintro ⟨x, α⟩
  rw [Prod.mk_add_mk, add_zero]
  refine chord_congr rfl fun w => ?_
  rw [← ear_cycle hf.clear (tilt h (x, α) w), tilt, tilt]
  exact congrArg (ear f) (Prod.ext (add_zero _).symm (add_right_comm α _ _))

omit [Layout] [ChargingGeometry.Selected] [SkylineLaw] in
theorem ear_off (hp : p ∈ drum.dom) (hn : p.1.2 ∉ ang b s) : ear f p = 0 :=
  ear_zero (hf.off hp.1 ((Choir.Law.ang b s).symm ▸ hn)) p.2

theorem wedge_support (hp : p ∈ drum.dom) (hw : w ∈ qBand.dom)
    (hne : wedge h f p w ≠ 0) :
    w ∈ ang b s ∧ |p.1.2 - w| ≤ 2 * reach := by
  obtain ⟨hwnd, he⟩ := mul_ne_zero_iff.mp hne
  exact ⟨by_contra fun hn => he (ear_off hf (tilt_mem hp hw) hn),
    window_reach hwnd⟩

include ha in
private theorem arm_support (hp : p ∈ drum.dom) (hn : p.1.2 ∉ ang b s)
    (hne : arm a h f p ≠ 0) :
    ∃ w ∈ uIcc a p.1.2, w ∈ Ioo qBand.lo qBand.hi ∧ p.1.2 ≠ w ∧
      splice b s p.1.2 = if p.1.2 < w then 1 else 0 := by
  have hex : ∃ w ∈ uIcc a p.1.2, wedge h f p w ≠ 0 := by
    by_contra! hz
    exact hne ((intervalIntegral_congr (g := fun _ => 0) hz).trans (by simp))
  obtain ⟨w, hw, hne⟩ := hex
  have ⟨hw', hs⟩ := wedge_support hf hp (wedge_mem ha hp hw) hne
  refine ⟨w, hw, ?_, fun he => hn (he.symm ▸ hw'), splice_eq hw' hn hs⟩
  obtain ⟨lo, hi⟩ := gate_mem (b := b) (i := s) (q := w)
    (by rw [gate_of_ang hw']; exact one_ne_zero)
  change w ∈ Ioo (1 / 2 : 𝓡) 4
  exact ⟨lt_of_lt_of_le (by norm_num) lo, lt_of_le_of_lt hi (by norm_num)⟩

theorem chord_off (hp : p ∈ drum.dom) (hn : p.1.2 ∉ (dial b s).ang) :
    chord b s h f p = 0 := by
  rw [Choir.Law.ang] at hn
  apply (show ∀ {x y : 𝓡}, x = 0 → y = 0 → x + y = 0 from by simp)
  · by_cases he : arm qBand.lo h f p = 0
    · rw [he, mul_zero]
    obtain ⟨w, hw, hw', _, hs⟩ := arm_support qBand.lo_mem hf hp hn he
    have hle := (le_max_iff.mp hw.2).resolve_left hw'.1.not_ge
    rw [hs, ite_eq_right hle.not_gt, zero_mul]
  · by_cases he : arm qBand.hi h f p = 0
    · rw [he, mul_zero]
    obtain ⟨w, hw, hw', hne, hs⟩ := arm_support qBand.hi_mem hf hp hn he
    have hle := (min_le_iff.mp hw.1).resolve_left hw'.2.not_ge
    rw [hs, ite_eq_left (hle.lt_of_ne hne), sub_self, zero_mul]

end

/-!
## Kernel estimates for reserve primitives at low shear

Where the kernel sees the source (or a boundary of that support)
the phase shifts are now at most unit size, so substitution preserves
the unit angular rate.
-/

section

/-- Convenient enlarged support. -/
def active (b : Block) (s : Strip) (z : 𝓡 × EchoPt) :=
  z.1 ∈ ang b s ∧ |z.2.1.2 - z.1| ≤ 2 * reach

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem active_closed : IsClosed {z | active b s z} :=
  ((ang_closed b s).preimage continuous_fst).inter
    (isClosed_le (by fun_prop) continuous_const)

variable {w : 𝓡} {p : EchoPt}

private theorem inactive (hf : Solo (dial b s) f) (hp : p ∈ drum.dom)
    (hw : w ∈ qBand.dom) (hn : ¬active b s (w, p)) : wedge h f p w = 0 := by
  by_contra hne
  exact hn (wedge_support hf hp hw hne)

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem low_gate (hl : shear b s p.1 ≤ 1) (ha : active b s (w, p)) :
    gate b s p.1.2 ≠ 0 ∧ gate b s w ≠ 0 ∧ shear b s (p.1.1, w) ≤ 1 := by
  have hr : |p.1.2 - w| ≤ 2 * reach := ha.2
  refine ⟨(reach_gate ha.1 hr).symm ▸ one_ne_zero,
    (gate_of_ang ha.1).symm ▸ one_ne_zero, ?_⟩
  rwa [shear, ← reach_lab ha.1 hr]

section Jet
open Metric

private abbrev Pair := 𝓡 × EchoPt

abbrev cube (p : EchoPt) : Set EchoPt :=
  plainCap false 1 p.1 ×ˢ {v | ‖v‖ ≤ 1}

private abbrev box (p : EchoPt) : Set Pair := closedBall 0 1 ×ˢ cube p

omit [Params] [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem cube_zero : 0 ∈ cube p :=
  ⟨zero_mem_plainCap le_rfl, by simp⟩

omit [Params] [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
private theorem box_zero : 0 ∈ box p :=
  ⟨mem_closedBall_zero_iff.mpr (by simp), cube_zero⟩

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem cube_q (hp : p ∈ drum.dom) : JetBound (cube p) (fun y => y.1.2) p 1 :=
  (q_cjet (slow := false) le_rfl hp.1).comp_fst (fun _ hv => hv.1)

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem window_jet :
    JetBound (box p) (fun z => window (z.2.1.2 - z.1)) (w, p) 1 :=
  let j := PositiveOrderJetBound.refl (w, p) (box_zero (p := p))
  (window_cjet _).comp (f := fun z : Pair => z.2.1.2 - z.1)
    (j.snd.fst.snd.sub j.fst fun _ hx _ hy =>
      um_sub (by simpa using hx) (mem_closedBall_zero_iff.mp hy))

variable (hb : (dial b s).Bare) (ht : Steep b s h)

include hb ht

omit [Choir.Law] in
theorem h_low (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) (hl : shear b s x ≤ 1) :
    JetBound (plainCap false 1 x) (fun y => cre (h y)) x 1 := by
  nth_rewrite 1 [← hb.qRate_one]
  exact (ht.jet hx hg).cre.mono hl

omit [Choir.Law] in
private theorem tilt_jet (hp : p ∈ drum.dom) (hl : shear b s p.1 ≤ 1)
    (hw : w ∈ qBand.dom) (ha : active b s (w, p)) :
    PositiveOrderJetBound (box p) (fun z => tilt h z.2 z.1)
      (w, p) ((dial b s).cap false (tilt h p w)) := by
  obtain ⟨hg, hg', hl'⟩ := low_gate hl ha
  rw [bare_cap hb]
  have j := PositiveOrderJetBound.refl (w, p) (box_zero (p := p))
  have jm : PositiveOrderJetBound (box p) (fun z => (z.2.1.1, z.1)) (w, p) (plainCap false 1 p.1) :=
    j.snd.fst.fst.prod (j.fst.mono (fun v hv => by
      change ‖v‖ ≤ (1 : ℝ)⁻¹
      simpa using hv))
  have j₁ := (h_low hb ht hp.1 hg hl).comp (x := (w, p)) j.snd.fst
  have j₂ := (h_low hb ht (x := (p.1.1, w)) ⟨hp.1.1, hw⟩ hg' hl').comp (x := (w, p)) jm
  exact jm.prod (j.snd.snd.add (j₂.sub_same j₁).map fun _ hx _ hy => um_add hx hy)

variable (hf : Solo (dial b s) f)
include hf

private theorem wedge_jet (hp : p ∈ drum.dom) (hl : shear b s p.1 ≤ 1)
    (hw : w ∈ qBand.dom) :
    JetBound (box p) (fun z => wedge h f z.2 z.1) (w, p) ‖f‖ := by
  by_cases ha : active b s (w, p)
  · exact window_jet.mul_one_left ((ear_jet hf.clear (tilt_mem hp hw)).comp (x := (w, p))
      (tilt_jet hb ht hp hl hw ha))
  apply (JetBound.zero (norm_nonneg _)).congr
  filter_upwards [active_closed.isOpen_compl.mem_nhds ha,
    (qBand.tile.isOpen.prod drum.isOpen).mem_nhds (x := (w, p)) ⟨hw, hp⟩]
    with z hz hm
  exact inactive hf hm.2 hm.1 hz

private theorem arm_jet {a} (ha : a ∈ qBand.dom)
    (hp : p ∈ drum.dom) (hl : shear b s p.1 ≤ 1) :
    JetBound (cube p) (arm a h f) p ‖f‖ :=
  (((wedge_reg h f).cjet_intervalIntegral_first qBand.tile.isOpen drum.isOpen qBand.ordConnected ha
    (x := (p.1.2, p)) ⟨hp.1.2, hp⟩ (fun _ hw => wedge_jet hb ht hf hp hl
      (wedge_mem ha hp hw)) le_rfl (um_sub (qBand.norm_le hp.1.2) (qBand.norm_le ha))).comp
    (f := fun p : EchoPt => (p.1.2, p))
    (((cube_q hp).map.mono (fun _ hv => mem_closedBall_zero_iff.mpr hv)).prod
      (PositiveOrderJetBound.refl p cube_zero))) |>.mono (one_mul _).le

theorem chord_low (hp : p ∈ drum.dom) (hl : shear b s p.1 ≤ 1) :
    JetBound ((dial b s).cap false p) (chord b s h f) p ‖f‖ := by
  rw [bare_cap hb]
  have hm := splice_mask b s
  have hj := ((hm.cjet _).comp_ball (cube_q hp)).mono (hm.norm_le _)
  exact (hj.mul_one_left (arm_jet hb ht hf qBand.lo_mem hp hl)).add_same
    (((JetBound.const_of norm_one.le).sub_same hj).mul_one_left (arm_jet hb ht hf qBand.hi_mem hp hl))

end Jet

section Disc
variable {h : 𝓡 → Plain} {f : 𝓡 → Echo}
  (hb : (dial b s).Bare) (dh : Disc h) (df : Disc f)
  (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
  (hf : ∀ z, ‖z‖ < 1 → Solo (dial b s) (f z))
  (hp : p ∈ drum.dom) (hl : shear b s p.1 ≤ 1)

include ht hp hl

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
private theorem shift_low (hw : w ∈ qBand.dom) (ha : active b s (w, p))
    (z) (hz : ‖z‖ < 1) :
    ‖cre (h z (p.1.1, w)) - cre (h z p.1)‖ ≤ 1 :=
  have ⟨hg, hg', hl'⟩ := low_gate hl ha
  um_sub ((norm_cre_le _).trans (((ht z hz).bound (x := (p.1.1, w)) ⟨hp.1.1, hw⟩ hg').trans hl'))
    ((norm_cre_le _).trans (((ht z hz).bound hp.1 hg).trans hl))

include hb dh df hf

private theorem wedge_disc (hw : w ∈ qBand.dom) :
    Disc (fun z => wedge (h z) (f z) p w) := by
  by_cases ha : active b s (w, p)
  · have de := TrigonometricField.disc_iff.mp dh
    have hm : (p.1.1, w) ∈ plain.dom := ⟨hp.1.1, hw⟩
    refine (Disc.const _).mul (ear_move hb hm df (fun z hz => (hf z hz).clear)
      ((Disc.const _).add (((de _ hm).map cre).sub ((de _ hp.1).map cre))) ?_)
    intro z hz
    rw [add_sub_add_left_eq_sub]
    exact um_sub (shift_low ht hp hl hw ha _ hz) (shift_low ht hp hl hw ha 0 (by simp))
  exact (Disc.const _).congr (fun z hz => (inactive (hf z hz) hp hw ha).symm)

private theorem arm_disc {a} (ha : a ∈ qBand.dom) :
    Disc (fun z => arm a (h z) (f z) p) :=
  Disc.ci (fun _ hw => wedge_disc hb dh df ht hf hp hl (wedge_mem ha hp hw))
    (fun _ _ => wedge_ni ha _ _ hp)

theorem chord_low_disc : Disc (fun z => chord b s (h z) (f z) p) :=
  ((Disc.const _).mul (arm_disc hb dh df ht hf hp hl qBand.lo_mem)).add
    ((Disc.const _).mul (arm_disc hb dh df ht hf hp hl qBand.hi_mem))

end Disc

end

/-!
## Kernel identity at high shear

For a target point, regardless of angle, the integral to it actually
has a global primitive on the lift: because the integrand is localized
by the kernel, we can use the uniformly convergent series (using also
a time cutoff). We verify the identity by restricting to a path.
-/

variable {p : EchoPt} {a w : 𝓡}

section Derivative

section

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law]

private theorem tilt_deriv (hp : p ∈ drum.dom) (hw : w ∈ qBand.dom) :
    HasDerivAt (tilt h p)
      (qDir + cre (dqP h (tilt h p w).1) • alphaDir) w := by
  have ht : HasDerivAt (fun u => (p.1.1, u)) ((0, 1) : PlainPt) w :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hh := cre.hasFDerivAt.comp_hasDerivAt _ (h.along ht ⟨hp.1.1, hw⟩)
  simp only [tilt, alphaDir, qDir, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    zero_add, smul_eq_mul, mul_one]
  exact ht.prodMk ((hh.sub_const _).const_add _)

private theorem ear_add (f g : Echo) (p) : ear (f + g) p = ear f p + ear g p :=
  map_add cre (f 0 p) (g 0 p)

private theorem ear_smul (x : 𝓡) (f : Echo) (p) : ear (x • f) p = x * ear f p :=
  map_smul cre x (f 0 p)

end

omit [ChargingGeometry.Selected] [SkylineLaw] [Choir.Law] in
theorem path_deriv (hb : (dial b s).Bare) (ht : Steep b s h) (f : Echo)
    (hp : p ∈ drum.dom) (hw : w ∈ qBand.dom) :
    HasDerivAt (fun u => ear f (tilt h p u))
      (ear ((dial b s).pass h f) (tilt h p w)) w := by
  have hh := cre.hasFDerivAt.comp_hasDerivAt _
    ((f 0).along (tilt_deriv (h := h) hp hw) (tilt_mem hp hw))
  rw [← Packet.pd_apply] at hh
  change HasDerivAt _ (ear _ _) w at hh
  rw [Packet.pd_add_dir, Packet.pd_smul_dir, ear_add, ear_smul] at hh
  rw [Dial.pass, hb.turn_apply, hb.rot_apply, ear_add,
    ear_mul _ (tilt_mem hp hw) ((ht.clear.dqP (dial b s).one_le_qRate).ofReal _).symm]
  exact hh

end Derivative

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] in
theorem tilt_self (h p) : tilt h p p.1.2 = p := by
  simp [tilt]

variable (hb : (dial b s).Bare) (ht : Steep b s h)
include hb ht

omit [ChargingGeometry.Selected] [SkylineLaw] [Choir.Law] in
theorem path_local {g : Echo} (hp : p ∈ drum.dom)
    (he : ear f =ᶠ[𝓝 p] ear g) :
    ear ((dial b s).pass h f) p = ear ((dial b s).pass h g) p := by
  have htend := (tilt_deriv (h := h) hp hp.1.2).continuousAt.tendsto
  rw [tilt_self] at htend
  simpa only [tilt_self] using (path_deriv hb ht f hp hp.1.2).unique
    ((path_deriv hb ht g hp hp.1.2).congr_of_eventuallyEq
      (he.comp_tendsto htend))

omit hb ht [Choir.Law] in
private theorem wedge_loc (hp : p ∈ drum.dom) (hw : w ∈ qBand.dom) :
    wedge h f p w = ear (loc p.1 f) (tilt h p w) := by
  rw [loc, ear_mul _ (tilt_mem hp hw) (curtain_apply hp.1 (tilt_mem hp hw).1), shroud]
  change _ = earlier (Frame.t p.1) (Frame.t p.1) * _ * _
  have hm := (Screen.point_mem hp.1).1
  rw [earlier_one hm (by simpa using! norm_pos_iff.mpr (one_sub_pos hm).ne'), one_mul]
  rfl

variable (hf : Solo (dial b s) f)
include hf

private theorem arm_high (hp : p ∈ drum.dom) (hl : 1 < shear b s p.1)
    (ha : a ∈ qBand.dom) (hn : a ∉ (dial b s).ang) :
    arm a h f p = ear (topAt b s h f p.1) p := by
  have hh : (dial b s).qRate < shear b s p.1 := by rwa [hb.qRate_one]
  let g := topAt b s h f p.1
  have hi : NearlyInternalOn (fun w => ear g (tilt h p w)) (uIcc a p.1.2) :=
    (ear_reg g).ni.comp
      ((tilt_reg h).ni.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const p))
        (fun _ hw => ⟨wedge_mem ha hp hw, hp⟩))
      (fun _ hw => tilt_mem hp (wedge_mem ha hp hw))
  have hd w (hw : w ∈ uIcc a p.1.2) :
      HasDerivAt (fun u => ear g (tilt h p u)) (wedge h f p w) w := by
    rw [wedge_loc hp (wedge_mem ha hp hw), ← topAt_pass hp.1 le_rfl hf ht hh]
    exact path_deriv hb ht _ hp (wedge_mem ha hp hw)
  rw [arm, intervalIntegral_eq_sub hi (fun w hw => (hd w hw).hasDerivWithinAt), tilt_self]
  have hz : ear g (tilt h p a) = 0 :=
    ear_zero ((topAt_pure hp.1 le_rfl hf ht hh).off
      (tilt_mem (h := h) hp ha).1 hn) _
  rw [hz, sub_zero]

theorem chord_high (hp : p ∈ drum.dom) (hl : 1 < shear b s p.1) :
    chord b s h f p = ear (topAt b s h f p.1) p := by
  rw [chord, arm_high hb ht hf hp hl qBand.lo_mem, arm_high hb ht hf hp hl qBand.hi_mem,
    ← add_mul, add_sub_cancel, one_mul]
  · rw [Choir.Law.ang, show qBand.hi = 4 from rfl]; apply not_ang_edge; simp
  · rw [Choir.Law.ang, show qBand.lo = 1 / 2 from rfl]; apply not_ang_edge; simp

/-- Local agreement with the series, uniformly in angle. -/
theorem chord_high_near (hx : x ∈ plain.dom) (hl : 1 < shear b s x) :
    ∃ g : Echo, ClearEcho false (dial b s) g ∧ (dial b s).osc g = g ∧ ‖g‖ ≤ ‖f‖ ∧
      (∀ α, ear ((dial b s).pass h g) (x, α) = ear f (x, α)) ∧
      ∀ᶠ y in 𝓝 x, ∀ α, chord b s h f (y, α) = ear g (y, α) := by
  have hh : (dial b s).qRate < shear b s x := by rwa [hb.qRate_one]
  have hp := topAt_pure hx le_rfl hf ht hh
  refine ⟨_, hp.clear, hp.osc, topAt_norm hx le_rfl hf ht hh, fun α => ?_, ?_⟩
  · rw [topAt_pass hx le_rfl hf ht hh]
    refine ear_congr (loc_ev hx hx ?_ (by simp) _)
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (one_sub_pos (Screen.point_mem hx).1).ne'
  filter_upwards [eventually_near hx (slow := false) le_rfl, plain.isOpen.mem_nhds hx]
    with y hn hy α
  have hl' : 1 < shear b s y := hl.trans_eq (shear_near b s le_rfl hx hy hn).symm
  exact (chord_high hb ht hf (p := (y, α)) ⟨hy, trivial⟩ hl').trans
    (ear_congr (topAt_near hx le_rfl hf ht hh hy hn α).symm)

omit ht hf

theorem chord_high_disc {h : 𝓡 → Plain} {f : 𝓡 → Echo}
    (dh : Disc h) (df : Disc f)
    (ht : ∀ z, ‖z‖ < 1 → Steep b s (h z))
    (hf : ∀ z, ‖z‖ < 1 → Solo (dial b s) (f z))
    (hp : p ∈ drum.dom) (hl : 1 < shear b s p.1) :
    Disc (fun z => chord b s (h z) (f z) p) :=
  (ear_disc (topAt_disc hp.1 le_rfl (by rwa [hb.qRate_one]) dh df ht hf) hp).congr
    (fun z hz => (chord_high hb (ht z hz) (hf z hz) hp hl).symm)

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
