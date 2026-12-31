module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk.FifthCloseOrder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Wave dressing

Assembly of the two wave operations with extension to the full
cylinder. Then two comparisons with the sharp machine laws: for
the acceleration, with wave delivery via linearization, and for
the cut returns, via detector estimates.

Main result: `Desk.dressing`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped StableAttractors.Price
open ER Fifth

variable [Epoch]

/-- Ingredients for the field-level comparison. -/
public class WaveKit : Prop extends LFKit, QMoves, Sensor where
  geometry : Rims
  lawKit : LawKit
  patch {x : ℋ (X 4)} : Ev (x ∈ readPatch) → Ev (x ∈ work 20)
  detector {k : ℋ ℤ} {Q : ℋ Probe} {x : ℋ (X 4)} :
    (detView k Q).has x → ClearIn x ∧ Ev (x ∈ work 20)
  bus_null : busView.Null (gStar - g0)
  taylor {x : ℝ} {h V : ℋ TenF} :
    eps0 ≤ x → x ≤ 0.05 →
    (workV 20).Band root x (-b) h →
    (workV 20).Band root x (0.2*b) V →
    (workV 20).Bd (-(2*s*z)) V →
    (View.of K readPatch).Null V →
    (workV 20).Band root x (-10*theta)
      (Ep.law.F (gStar + (h + V)) - Ep.law.F (gStar + h) -
        (frozen (lowLF h)).linF (metric (lowLF h)) V)

local notation "Ω" => (workV 20)
local notation "Ωw" => (workV 30)
local notation "Ωu" => (workV 55)
local notation "Ωr" => (View.of K readPatch)
local notation "Ωg" => (View.all K (X 4))

variable {x : ℝ}

/-! ## Wave formation -/

lemma reg_drive [Ladder] :
    Regular (Cuts.range x b) (LowDrive.range b) Cuts.lowDrive where
  good h j _ i := dLow_rapid (h (.inr j) i)
  agrees _ h h' e j _ i hi :=
    trLow_similar (h (.inr j) i) (h' (.inr j) _) (e (.inr j) i hi)
      (by price only : a ≤ 6 * q) 1
  plot {p} hb hp j _ i y := by
    have hb' := fun t ht => hb t ht (.inr j) i
    have ht := TraceOK.plot (m := .arc) (u := fun t => p t (.inr j) i) hb' (hp (.inr j) i)
    refine PowerBall.Plot.normed (ht.map_on (L := fun f => dLow f y) (b := -b)
      (fun t ht => (hb' t ht).bd) ⟨?_, ?_, ?_⟩)
    · exact fun h => (dLow_rapid (TraceOK.of_bd h)).pays y
    · intro _ _ hf hg
      refine .congr .zero ?_
      exact (dLow_add hf hg).mono fun h => (sub_eq_zero.mpr (congrFun h y)).symm
    · intro _ _ _ _
      refine .congr .zero ?_
      exact .all ((sub_eq_zero.mpr (congrFun (dLow_smul ..) y)).symm)

variable {P : ℋ PModule}

def waves [Cur] (P : PModule) (d : Desk) : TenF :=
  waveQ d.1 + P.wave d.1 d.2.lowDrive

lemma reg_args (hx : Closing x) :
    Regular (rough x) waveArgs Prod.fst :=
  ⟨fun h => View.Band.widen h.1 hx.2, fun _ _ _ h => h.1, fun _ h => h.1⟩

lemma tiny [WaveKit] {v : ℋ TenF} (h : Payload v) :
    (Ωw).Band 0 eps0 (-(2*s*z)) v :=
  (WaveKit.geometry.work_reg (levEv 30)).renew_bd h.band.cap h.sup

lemma payload_add {u v : ℋ TenF} (hu : Payload u) (hv : Payload v) :
    Payload (u + v) :=
  ⟨View.bd_of.mpr (fun y hy => (hu.sup.of_val y hy).add (hv.sup.of_val y hy)),
    hu.band.add hv.band, hu.strong.add hv.strong, hu.sensor.add hv.sensor⟩

-- Need only the probe module and actuator contract.

lemma reg_waves [QMoves] [Ladder] (hx : Closing x) (hp : PMoves P) :
    Regular (rough x) payloadRange (waves P) := by
  have hq := QMoves.regular.comp (reg_args hx)
  have hh := hp.regular.comp ((reg_args hx).pair (reg_drive.comp (Regular.id (rough x)).snd))
  exact ⟨fun h => payload_add (hq.good h) (hh.good h),
    fun t u v h => RefTime.Agrees.add (hq.agrees t u v h) (hh.agrees t u v h),
    fun h e => View.Plot.add (hq.plot h e) (hh.plot h e)⟩

/-! ## Masking

We use a subpower cutoff equal to one through work20, supported
in work30. This passes all wave bounds to the full cylinder without
disturbing wave delivery or locus properties.
-/

open Filter Topology

def mask [Cur] : X 4 → ℝ := fog (work 20) (rimDelta ^ 2)

def clip [Cur] (v : TenF) : TenF := fun y => mask y • v y

variable [WaveKit] {v : ℋ TenF} {y : ℋ (X 4)}

lemma thickness : Ev (0 < rimDelta ^ 2) :=
  WaveKit.geometry.deltaPos.mono fun h => pow_pos h _

lemma mask_band {n : ℕ} : (Ωg).Band n 0 0 mask := by
  have h : K.Mag (-0) (rimDelta ^ 2) := by
    simpa using WaveKit.geometry.deltaMag.pow 2
  intro m
  simpa using! fog_band thickness h.lo (work 20) m

lemma clip_inner {w : ℋ TenF} : (Ω).Null (clip w - w) := by
  refine View.Null.zero.germ ?_
  intro y hy
  change Ev (y ∈ work 20) at hy
  evt [hy, thickness] with hy hr
  filter_upwards [fog_eventually_one hr hy (by simpa using hr.le : dist y y ≤ _)] with z hz
  simp [clip, mask, hz]

lemma mask_zero (hy : ¬(Ωw).has y) : Ev (mask =ᶠ[𝓝 y] 0) := by
  obtain ⟨C, hC⟩ := WaveKit.geometry.point
  have hC' : 0 < C := by
    obtain ⟨_, hw⟩ := hC.exists
    exact lt_of_lt_of_le zero_lt_one hw.one_le
  have hsmall : Ev (rimDelta < 5/C) :=
    WaveKit.geometry.deltaCv.ev (gt_mem_nhds (by positivity : (0:ℝ) < 5/C))
  have hnot : Ev (y ∉ work 30) := Ev.not_iff.mpr hy
  evt [hC, hsmall, hnot, thickness] with hw hs hnot hp
  apply fog_eventually_zero hp
  intro w hw20
  have hd : (30-20)*rimDelta/C < dist y w := by
    by_contra! h
    have interior := (hw.work _ (levN 20)).margin _ (levN 30) (by norm_num) w hw20 h
    exact hnot (interior_subset interior)
  apply le_trans _ hd.le
  apply (le_div_iff₀ hC').mpr
  linarith only [mul_nonneg hw.delta.le
    (sub_nonneg.mpr ((lt_div_iff₀ hC').mp hs).le)]

lemma mask_period (τ : RefTime) : Ev (Function.Periodic mask τ.offset) := by
  evt [WaveKit.geometry.mem_work_offset (levEv 20) τ, thickness] with he hp
  exact fog_periodic hp he

lemma clip_off :
    ((Ωg).restrict (fun y => ¬ (Ωw).has y)).Null (clip v) := by
  refine View.Null.zero.germ fun y hy => ?_
  evt [mask_zero hy.2] with h
  filter_upwards [h] with z hz
  simpa [clip] using (congrArg (· • v z) hz.symm)

lemma clip_band {n : ℕ} {g : ℝ} (h : (Ωw).Band n x g v) :
    (Ωg).Band n x g (clip v) := by
  have hm : (Ωw).Band n x 0 mask :=
    mask_band.weaken View.of_sub_all le_rfl (by simp) le_rfl
  have hw : (Ωw).Band n x g (clip v) := by
    simpa using! h.smul_left hm
  intro m y _
  by_cases hy : (Ωw).has y
  · exact hw m y hy
  · exact clip_off _ _ y ⟨trivial, hy⟩

lemma clip_null {d : View K (X 4)} (h : (waveLocus d).Null v) :
    d.bare.Null (clip v) := by
  have hm : (waveLocus d).Cap 0 mask :=
    (mask_band (n := 0)).cap.restrict (View.sub_all_of_bare rfl)
  intro m g y hy
  by_cases hw : (Ωw).has y
  · exact h.smul_left hm _ _ y ⟨hw, hy⟩
  · exact clip_off _ _ y ⟨trivial, hw⟩

lemma mask_bd (y : ℋ (X 4)) : K.Bd 0 (mask y) :=
  (mask_band (n := 0)).bd.all_val y

lemma reg_clip :
    Regular payloadRange (.band Ωg 0 eps0 (-(2*s*z))) clip where
  good h := clip_band (tiny h)
  plot _ hp y _ := by
    by_cases hy : (Ωw).has y
    · exact .smul (.const (mask_bd y).modt) (hp y hy)
    · refine .congr .zero fun t _ => ?_
      evt [mask_zero hy] with h
      simp [clip, h.self_of_nhds]
  agrees {τ u v} _ _ _ h y _ ht := by
    have hd : K.Negl (mask y • (u y - v (y + τ.offset))) := by
      by_cases hy : (Ωw).has y
      · intro g
        simpa using (mask_bd y).smul (h y hy ht g)
      · refine .congr .zero ?_
        evt [mask_zero hy] with he
        simp [he.self_of_nhds]
    apply hd.congr
    evt [mask_period τ] with he
    simp only [clip, smul_sub, he y]

/-- Dress a field with waves; pass cuts through unchanged. -/
def dress [Cur] (P : PModule) (d : Desk) : Desk :=
  (outward d.1 + clip (waves P d), d.2)

lemma reg20 : (Ω).Reg x := WaveKit.geometry.work_reg (levEv 20)

lemma out_null (h : (Ω).Cap x v) : (Ω).Null (outward v - v) := by
  obtain ⟨g, hv⟩ := h
  have ho := (ExtLFKit.outward_band hv).restrict (View.of_sub_all (s := work 20))
  apply reg20.null_of_eq (ho.sub hv).cap
  intro y hy
  change Ev (y ∈ work 20) at hy
  evt [ExtLFKit.outward_eq hv.cap, hy] with he hy
  exact sub_eq_zero.mpr (he hy)

variable [Ladder]

/-- Rough operation and near-identity. -/
lemma rough_dress (hx : Closing x) (hp : PMoves P) : Dressing (dress P) x := by
  have hr := reg_clip.comp (reg_waves hx hp)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro d h
    have hw := View.Band.mono (hr.good h) le_rfl hx.1 (show -(2*s*z) ≤ -b by price only)
    exact ⟨((ExtLFKit.outward_band h.1).add hw).restrict View.of_sub_all, h.2⟩
  · intro τ d d' ht h h' he
    have ho := ExtLFKit.outward_agrees (View.Band.cap h.1) (View.Band.cap h'.1) he.1
    exact ⟨(ho.add (hr.agrees ht h h' he)).mono (fun _ _ => trivial), he.2⟩
  · intro p hb ht
    have ho := ExtLFKit.outward_plot (k := .arc) (h := fun t => (p t).1)
      (fun t h => View.Band.cap (hb t h).1) ht.1
    exact ⟨fun y _ => ho.add (hr.plot hb ht) y trivial, ht.2⟩
  · intro d h
    constructor
    · change (Ω).Band 0 x (- - -(1.1*b)) (outward d.1 + clip (waves P d) - d.1)
      simp only [neg_neg, add_sub_right_comm]
      exact (out_null (View.Band.cap h.1)).band.add
        (((View.Band.widen (hr.good h) hx.1).grow (by price only)).restrict View.of_sub_all)
    · change Cuts.OK _ _ (d.2 - d.2)
      simp only [sub_self]
      exact .zero

/-! ## Sharp acceleration comparison

At sharp field inputs, dressing preserves the LF readings (since
waves vanish at the patch). In addition, the actual LF is close to
the LF prescription used in emission. This and the strong-locus
property allow us to invoke the emission estimate; we can then
linearize and identify the shortfall.
-/

/-- Input and budget data shared by both sharp estimates (`accuracy` and
`returns`). The extra assumptions for each one are separate; the
analyticity and agreement work is all in the rough estimates above. -/
structure Trial (P : ℋ PModule) (x : ℝ) (d : ℋ Desk) : Prop where
  moves : PMoves P
  closing : Closing x
  field : (Ω).Band root x (-uBudget + 0.061) d.1
  paid : Cuts.Paid x (uBudget - 10^7) d.2

namespace Trial
variable {d : ℋ Desk}

omit [WaveKit] in
lemma good (t : Trial P x d) : (rough x).good d :=
  ⟨t.field.mono (Nat.zero_le _) le_rfl (by price only),
    fun o i => ((t.paid o i).mono (by price only)).ok⟩

lemma payload (t : Trial P x d) : Payload (waves P d) :=
  (reg_waves t.closing t.moves).good t.good

omit [WaveKit] in
lemma args (t : Trial P x d) : waveArgs.good d.1 :=
  (reg_args t.closing).good t.good

omit [WaveKit] in
lemma drive (t : Trial P x d) : LowDrive.Good b d.2.lowDrive :=
  reg_drive.good t.good.2

lemma box (t : Trial P x d) : (Machine.box x).good (dress P d) :=
  (rough_dress t.closing t.moves).regular.good t.good

omit [Ladder] in lemma sub30 : (Ω).Sub Ωw := WaveKit.geometry.work_sub (by norm_num)
omit [Ladder] in lemma sub55 : (Ω).Sub Ωu := WaveKit.geometry.work_sub (by norm_num)
omit [Ladder] in lemma subr : (Ωr).Sub Ω := fun _ h => ⟨WaveKit.patch h, .refl⟩

local notation "SafeLF" => (View.Band Ω 0 1.01 (-10))

omit [WaveKit] [Ladder] in
lemma field_one (t : Trial P x d) :
    (Ω).Band 0 1 (-uBudget + 0.061) d.1 :=
  t.field.mono (Nat.zero_le _) (t.closing.2.trans (by norm_num)) le_rfl

omit [WaveKit] in
lemma field_safe (t : Trial P x d) : SafeLF d.1 :=
  t.field_one.mono le_rfl (by norm_num) (by price only)

lemma safe (t : Trial P x d) : SafeLF (dress P d).1 :=
  (View.Band.restrict t.box.1 sub55).mono le_rfl (by price only [t.closing.2]) (by price only)

omit [Ladder] in
lemma field_null (t : Trial P x d) :
    (Ω).Null ((dress P d).1 - (d.1 + waves P d)) := by
  have ho := out_null t.field.cap
  have hn := clip_inner (w := waves P d)
  simpa only [Pi.sub_apply, sub_add_sub_comm] using! ho.add hn

lemma settings (t : Trial P x d) :
    (Ωg).Null (changes (dress P d).1 - changes d.1) := by
  refine WaveKit.lawKit.changes.patch t.safe t.field_safe ?_
  simpa [← sub_sub] using! (t.field_null.restrict subr).add t.payload.sensor

lemma strong (t : Trial P x d) :
    strongView.Null (fullLF (dress P d).1 - fullLF (outward d.1)) := by
  have ho := (ExtLFKit.outward_band t.field_safe).restrict (View.of_sub_all (s := work 20))
  have h := WaveKit.lawKit.changes.patch ho t.field_safe ((out_null t.field.cap).restrict subr)
  have hn := (t.settings.trans h.symm).restrict (View.sub_all_of_bare (d := strongView) rfl)
  have hu : strongView.Null
      (gStar - g0 + (dress P d).1 - (gStar - g0 + outward d.1)) := by
    simpa [dress] using! clip_null t.payload.strong
  exact hu.prod hn

omit [Ladder] in
lemma base : lfView.Band root eps0 (0.11*b) (gStar-g0) := by
  simpa [fullLF, atLF] using! LFKit.fullLF_base.fst

lemma settings_band (t : Trial P x d) :
    lfView.Band root 0 (-(uBudget-10^6)) (changes d.1) := by
  have hf := t.field_one.widen (by norm_num : (1 : ℝ) ≤ 1.01)
  have hg := (WaveKit.lawKit.changes.rough hf (by price only)).restrict
    (View.of_sub_all (s := work 55))
  intro n
  exact (hg n).mono le_rfl (by price only)

lemma sharp (t : Trial P x d) : Machine.Sharp x (dress P d) := by
  refine ⟨t.box, t.paid, ?_⟩
  have hv : (Ωg).Band root x (0.11*b) (dress P d).1 :=
    (ExtLFKit.outward_band (t.field.grow (by price only))).add
      (((clip_band t.payload.band).widen t.closing.1).grow (by price only))
  have hm := (base.widen t.closing.1).add (hv.restrict View.of_sub_all)
  exact hm.prod ((t.settings_band.mono le_rfl (by price only [t.closing.1]) (by price only)).of_null
    (t.settings.symm.restrict View.of_sub_all))

lemma lf_good (t : Trial P x d) : LFGood z b (lowLF d.1) :=
  ((LFKit.lowLF_rough t.field_one (by price only)).grow (by price only)).restrict View.of_sub_all

/-- Compare the metric entries using three errors: baseline, waves and
low-vs-outward. The settings agree to all orders. -/
lemma close (t : Trial P x d) :
    lfView.Bd (-(0.45*s*z)) (fullLF (dress P d).1 - lowLF d.1) := by
  refine View.bd_of.mpr fun y hy => ?_
  have hb := (LFKit.fullLF_base_sup.of_val y hy).fst
  have hw := (clip_band (tiny t.payload)).bd.all_val y
  have hc := (ExtLFKit.low_outward t.field).all_val y
  have hv : K.Bd (-(0.45*s*z)) ((gStar-g0) y + (dress P d).1 y - low d.1 y) := by
    refine (((hb.mono ?_).add (hw.mono ?_)).sub (hc.mono ?_)).congr ?_
    · price only
    · price only
    · price only
    evt []
    simp only [fullLF, atLF, dress, Pi.add_apply, Pi.zero_apply, add_zero, Pi.sub_apply]
    abel
  exact hv.prodMk ((t.settings.bd _).all_val y)

omit [Ladder] in
/-- Additivity of shortfalls where the waves are regular. -/
lemma shortfall_add {A B : ℋ Album} {u : ℋ Fifth.Low} {f g : ℋ TenF}
    (hf : Payload f) (hg : Payload g) :
    (Ω).Null
      (shortfall (A+B) u (f+g) - (shortfall A u f + shortfall B u g)) := by
  refine View.Null.zero.germ ?_
  intro y hy
  have hw := (sub30 y hy).1
  evt [hf.band.uc y hw 2 le_top, hg.band.uc y hw 2 le_top] with hf hg
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with z hf hg
  simp only [shortfall, raster_add, Pi.sub_apply, Pi.add_apply, Frozen.linF_apply_add _ _ hf hg,
    add_sub_add_comm, sub_self]

lemma transfer_F (t : Trial P x d) :
    (Ω).Null (law.F (gStar + (dress P d).1) - law.F (gStar + (d.1 + waves P d))) := by
  have ha : SafeLF (d.1 + waves P d) :=
    t.field_safe.add (((tiny t.payload).restrict sub30).mono le_rfl (by price only) (by price only))
  have cap : ∀ v : ℋ TenF, SafeLF v → (Ω).Cap 1.01 (law.F (gStar + v)) :=
    fun _ h => (WaveKit.lawKit.F.rough h (by price only) le_rfl).cap
  apply reg20.null ((cap _ t.safe).sub (cap _ ha))
  have he := WaveKit.lawKit.F.agrees t.safe ha
    (RefTime.here_agrees.mpr (fun y hy g => (t.field_null.bd g).of_val y hy))
  exact fun g => View.bd_of.mpr fun y hy => RefTime.here_agrees.mp he y hy g

local notation "Error" => (View.Low Ω root (-(5*theta)))

lemma expansion (t : Trial P x d) :
    Error (law.F (gStar + (dress P d).1) - law.F (gStar + d.1) -
      (frozen (lowLF d.1)).linF (metric (lowLF d.1)) (waves P d)) := by
  have ht := WaveKit.taylor t.closing.1 t.closing.2 (t.field.grow (by price only))
    ((t.payload.band.restrict sub30).mono le_rfl t.closing.1 (by price only))
    (t.payload.sup.restrict sub30) t.payload.sensor
  have ht' := ht.grow (show _ ≤ -(5*theta) by price only)
  refine ((t.transfer_F _ _).add ht'.low).congr ?_
  evt []
  funext y
  simp only [Pi.sub_apply]
  abel

lemma probe_share (t : Trial P x d) :
    (Ω).Null
      (shortfall (albumQ + P.album) (lowLF d.1, d.2.lowDrive) (waves P d)
        - shortfall P.album (lowLF d.1, d.2.lowDrive) (P.wave d.1 d.2.lowDrive)) := by
  refine (shortfall_add (QMoves.regular.good t.args)
    (t.moves.regular.good (x := (d.1, d.2.lowDrive)) ⟨t.args, t.drive⟩)).trans ?_
  simpa using! QMoves.solves t.args t.drive

variable {M : ℋ Machine} {F est : ℋ Feed}

/-- Combine the emission estimate, actuator delivery, Taylor expansion
and zero probe shortfall. -/
lemma accuracy (t : Trial P x d) (hm : Finalist P M) (hd : Delivery d.1 F est)
    (hc : Carries P.act d.1 est d.2.lowDrive) :
    DeliveryAccuracy
      (law.F (gStar + d.1) - M.noise d.1 - deliveryTarget d.1 F - M.residual (dress P d)) := by
  have he := hm.emission t.closing t.sharp (t.field.grow (by price only))
    t.strong t.lf_good t.close
  obtain ⟨σ, hs, h⟩ := t.moves.delivers hd hc
  refine ⟨σ, hs, (((h.sub he).sub t.expansion).sub (t.probe_share _ _)).congr ?_⟩
  evt []
  funext y
  simp only [shortfall, Fifth.Low.lf, dress, Pi.sub_apply, Pi.neg_apply]
  abel

/-! ## Bus and detector comparison

For the reply estimate, we can compute readings on any quiet
representative of LF on the bus. There the P wave is absent; we can
also use a quieter replacement for the Q wave itself. This replacement
is valid at the detector as well, so to compare the resulting readings
to ideal probe samples we need only deal with detector contamination
by the engine response itself. The detector estimate on that response
(slow field, plus a gain through root) suffices.
-/

variable {i : ℋ ℤ} {j : ℋ Probe} {k : ℋ Bool}

omit [Ladder] in
lemma det_sub : (detView i j).Sub ((Ω).restrict ClearIn) := fun _ h =>
  ⟨⟨(WaveKit.detector h).2, (WaveKit.detector h).1⟩, .refl⟩

local notation "U" => (uBudget - 0.061)
local notation "δ" => (-uBudget - 0.09*b)

/-- The engine response (or any locally indistinguishable field) splits
into a low-frequency field and a high-accuracy remainder on the detector.
So the boosted reading of this term is tiny. -/
lemma faint {v h : ℋ TenF} (hs : HasSlow (K.val ^ U • h))
    (hn : (detView i j).Null (v - h)) :
    (detView i j).Cap 0.051 v ∧ K.Bd δ (sensor i j k v) := by
  obtain ⟨y, hy, hh⟩ := hs
  let w : ℋ TenF := K.val ^ (-U) • y
  have hp := (K.pow_mag (-U)).bd
  have hw : (detView i j).Cap a w := (hy.restrict det_sub).const_smul hp.modt
  have hv : (detView i j).Band root 0.051 (-U + -0.1*b) (v - w) := by
    refine (hn.band.add (((hh.const_smul hp).widen (by norm_num)).restrict
      (det_sub.trans View.restrict_sub))).congr ?_
    evt []
    funext z
    simp [w, smul_sub, smul_smul, ← Real.rpow_add K.pos]
  have l := Sensor.law i j k
  have l₁ : K.Bd δ (sensor i j k (v - w)) :=
    (l.low hv.cap hv.low).mono (by price only [abs_lt.mp s_close])
  have l₂ := l.deaf (by price only) hw δ
  have hw' := hw.mono (by price only : a ≤ 0.051)
  refine ⟨by simpa using hv.cap.add hw', ?_⟩
  have l₃ := l.add hv.cap hw' δ
  simpa using! l₃.add (l₁.add l₂)

lemma clean_reading (t : Trial P x d) (hs : HasSlow (K.val ^ U • d.1)) {f : ℋ TenF}
    (hn : (detView i j).Null (f - waveQ d.1 - d.1)) :
    K.Bd δ (sensor i j k f - sampleQ d.1 i j k) := by
  have sub : (detView i j).Sub Ω := det_sub.trans View.restrict_sub
  have hp : Payload (waveQ d.1) := QMoves.regular.good t.args
  have hq : (detView i j).Cap 0.051 (waveQ d.1) :=
    (hp.band.restrict (sub.trans sub30)).cap.mono (by price only)
  obtain ⟨hd, hb⟩ := faint (k := k) hs hn
  refine (((Sensor.law i j k).add hd hq δ).add hb).congr ?_
  evt [QMoves.sample_eq] with he
  rw [he, sub_add_cancel]
  abel

lemma returns (t : Trial P x d) (hm : Finalist P M)
    (hs : HasSlow (K.val ^ U • d.1)) (hc : Clean (K.val ^ U • d.1)) :
    ∃ Y : ℋ Samples,
      (∀ i : ℋ ℤ, K.Bd δ (Y i - sampleQ d.1 i)) ∧
      Cuts.Paid x (uBudget + 10^5)
        (M.reply (dress P d) - returnTpl (feedback P) d.2 Y) := by
  obtain ⟨w, hw, hb, hd⟩ := QMoves.bus t.args hc
  let f : ℋ TenF := outward d.1 + clip w
  have hf : lfView.Band root x (-(uBudget-10^6)) f := by
    refine View.Band.restrict ?_ View.of_sub_all
    exact (ExtLFKit.outward_band (t.field.grow (by price only))).add
      ((clip_band hw).mono le_rfl t.closing.1 (by price only))
  refine ⟨Machine.readings (atLF f d.1), fun i => ?_, ?_⟩
  · refine .pi fun j => .pi fun k => t.clean_reading hs ?_
    have h₁ := (out_null t.field.cap).add (clip_inner (w := w))
    apply ((h₁.restrict (det_sub.trans View.restrict_sub)).sub (hd i j)).congr
    evt []
    funext y
    simp only [f, atLF, Pi.add_apply, Pi.sub_apply]
    abel
  · apply hm.send t.closing t.sharp
      (hf.prod (t.settings_band.widen (by price only [t.closing.1]))) t.settings_band
    have hu := t.moves.bus t.args t.drive
    have hv : busView.Null (gStar-g0 + (dress P d).1 - f) := by
      apply (WaveKit.bus_null.add (clip_null (hb.add hu))).congr
      evt []
      funext y
      simp only [clip, waves, dress, f, Pi.sub_apply, Pi.add_apply, smul_add, smul_sub]
      abel
    exact hv.prod (t.settings.restrict (View.sub_all_of_bare rfl))

end Trial

/-- Commanding the Q and P modules together gives a rough-regular
dressing map. At sharp input with commands it reduces the residual
to the target, with corresponding sharp accuracy on detector
samples and on programmed returns. -/
public theorem dressing (P : ℋ PModule) (M : ℋ Machine)
    (hp : PMoves P) (hm : Finalist P M) :
    ∃ W : ℋ (Desk → Desk), Quality P M W := by
  refine ⟨dress P, fun hx => rough_dress hx hp, .all (fun _ => rfl), ?_⟩
  intro x h F est c hx hh hs hd hc hp'
  have t : Trial P x (h, c) := ⟨hp, hx, hh, hp'⟩
  exact ⟨t.accuracy hm hd hc, t.returns hm hs hd.clean⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk
