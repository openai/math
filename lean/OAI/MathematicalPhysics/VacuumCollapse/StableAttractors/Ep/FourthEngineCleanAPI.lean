module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineClean -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

-- internal

/-!
# Clean variations and low prescriptions

Cleanliness is a value test on first variations at the nominal metric.
We show here how it passes through making an LF prescription. The values
first improve to control through about one eighth of the stock of derivatives,
by interpolation. The LF jet agrees to quadratic order with the line from
nominal, so the gain comes through.

We also use this LF comparison in a wave test of the full law, this time
through the full stock of derivatives. Although the LF metric is accurate in
only a fraction of those derivatives, a tame quadratic estimate applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Tactic.Generic

-- begin internal

namespace JetEst
open scoped Accelerate FastAdditive
open ER Fifth Filter Topology
open ER.Inp hiding p q r

/-- Jet supported on the metric slots. -/
def solo (h : TenF) : X 4 → Inp ℝ := withData h 0

lemma solo_eq (h : TenF) : solo h = (0 : Frozen).input h := by
  rw [solo, ← Frozen.data_zero]; rfl

lemma solo_sub (h : TenF) (d : X 4 → Data ℝ) :
    withData h d - solo h = withData 0 d := by
  funext x i
  have he := congrFun (congrFun withData_zero x) i
  cases i with
  | data => exact sub_zero _
  | _ => exact (sub_self _).trans he.symm

section
open scoped Price

variable [Epoch]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : Inp ℝ → E} {h f : ℋ TenF} {x : ℋ (X 4)} {y r : ℝ}

open Lab (tf)

/-! ## LF packaging -/

section LF

variable {a m : ℝ} {l : ℋ LF} {M : ℋ (ℤ → ℝ)}

omit [Epoch] in
lemma closed (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : X 4) (i j : Fin 4) :
    pd i (fun y : X 4 => (X.cons (f (y 0)) 0 : X 4)) x j =
    pd j (fun y : X 4 => (X.cons (f (y 0)) 0 : X 4)) x i := by
  let g (k : Fin 4) (y : X 4) := (X.cons (f (y 0)) 0 : X 4) k
  have hg (k) : DifferentiableAt ℝ (g k) x := by
    induction k using Fin.cases with
    | zero => exact (hf _).comp x (differentiableAt_apply _ x)
    | succ => exact differentiableAt_const _
  change pd i (fun y k => g k y) x j = pd j (fun y k => g k y) x i
  rw [pd_pi _ hg, pd_pi _ hg]
  change pd i (g j) x = pd j (g i) x
  have z (k) : pd k (g 0) x = (X.cons (deriv f (x 0)) 0 : X 4) k :=
    congrFun (scaleTime_grad (hf (x 0)).hasDerivAt) k
  have s (k : Fin 3) (l) : pd l (g k.succ) x = 0 := pd_const ..
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  · rw [s, z]; rfl
  · rw [z, s]; rfl
  · rw [s, s]

lemma lowClean
    (hz : Ev (∀ x, Raw.z ((frozen l).a x) = X.cons (-1 + scaleZ M (x 0)) 0))
    (hf : (workV a).Low (root/8) m (frozen l).f)
    (hF : (workV a).Low (root/8) m ((frozen l).F (metric l)))
    (hC : (workV a).Low (root/8) m ((frozen l).C (metric l)))
    (hE : (workV a).Low (root/8) m ((frozen l).ein (metric l))) :
    LowClean a m l M := by
  refine ⟨⟨?_, hC.bd, hF.bd, hf.bd⟩, hz, hF, hC, hE, hf⟩
  intro x _
  evt [hz] with hz
  rw [show Raw.z ∘ (frozen l).a = _ from funext hz]
  exact closed (fun t => -1 + scaleZ M t)
    (((scaleZ_smooth M).differentiable (by simp)).const_add _) x

lemma lowCongr (h : LowClean a m l M) {l' : ℋ LF} (he : Ev (l = l')) :
    LowClean a m l' M := by
  apply lowClean _ (h.f.congr _) (h.acc.congr _) (h.gauge.congr _) (h.ein.congr _)
  all_goals
    evt [he, h.z] with he hz
    rw [← he]
  exact hz

lemma metric0 [Cur] : metric 0 = g0 := add_zero _

end LF

variable [Lab]

lemma frozen0 : Ev (frozen 0 = frozenStar) := by
  evt [tf.now] with ht
  change Frozen.mk (frozenStar.a + 0) 0 (frozenStar.f + 0) = _
  rw [add_zero, add_zero, ← show frozenStar.lam = 0 from ht.freeze_lam _]

lemma fNull : w55.Null (frozen 0).f :=
  (tf.f.restrict View.of_sub_all).congr (frozen0.mono fun e => congrArg _ e.symm)

lemma nominal [Ladder] {a : ℝ} (hs : (workV a).Sub w55) : LowClean a (-50*theta) 0 0 := by
  apply lowClean _ (fNull.restrict hs _ _) ((Lab.lowF.restrict hs).congr _)
    ((Lab.lowC.restrict hs).congr _) ((Lab.lowEin.restrict hs).congr _)
  all_goals
    evt [frozen0, tf.now] with he ht
    simp only [he, metric0]
  intro x
  simpa only [frozenStar, sub_self] using ht.freeze_z gStar x

/-! ## LF jet and estimates -/

/-- LF prescription with an arbitrary f-slot increment. -/
def load [Cur] (h f : TenF) : LF :=
  fun x => (Ep.low h x, drive h x, f x)

/-- Low prescription jet. Compare `probe h f`, the full prescription analog. -/
def packed [Cur] (h f : TenF) : X 4 → Inp ℝ :=
  (frozen (load h f)).input (metric (load h f))

lemma actual_load [Ladder] (s : Mild y h) : Ev (load h (reply h) = lowLF h) := by
  evt [s.changes_eq] with he
  exact funext fun x => congrArg (Prod.mk _) (congrFun he.symm x)

lemma load_z (h f : ℋ TenF) :
    Ev (∀ x, Raw.z ((frozen (load h f)).a x) =
      X.cons (-1 + scaleZ (scaleCoeff h) (x 0)) 0) := by
  evt [tf.now] with ht
  intro x
  change Raw.z (frozenStar.a x) + (Raw.z (gaugeMap h x) +
    X.cons (scaleZ (scaleCoeff h) (x 0)) 0) = _
  rw [frozenStar, ht.freeze_z, ht.gaugeMap_z, sub_self, scaleZ_zero, Pi.zero_apply,
    add_zero, zero_add]
  funext i
  induction i using Fin.cases
  · rfl
  · exact zero_add _

/-- Increment from nominal low jet. -/
def packStep [Cur] (h f : TenF) : X 4 → Inp ℝ :=
  (slots (drive h) f).input (Ep.low h)

variable [Ladder] [LFKit]

lemma packed_eq (hh : w20.Band root r y h) (hx : w20.has x) (f : ℋ TenF) :
    Ev (packed h f =ᶠ[𝓝 x] lowJet + packStep h f) := by
  evt [packSlots_data h f (Lab.nest x hx).1, Lab.gLow.uc _ (Lab.nest x hx).1 2 le_top,
    (ExtLFKit.low_band hh).uc _ (View.of_sub_all x hx).1 2 le_top] with hd hg hh
  exact (withData_congr .rfl hd).trans (withData_add hg hh _ _)

/-- Full reserve for the prescription in the regime of interest. -/
lemma packed_ready (hh : w20.Band root r (-b) h)
    (hf : allV.Band 0 0 (-b+1) f) (hr : eps0 ≤ r) :
    Ready (work 20) root r (packed h f) := by
  have hz : z ≤ r := by price only [hr]
  have hb : allV.Band root z (-b+1) (packStep h f) :=
    ((boost (ExtLFKit.low_band hh) (by price only)).grow (by price only)).input
      (bandSlots ((drive_band hh.bd).grow (by price only)).of_slow hf.of_slow)
  apply (Lab.low20.mono le_rfl hz).step (b := -b+1) _ (by price only)
  apply ((hb.widen hz).restrict View.of_sub_all).germ
  exact fun _ hx => (packed_eq hh hx f).mono fun e =>
    e.mono fun _ hz => (sub_eq_of_eq_add' hz).symm

lemma solo_approx (hh : w20.Band root r y h) (hr : eps0 ≤ r) :
    w20.Band (root/8) r (y - 70*theta) (solo (Ep.low h - h)) := by
  have hi : root/8 + 2 ≤ root := by price only
  have ha := ExtLFKit.low_approx hh hi
  have hc := (((ExtLFKit.low_band hh).cap.mono (by price only [hr])).restrict
    View.of_sub_all).sub hh.cap
  exact (((Lab.reg20.mono (by price only [hr])).renew hc ha).grow
    (by rw [Nat.cast_sub hi]; price only)).withData .zero

/-- LF versus full prescription, same f-slot. -/
lemma packed_approx (hh : w20.Band root r (-b) h) (hr : eps0 ≤ r) (f : ℋ TenF) :
    w20.Band (root/8) r (-70*theta) (packed h f - probe h f) := by
  apply (((Lab.gap.restrict Lab.nest).widen (by price only [hr])).add
    ((solo_approx hh hr).grow (by price only))).germ
  intro x hx
  evt [packed_eq hh hx f, (ExtLFKit.low_band hh).uc _ (View.of_sub_all x hx).1 2 le_top,
    hh.uc x hx 2 le_top] with he hl hh
  let d := (slots (drive h) f).data
  have hd : solo (Ep.low h - h) =ᶠ[𝓝 x] packStep h f - launch h f := by
    simpa only [sub_self] using! withData_sub hl hh d d
  filter_upwards [he, hd] with z he hd
  simp only [Pi.sub_apply, Pi.add_apply, probe] at he hd ⊢
  rw [he, hd]
  abel

/-! ## Low cleanliness

We consider a washed variation h, growth y, and make the LF prescription.
Through the low reserve, the LF jet tracks a linear path to quadratic order.
Thus we can go directly by Taylor at nominal, relying on the gain both at
nominal and in the line variation. This argument is insensitive to
replacing the actual reply by its linearization.
-/

/-- Growth regime and acceptable reply. -/
structure Rinse (y : ℝ) (h f : ℋ TenF) : Prop where
  w : Washed y h
  lo : -uBudget ≤ y
  hi : y ≤ -(1.69*b)
  slot : allV.Band 0 0 (-3*b) (f - linReply h)

namespace Rinse

variable (s : Rinse y h f)
include s

omit [Lab] [LFKit] in
lemma band : w20.Band root 0.05 (-b) h :=
  s.w.band.grow (by price only [s.hi])

omit [LFKit] in
lemma stress : w20.Low (root/8) (y - 0.14*b) (frozen (load h f)).f := by
  have hf : allV.Band 0 0 (y - 0.14*b) f :=
    ((s.slot.grow (by price only [s.lo])).add
      (s.w.linReply_band.grow (by price only))).congr (Ev.all (sub_add_cancel ..))
  exact (tf.f _ _ |>.add (View.band_slow_iff.mp hf _)).restrict View.of_sub_all

lemma track : w20.Band (root/8) 0.05 (-3*b) (packed h f - jetStar - line h) := by
  apply (((packed_approx s.band (by price only) f).grow (by price only)).add
    (bandPad (s.slot.restrict View.of_sub_all).of_slow)).congr
  evt []
  rw [← launch_sub_f h, probe]
  change _ + (launch h f - line h) = _
  abel

lemma residual (hg : Gain φ y h) (he : Rated φ)
    (hs : w55.Low (root/8) (-80*theta) (fun x => φ (jetStar x))) :
    w20.Low (root/8) (y - 0.14*b) (fun x => φ (packed h f x)) :=
  (((compare_line (s.w.band.grow (by price only [s.hi])) s.track he hs).grow (by price only [s.lo])).add
    ((hg.low s.w he).grow (by price only))).congr (Ev.all (funext fun _ => sub_add_cancel ..))

lemma result : LowClean 20 (y - 0.14*b) (load h f) (scaleCoeff h) :=
  lowClean (load_z ..) s.stress
    (s.residual s.w.F Lab.rF Lab.starF)
    (s.residual s.w.C Lab.rC Lab.starC)
    (s.residual s.w.Ein Lab.rEin Lab.starEin)

end Rinse

omit [Ladder] [LFKit] in
lemma wash {v : ℝ} (hh : Clean ((K.val ^ v) • h)) : Washed (-v) h := by
  have t : K.Bd (-v) ((K.val ^ v)⁻¹) := (K.pow_mag v).inv.bd
  have e [Cur] : (K.val ^ v)⁻¹ • K.val ^ v • h = h :=
    inv_smul_smul₀ (Real.rpow_pos_of_pos K.pos _).ne' _
  simpa only [add_zero, e] using
    (washed_zero_iff.mpr hh).smul t

lemma kit : CleanKit where
  zero := washed_zero_iff.mp .zero
  add hh hg := washed_zero_iff.mp ((washed_zero_iff.mpr hh).add (washed_zero_iff.mpr hg))
  smul ht hh := washed_zero_iff.mp (by
    simpa only [add_zero] using (washed_zero_iff.mpr hh).smul ht)
  echo i {_} hh := washed_zero_iff.mp ((washed_zero_iff.mpr hh).echo i)
  nominal := nominal .refl
  nominal20 := nominal Lab.nest
  f_null := fNull
  actual {v h} hv hw hh := by
    have w := wash hh
    have l : Mild (-v) h := ⟨w.band.low.lower (by price only), by price only [hv]⟩
    have s : Rinse (-v) h (reply h) := ⟨w, neg_le_neg hw, neg_le_neg hv,
      l.blemish_band.grow (by price only [hv])⟩
    rw [neg_add, ← sub_eq_add_neg]
    exact lowCongr s.result (actual_load l)
  line {v t h} hv hw ht hh := by
    have w := (washed_zero_iff.mpr hh).smul ht
    rw [add_zero] at w
    have s : Rinse (-v) (t • h) (linReply (t • h)) :=
      ⟨w, neg_le_neg hw, neg_le_neg hv, by simp only [sub_self]; exact .zero⟩
    simp only [neg_add, ← sub_eq_add_neg, ← scaleCoeff_smul]
    apply lowCongr s.result
    exact LFKit.linLowLF_smul (hh.band.cap.mono (by norm_num)) t

/-! ## Wave test

Let h be a small background variation, V a wave. Adding V to h barely
changes the feedback, since V is absent at sensors. It also scarcely
changes **low** jets. Compare both resulting full jets with the LF jet
from h alone. This is the Taylor center. Each difference:

* in value it is extremely small;
* through full reserve its overage (positive growth) is much less
  than the value gain.

The tame Taylor remainders at full reserve are therefore still extremely
small; to compare the F's we need just compare the *linear* terms, which
gives the frozen wave residual.
-/

def center [Cur] (h : TenF) := packed h (reply h)

structure Surf (r : ℝ) (h V : ℋ TenF) : Prop where
  lo : eps0 ≤ r
  hi : r ≤ 0.05
  background : w20.Band root r (-b) h
  wave : w20.Band root r (0.2*b) V
  tiny : w20.Bd (-(2*s*z)) V
  absent : patchV.Null V

namespace Surf

variable {V : ℋ TenF} (w : Surf r h V)
include w

section
omit [LFKit]

omit [Lab] in
lemma base : Mild (-b) h := ⟨w.background.low.lower (by price only), by price only⟩

omit [Lab] [Ladder] in
lemma pos : 0 ≤ r := (Epoch.tiny_pos _).le.trans w.lo

lemma lowWave : w20.Low 2 (-70*theta) V :=
  (boost ((Lab.reg20.mono w.pos).renew_bd w.wave.cap w.tiny) w.hi).low.grow (by price only)

lemma crest : Mild (-b) (h+V) := ⟨w.base.low.add (w.lowWave.grow (by price only)), w.base.neg⟩

lemma sole : w20.Null (filled (h+V) - filled h - solo V) := by
  have hf := Port.patch.replyDiff w.crest w.base
    (by simpa only [add_sub_cancel_left] using! w.absent)
  have ha := Port.patch.driveNull w.absent
  have hl : w20.Null (launch V (reply (h+V) - reply h) - solo V) := by
    change w20.Null (withData _ _ - solo _)
    simp only [solo_sub]
    exact (View.Null.withData .zero (View.Null.data ha .zero hf)).restrict View.of_sub_all
  simp only [filled, probe, add_sub_add_left_eq_sub]
  apply hl.germ
  intro x hx
  evt [launch_add w.base.low w.lowWave hx (reply h) (reply (h+V) - reply h)] with he
  rw [add_sub_cancel] at he
  exact he.mono fun z hz =>
    congrArg (· - solo V z) (sub_eq_of_eq_add' hz).symm

/-- Absolute bound at background (not crest). -/
lemma fullBand : w20.Band root r inLoss (filled h) := by
  have nom := Lab.star20.mono le_rfl (show 2*p ≤ r by price only [w.lo])
  exact (nom.step (filled_band (boost w.background w.hi) (by price only)) (by price only)).band

end

lemma ready : Ready (work 20) root r (center h) :=
  packed_ready w.background
    (w.base.reply_band.grow (by price only)) w.lo

omit w in
def Gap (r : ℝ) (j : ℋ (X 4 → Inp ℝ)) : Prop :=
  w20.Band root r b j ∧ w20.Low 0 (-70*theta) j

lemma gap : Gap r (filled h - center h) :=
  ⟨(w.fullBand.sub w.ready.band).grow (by price only),
    ((packed_approx w.background w.lo (reply h)).neg.low.lower (Nat.zero_le _)).congr
      (Ev.all (funext fun _ => neg_sub ..))⟩

omit [LFKit] in
lemma soloGap : Gap r (solo V) :=
  ⟨((boost w.wave w.hi).grow (by price only)).withData .zero,
    w.lowWave.withData .zero⟩

lemma crestGap : Gap r (filled (h+V) - center h) := by
  have id [Cur] :
      filled (h+V) - center h =
      (filled (h+V) - filled h - solo V + solo V) + (filled h - center h) := by
    rw [sub_add_cancel, sub_add_sub_cancel]
  simp only [id]
  exact ⟨(w.sole.band.add w.soloGap.1).add w.gap.1,
    ((w.sole 0 _).add w.soloGap.2).add w.gap.2⟩

lemma taylor (g : ℋ TenF) (hg : Gap r (filled g - center h)) :
    w20.Band root r (-10*theta) (fun z =>
      localF (filled g z) - localF (center h z) -
      fderiv ℝ localF (center h z) (filled g z - center h z)) :=
  (Lab.rF.expr.quad_tame w.ready hg.1 hg.2.bd (by price only) (by price only) w.pos).grow
    (by price only)

lemma compare :
    w20.Band root r (-10*theta) (fun z =>
      localF (filled (h+V) z) - localF (filled h z) -
      fderiv ℝ localF (center h z) (solo V z)) := by
  have dl := (w.sole.band (b := -20*theta)).apply (Lab.rF.grad.band w.ready)
  apply (((w.taylor _ w.crestGap).sub (w.taylor _ w.gap)).add
    (dl.grow (by price only))).congr
  evt []
  funext z
  simp only [Pi.sub_apply, map_sub]
  abel

lemma result :
    w20.Band root r (-10*theta)
      (law.F (gStar + (h + V)) - law.F (gStar + h) -
        (frozen (lowLF h)).linF (metric (lowLF h)) V) := by
  apply w.compare.germ
  intro x hx
  evt [w.base.lawF_eq hx, w.crest.lawF_eq hx,
    w.ready.goodNear hx, actual_load w.base] with h₁ h₂ hg he
  rw [← he]
  refine (h₂.sub h₁).sub ?_
  filter_upwards [hg] with z hz
  rw [fderiv_localF hz, solo_eq]
  rfl

end Surf
end

end JetEst
open JetEst

-- end internal

open ER Fifth

public theorem cleanKit : Usually CleanKit := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    have : LFKit := demand% lfKit
    exact kit

/-- A high-frequency wave that is very tiny in low derivatives,
not seen on the reading patch, contributes by linearization at
the low prescription, up to a term that is still very tiny through
the full stock of derivatives. -/
public theorem wave_taylor :
    Usually (∀ {x : ℝ} {h V : ℋ TenF},
      eps0 ≤ x → x ≤ 0.05 →
      (workV 20).Band root x (-b) h →
      (workV 20).Band root x (0.2*b) V →
      (workV 20).Bd (-(2*s*z)) V →
      (View.of K readPatch).Null V →
      (workV 20).Band root x (-10*theta)
        (law.F (gStar + (h + V)) - law.F (gStar + h) -
          (frozen (lowLF h)).linF (metric (lowLF h)) V)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Lab := demand% Lab.usually
    have : LFKit := demand% lfKit
    intro x h V lo hi bg w t a
    exact Surf.result ⟨lo, hi, bg, w, t, a⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
