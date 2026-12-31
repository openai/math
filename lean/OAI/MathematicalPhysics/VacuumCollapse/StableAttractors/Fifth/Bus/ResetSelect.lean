module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetIterate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusSensorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneGatePatchSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetInterface
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Detector selection by twisting along the rays

Here we verify that probe-carrier modulation of the three payloads has
all the selection properties needed in the source calculation. We
shift along any one ray and use the twist law on actual token profiles,
not their leading-order models. The total output pitch can be set to 1.

- Shift along output ray: at sub-probe LF the detector beat is
  forced silent (in powers).
- Shift along input ray: at zero LF, even replacing that input
  arbitrarily (within budget), after the smoother zero in powers.
- This gives the hypotheses of `Iterate` (`Selective`).
- Together with aperture, these shifts also give the detuning
  hypotheses, so even on higher caps, `reply` depends only on
  LF in a small neighborhood.

We also package the general consequences for a detector sensor:
- the extension by rescaling works with any normalization
  (`Primed.represent`);
- gain on low derivatives by blurring and sub-probe silence.

Then: `DetectorOK`; also `Sensor` up to principal response `Lead`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option linter.unusedSectionVars false -- uniform standing hypotheses

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open scoped Accelerate FastAdditive
open Ep (K q qbar)

variable [Epoch] [Ladder] [Standing]
open scoped Standing

open Ep (LFGood)

namespace Reset

/-! ### Selectivity of a detector head -/

local notation "pband" => (qbar-Ep.a)

/-- Conditions on a detector head with a probing frequency. -/
structure Listening (r : ℋ Reset) (ω : ℋ ℝ) : Prop extends HeadGood r where
  freq : K.Mag qbar ω
  gap (i : Option (Fin 3)) : K.Mag 0
    (dotProduct Soft.pole (r.first.collision.atLeg i).ray)

variable {r : ℋ Reset} {ω : ℋ ℝ}

lemma initial_leaf [Cur] (r : Reset) (ω : ℝ) (i : Fin 3) :
    r.initial ω (r.first.leaf i) =
      Imprint.detector r.first.collision r.first.tx (r.triple 1) (carrier ω) i := by
  fin_cases i <;> simp [initial, first, (Beat.leaf_inj _).eq_iff]

namespace Listening
variable (h : Listening r ω)
include h

lemma carrier_bd : K.Bd pband (carrier ω) := by
  unfold carrier
  dominance only [h.freq]

lemma carrier_ray (i : Option (Fin 3)) :
    K.Mag pband (dotProduct (carrier ω) (r.first.collision.atLeg i).ray) := by
  simp_rw [carrier, smul_dotProduct, smul_eq_mul]
  dominance only [h.freq, h.gap i]

lemma collision : Collision.Reg K r.first.collision := h.detector.collision

lemma triple : Far.Triple.Reg K (r.triple 1) := h.toHeadGood.brush.triple

lemma active (i : Fin 3) : Token.Active (r.first.tok (r.first.leaf i)) :=
  h.detector.active (by simp)

lemma target (i : Fin 3) :
    Token.Target (1.5*q) (-20*q) (r.initial ω (r.first.leaf i)) := by
  simp_rw [initial_leaf]
  let c := -(3*Imprint.mask)
  have a : Token.Target pband c
      (Imprint.detector r.first.collision r.first.tx (r.triple 1) (carrier ω) i) := by
    intro x
    simpa only [c, neg_neg] using
      Imprint.sym_detector h.collision h.detector.tx h.triple (by price) h.carrier_bd i x
  exact a.mono (by price) (by unfold c; price)

lemma far (i : Fin 3) (x : ℋ (X 3)) (hx : ¬K.Bd (-0.89*q) x) :
    K.Negl (r.initial ω (r.first.leaf i) x) := by
  apply Scale.Negl.zero.congr
  simp_rw [initial_leaf]
  by_contra! hf
  apply hx
  refine Scale.Bd.mono (Scale.Bd.of_le (b := -Imprint.taper) ?_) (by price)
  evt [Ev.not_iff.mpr hf] with hx
  exact (Imprint.detector_supp (Ne.symm hx)).le

lemma primed : Primed r ω :=
  ⟨h.toHeadGood, h.freq, by
    refine ⟨by price, by price, by price, fun {_} _ => h.target _, ?_⟩
    intro i _ x hx
    apply h.far _ _
    intro hf
    have ha := h.active i
    have he := hf.ev_lt ha.radius.2 (by price)
    apply Ev.const_iff.mp
    evt [he, hx, ha.positive] with e g p
    rw [Real.norm_of_nonneg p.le] at e
    exact (not_lt_of_ge g.le) e⟩

end Listening

lemma cis_bd (x : ℋ ℝ) : K.Bd 0 (Imprint.cis x) := by
  apply Scale.Bd.of_le
  apply Ev.all
  simp [Imprint.cis, mul_comm Complex.I]

/-- Shift covariance for the actual token delivery. -/
lemma chirr_token {t : ℋ Token} (ht : Token.Active t) {d : ℝ} (hd : Dac.Low d)
    {f : ℋ LF} (hf : Dac.SharpLF d f) {w : ℋ (X 3)} (hw : K.Fine d w)
    {c : ℝ} {F : ℋ Token.Scalar} (hF : Token.Target Token.band c F)
    {k : ℋ ℝ} (h : K.Twists w (fun _ => k) (fun _ => F)) (i : ℋ ℤ) :
    Chirrs w k (t.linear f i F) := by
  have hs := ht.linear.translate hd (fun _ _ => hf) (plotLF hf) i
    (F := fun z => Imprint.cis (-(z*k)) • F)
    (fun z _ => hF.smul (cis_bd (-(z*k)))) _ hw h
  simp_rw [Mat.one_mv] at hs
  intro y
  unfold Scale.Mode
  apply (hs y).congr_negl
  intro z hz
  exact ht.linear.smul hd hf i hF (cis_bd (-(z*k))).modt (y + z • w)

namespace Listening
variable (h : Listening r ω)
include h

lemma payload_twist (j : Fin 3) {v : ℋ (X 3)} (hv : K.Bd (-pband) v) :
    K.Twists v (fun _ => dotProduct (Imprint.freq r.first.collision (carrier ω) j) v)
      (fun _ => r.initial ω (r.first.leaf j)) := by
  simp_rw [initial_leaf]
  intro y
  have p := Scale.plot_shift (x := y)
    (fun x _ => Imprint.sym_envelope h.collision h.detector.tx h.triple j x)
    (show K.Fine Imprint.screen v from by dominance only [hv])
  apply (p.mul (.const (cis_bd (dotProduct
    (Imprint.freq r.first.collision (carrier ω) j) y)).modt)).congr
  intro t _
  apply Ev.all
  intro
  dsimp only [Imprint.detector, Imprint.cis, first]
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_add, ← Complex.ofReal_add, neg_add_eq_sub, add_sub_cancel_right]

end Listening

/-- Detector event displacement along one ray. -/
def nudge (r : Reset) [Cur] (ω : ℝ) (j : Option (Fin 3)) : X 4 :=
  let v := (r.first.collision.atLeg j).ray
  (dotProduct (carrier ω) v)⁻¹ • v

def shift (r : Reset) [Cur] (ω : ℝ) (j : Option (Fin 3)) (i : Fin 3) : ℝ :=
  dotProduct (Imprint.freq r.first.collision (carrier ω) i)
    ((r.first.projection i).mv (r.nudge ω j))

namespace Listening
variable (h : Listening r ω)
include h

lemma nudge_bd (j : Option (Fin 3)) : K.Bd (-pband) (r.nudge ω j) := by
  unfold nudge
  dominance only [h.carrier_ray j, (h.collision.atLeg j).ray]

lemma projected (j : Option (Fin 3)) (i : Fin 3) :
    K.Bd (-pband) ((r.first.projection i).mv (r.nudge ω j)) := by
  simpa only [zero_add] using (h.detector.projection i).mv (h.nudge_bd j)

lemma nudge_proj (j : Option (Fin 3)) :
    Ev ((r.first.collision.atLeg j).proj.mv (r.nudge ω j) = 0) := by
  evt [(h.collision.atLeg j).ok] with a
  simp [nudge, Mat.mv_smul, a.proj_ray]

lemma balance (x : ℋ (X 4)) :
    let g : ℋ (Fin 3 → ℝ) := fun i =>
      dotProduct (Imprint.freq r.first.collision (carrier ω) i) ((r.first.projection i).mv x)
    Ev (g 0 + g 1 - g 2 = dotProduct (carrier ω) x) := by
  have a := (Imprint.gap h.collision (i := none) (by decide)).2.ne_zero
  have b := (Imprint.τ_zero h.collision).2.ne_zero
  evt [a, b, h.collision.ok] with a b c
  exact Imprint.phase c a b _ _

lemma tune (j : Option (Fin 3)) :
    Beat.Tune r.first (r.nudge ω j) (r.shift ω j) 1 := by
  refine h.detector.tune _ (fun i => ?_) (by dominance) ?_
  · unfold shift
    exact (((Imprint.freq_bd h.collision h.carrier_bd).coord i).dot (h.projected j i)).modt
  · evt [h.balance (r.nudge ω j), (h.carrier_ray j).2.ne_zero] with a b
    rw [nudge, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ b] at a
    simpa [shift, nudge, Fin.sum_univ_three, Far.sign, sub_eq_add_neg] using a

lemma target_hi (i : Fin 3) :
    Token.Target Token.band (-20*q) (r.initial ω (r.first.leaf i)) :=
  (h.target i).mono (h.primed.load.band) le_rfl

variable {y : ℝ} {f : ℋ LF}

lemma chorus (hy : y < qbar) (hf : LFGood y 1.008 f) (n : ℋ ℤ)
    (j : Option (Fin 3)) :
    Beat.Chorus r.first (r.nudge ω j) (r.shift ω j)
      (r.first.inputs f n (r.initial ω)) := by
  let d := max 0 (y - Ep.a)
  have hd : d < pband := by unfold d; price
  have low : Dac.Low d := ⟨le_max_left .., by price⟩
  have hf' : Dac.SharpLF d f := hf.mono le_rfl (by unfold d; price) le_rfl
  intro i
  exact chirr_token (h.active i) low hf'
    (by dominance only [h.projected j i, hd])
    (h.target_hi i) (h.payload_twist i (h.projected j i)) n

variable {s : ℋ (Addr → Profile)}

lemma sing (hy : y < qbar) (hf : LFGood y 1.001 f) (n : ℋ ℤ)
    (hs : Beat.Stocked r.first s) {j : Option (Fin 3)}
    (hc : Beat.Chorus r.first (r.nudge ω j) (r.shift ω j) s) :
    Chirrs (r.first.velocity (r.nudge ω j)) 1 (r.first.bare f n s) :=
  h.detector.sing (d := max Ep.a y) ⟨le_max_left .., by price⟩
    (hf.mono le_rfl (le_max_right ..) le_rfl) n hs.ok
    (by dominance only [h.nudge_bd j, hy]) (h.tune j) hc

lemma quiet (hy : y < qbar) (hf : LFGood y 1.001 f) (n : ℋ ℤ)
    (hs : Beat.Stocked r.first s)
    (hc : Beat.Chorus r.first (r.nudge ω none) (r.shift ω none) s) :
    K.Vanish (r.first.bare f n s) := by
  have hv := h.detector.stock_air hs (hf.mono le_rfl (by price) le_rfl) n
  refine Chirrs.kill hv (k := 1) (by dominance) ((h.sing hy hf n hs hc).vel ?_)
  evt [h.nudge_proj none] with e
  change (r.first.collision.out.proj.mv _) = _ at e
  simp [Beat.velocity, e]

lemma stock (n : ℋ ℤ) : Beat.Stocked r.first (r.fixed n ω) :=
  h.primed.load.stock h.detector .zero n

lemma nominal (j : Option (Fin 3)) (n : ℋ ℤ) :
    Beat.Chorus r.first (r.nudge ω j) (r.shift ω j) (r.fixed n ω) :=
  h.chorus (y := 0) (by price) .zero n j

lemma scan_dark (hy : y < qbar) (hf : LFGood y 1.001 f) (n : ℋ ℤ) :
    K.Vanish (r.scan n ω f) :=
  h.quiet hy hf n (h.stock n) (h.nominal none n)

lemma selective : Selective r ω where
  toPrimed := h.primed
  dark := h.scan_dark (y := 0) (by price) .zero
  rejects n {s} hs j he := by
    have hc : Beat.Chorus r.first (r.nudge ω (some j)) (r.shift ω (some j)) s := by
      intro l
      by_cases hl : l = j
      · subst l
        have hp : Ev ((r.first.projection j).mv (r.nudge ω (some j)) = 0) :=
          h.nudge_proj (some j)
        apply ((chirrs_zero (hs j)).vel (hp.mono fun e => e.symm)).freq
        evt [hp] with e
        simp [shift, e]
      · apply (h.nominal (some j) n l).congr
        exact fun _ _ => (he l hl).mono fun e => e.symm
    refine .signal (h.detector.stock_air hs .zero n) ?_ (by dominance)
      (h.sing (y := 0) (by price) .zero n hs hc)
    apply h.detector.tx.linear.mvFine
    apply h.collision.out.proj.mvFine
    dominance only [h.nudge_bd (some j)]

lemma deaf (hy : y < qbar) (hf : LFGood y 1.001 f) (n : ℋ ℤ) :
    K.Negl (r.reply n ω f) := by
  have hl : Room f := hf.mono le_rfl (by price) le_rfl
  have hc : K.Vanish (r.coef n ω f) := flick_vanish
    (fun _ ht => h.scan_dark hy (lf_scale hf ht) n)
  exact h.primed.reply_zero hl n (h.primed.toHeadGood.brush.loom.vanish
    (airy (h.primed.coef_air hl n)) hc)

lemma activation (hy : y < qbar) (hf : LFGood y 1.008 f) (n : ℋ ℤ)
    {P : ℋ Payload} (hp : Beat.Match r.first (r.initial ω) P) :
    K.Vanish (r.source f n P) := by
  have hl : LowLF f := hf.mono le_rfl (by price) le_rfl
  have hs := h.primed.load.stock h.detector hl n
  have hz := h.quiet hy (hf.mono le_rfl le_rfl (by price)) n hs (h.chorus hy hf n none)
  have hv : K.Vanish (r.source f n (r.initial ω)) :=
    (h.toHeadGood.after hl n).vanish (airy (h.detector.stock_air hs (room hl) n)) hz
  exact hv.of_similar (h.primed.source_sim hp hl n)

lemma aperture (n : ℋ ℤ) (i : Fin 3) (x : ℋ (X 3)) (hx : ¬K.Bd (-0.89*q) x) :
    K.Negl (r.fixed n ω (r.first.leaf i) x) := by
  have hv : Dac.Low 0 := ⟨le_rfl, by price⟩
  have a := (h.active i).linear.local_zero hv .zero n (h.target_hi i) x
  simp only [Mat.one_mv] at a
  apply a
  intro y hy
  apply h.far
  intro he
  apply hx
  simpa using (he.sub (hy.mono (by price)))

lemma detuned (n : ℋ ℤ) : Ep.Detuned r.first.gate r.first.key (r.fixed n ω) where
  ok := (h.stock n).ok
  aperture {a} ha x hx := by
    obtain ⟨i, hi⟩ := Beat.leaf_cases (b := r.first) ha
    apply (h.aperture n i x hx).congr
    evt [hi]; rw [hi]
  ray {a} ha := by
    obtain ⟨j, hj⟩ : ∃ j : Option (Fin 3),
        Ev (r.first.gate.label a = r.first.collision.atLeg j) := by
      rcases Ev.or_iff.mp ha with hl|ho
      · obtain ⟨i, hi⟩ := Beat.leaf_cases (b := r.first) hl
        refine ⟨some i, ?_⟩
        evt [hi]; rw [← hi]; rfl
      · refine ⟨none, ?_⟩
        evt [ho]; rw [ho]; rfl
    refine ⟨_, _, ?_, ?_, h.tune j, ?_, (h.nominal j n).pitch 1⟩
    · dominance only [h.nudge_bd j]
    · evt [hj, h.nudge_proj j] with a b
      rwa [a]
    · change K.Mag 0 (r.first.pitch _ 1 r.first.out)
      simp_rw [Beat.pitch_out]
      dominance

abbrev center [Cur] (r : Reset) (n : ℤ) := (Ep.sillAt r.first.gate.addr n).x

lemma local_zero [Ep.Detune] (hf : Room f) (n : ℋ ℤ)
    (he : ∀ x : ℋ (X 4), K.Bd (-0.882*q) (x - center r n) → Ev (f x = 0)) :
    K.Negl (r.reply n ω f) :=
  h.primed.reply_zero hf n (h.toHeadGood.brush.vanish <|
    Ep.Detune.law h.detector.onBoard h.detector.key h.detector.link (h.detuned n) n hf he)

lemma locality [Ep.Detune] {g : ℋ LF} (hf : Room f) (hg : Room g) (n : ℋ ℤ)
    (he : ∀ x : ℋ (X 4), K.Bd (-0.882*q) (x - center r n) → Ev (f x = g x)) :
    K.Negl (r.reply n ω f - r.reply n ω g) := by
  have hd : Room (f-g) := hf.sub hg
  have hz := h.local_zero hd n (fun x hx => by
    evt [he x hx] with a; simp [a])
  have ha := h.primed.reply_add hd hg n
  simp only [sub_add_cancel] at ha
  apply (ha.add hz).congr
  evt []; ring

end Listening

/-! ### Volume normalization and extension to the local panel -/

open ER

abbrev World := View.all K (X 4)

lemma normalized {f : ℋ LF} (hf : World.Cap 0.051 f) :
    K.Lo 2 (vol f) ∧ K.Modt (vol f) ∧ Room ((vol f)⁻¹ • f) := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨s, hs, -, hv, h⟩ := Scale.Bd.breadth hb.bd.all_val
  have v : K.Mag (2+s) (vol f) := (K.pow_mag _).mul hv
  refine ⟨v.lo.mono (le_add_of_nonneg_right hs), v.bd.modt, ?_⟩
  have c : World.Cap 0.051 ((vol f)⁻¹ • f) := hb.cap.const_smul v.inv.bd.modt
  refine View.Band.restrict (View.all_reg.renew_bd c ?_) View.of_sub_all
  exact View.bd_all.mpr fun x => (v.inv.bd.smul (h x)).mono (by price only)

lemma Primed.compare (h : Primed r ω) (n : ℋ ℤ)
    {f g : ℋ LF} (hf : Room f) (hg : Room g)
    {a b : ℋ ℝ} (ha : K.Modt a) (hb : K.Modt b) (he : Ev (a • f = b • g)) :
    Like (a • r.reply n ω f) (b • r.reply n ω g) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  let d := max x y
  let z : ℋ ℝ := K.val ^ d
  have hz : K.Mag d z := by unfold z; dominance
  have rep {s : ℋ LF} (hs : Room s) {w : ℋ ℝ} (hw : K.Bd d w) :
      Like (z • r.reply n ω (z⁻¹ • (w • s))) (w • r.reply n ω s) := by
    simp_rw [smul_smul]
    refine (Like.smul (h.reply_scale hs n (z := z⁻¹ * w)
      (by dominance only [hz, hw])) hz.1.modt).trans (Like.of_eq ?_)
    evt [hz.2.ne_zero] with e
    rw [smul_smul, mul_inv_cancel_left₀ e]
  refine (rep hf (hx.mono (le_max_left ..))).symm.trans ?_
  refine Like.trans (Like.of_eq ?_) (rep hg (hy.mono (le_max_right ..)))
  evt [he]; rw [he]

variable {n : ℋ ℤ} {x : ℋ (X 4)} {d : ℝ} {f g : ℋ TenF}

lemma Primed.amp (h : Primed r ω) : K.Bd (qbar*Ep.s) (r.amplifier ω) := by
  unfold amplifier
  dominance only [h.ratio]

private lemma Primed.like_amp (h : Primed r ω) {u v : ℋ ℂ} (e : Like u v) :
    Like (r.amplifier ω * u) (r.amplifier ω * v) :=
  (e.smul h.amp.modt :)

/-- Evaluation using any acceptable normalization. -/
lemma Primed.represent (h : Primed r ω) (n : ℋ ℤ)
    {s : ℋ LF} (hs : World.Band 0 0.051 (-1.001) s)
    {z : ℋ ℝ} (hz : K.Modt z) (he : Ev (listen x f = z • s)) :
    Like (r.observe n x ω f) (r.amplifier ω * (z • r.reply n ω s)) := by
  have hc : World.Cap 0.051 (listen x f) :=
    (hs.cap.const_smul hz).congr (he.mono fun e => e.symm)
  obtain ⟨l, m, a⟩ := normalized hc
  unfold observe
  dsimp only
  refine h.like_amp (h.compare n a (hs.restrict View.of_sub_all) m hz ?_)
  evt [he, l.ne_zero] with e ne
  rwa [smul_smul, mul_inv_cancel₀ ne, one_smul]

open Filter Topology
local notation "crop" => (0.88*qbar)

def panel (x : ℋ (X 4)) : View K (X 4) :=
  ⟨fun y => K.Bd (-0.85*qbar) (y - x), fun _ => 1⟩

def curtain [Cur] (x y : X 4) := K.window crop (y-x)

lemma curtain_outside {y : ℋ (X 4)} (hy : ¬(panel x).has y) :
    Ev (∀ᶠ t in 𝓝 y, curtain x t = 0) := by
  have e : ¬Ev (‖y-x‖ ≤ K.val ^ (-crop)) :=
    fun he => hy ((Scale.Bd.of_le he).mono (by price))
  evt [Ev.not_iff.mpr e] with a
  filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt).eventually
    (lt_mem_nhds (not_le.mp a))] with t ht
  exact not_ne_iff.mp (fun e => (K.window_supp e).not_ge ht.le)

lemma curtain_band (x : ℋ (X 4)) : World.Band 0 crop 0 (curtain x) := by
  refine (View.band_zero_all (by price)).mpr fun y => ?_
  unfold curtain
  simp_rw [sub_eq_add_neg]
  exact (K.sym_window crop (y + -x)).translate

lemma curtain_bd (x y : ℋ (X 4)) : K.Bd 0 (curtain x y) :=
  (curtain_band x).bd.all_val y

lemma curtain_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ} (hz : crop ≤ z) {F : ℋ (X 4 → E)}
    (h : (panel x).Band 0 z d F) : World.Band 0 z d (fun y => curtain x y • F y) := by
  refine (View.band_zero_all (by price)).mpr fun y => ?_
  by_cases hy : (panel x).has y
  · exact (((curtain_band x).widen hz).all_sym (by price) y).ksmul₀
      (View.Band.bare_sym (d := panel x) h (by price) y hy)
  · have a : World.Band 0 z d (0 : ℋ (X 4 → E)) := .zero
    apply (a.all_sym (by price) y).congr
    evt [curtain_outside hy] with e
    filter_upwards [e] with t ht
    simp [ht]

lemma listen_band {z : ℝ} (hz : crop ≤ z)
    (h : (panel x).Band 0 z d f) :
    World.Band 0 z d (listen x f) :=
  (curtain_lift hz h).prod .zero

lemma panel_add {y v : ℋ (X 4)} (hy : (panel x).has y) (hv : K.Bd (-0.85*qbar) v) :
    (panel x).has (y + v) := by
  simp only [panel] at *
  simpa only [sub_add_eq_add_sub] using hy.add hv

lemma panel_reg (x : ℋ (X 4)) : (panel x).Reg 0.051 := by
  intro y hy
  refine ⟨0, 1, .zero, Ev.all zero_lt_one, by dominance, ?_⟩
  intro u hu c hc t ht _
  have b : K.Bd 0 u := by
    apply Scale.Bd.of_le
    evt [hu]; simpa using hu
  exact ⟨panel_add hy (by dominance), .refl⟩

lemma listen_add [Cur] (x : X 4) (f g : TenF) :
    listen x (f+g) = listen x f + listen x g := by
  ext y <;> simp [listen, smul_add]

lemma listen_scale [Cur] (x : X 4) (z : ℝ) (f : TenF) :
    listen x (z • f) = z • listen x f := by
  funext y
  simp [listen, smul_comm (K.window crop (y-x)) z]

/-- Normalization by input bound instead of actual supremum. -/
def dial [Cur] (d : ℝ) := K.val ^ (d+1.001)

lemma dial_mag (d : ℝ) : K.Mag (d+1.001) (dial d) := by unfold dial; dominance

def sample [Cur] (d : ℝ) (x : X 4) (f : TenF) : LF := (dial d)⁻¹ • listen x f

lemma dial_sample (d : ℝ) (x : ℋ (X 4)) (f : ℋ TenF) :
    Ev (listen x f = dial d • sample d x f) := by
  evt [(dial_mag d).2.ne_zero] with e
  rw [sample, smul_smul, mul_inv_cancel₀ e, one_smul]

lemma sample_band {z : ℝ} (hz : crop ≤ z)
    (h : (panel x).Band 0 z d f) :
    World.Band 0 z (-1.001) (sample d x f) :=
  ((listen_band hz h).const_smul (dial_mag d).inv.1).grow (by price)

abbrev In (x : ℋ (X 4)) := (panel x).Band 0 0.051
    (F := Ten ℝ)

lemma sample_room (h : In x d f) : Room (sample d x f) :=
  (sample_band (by price) h).restrict View.of_sub_all

abbrev Can (x : ℋ (X 4)) := (panel x).Cap (F := Ten ℝ) 0.051

lemma share {y : ℋ (X 4)} (hf : Can x f) (hg : Can y g) :
    ∃ d, In x d f ∧ In y d g := by
  obtain ⟨a, hf⟩ := hf
  obtain ⟨b, hg⟩ := hg
  exact ⟨max a b, hf.grow (le_max_left ..), hg.grow (le_max_right ..)⟩

namespace Primed
variable (h : Primed r ω) (n : ℋ ℤ)
include h

lemma model (hf : In x d f) :
    Like (r.observe n x ω f)
      (r.amplifier ω * (dial d • r.reply n ω (sample d x f))) :=
  h.represent n (sample_band (by price) hf) (dial_mag d).1.modt (dial_sample d x f)

lemma observe_bd (hf : Can x f) (hb : (panel x).Bd d f) :
    K.Bd (d + qbar*Ep.s + 80) (r.observe n x ω f) := by
  have hi := (panel_reg x).renew_bd hf hb
  apply (h.model n hi).bd
  dominance only [h.amp, dial_mag d, h.reply_bd (sample_room hi) n]

lemma observe_add (hf : Can x f) (hg : Can x g) :
    Like (r.observe n x ω (f+g)) (r.observe n x ω f + r.observe n x ω g) := by
  obtain ⟨d, a, b⟩ := share hf hg
  refine (h.model n (show In x d (f+g) from a.add b)).trans ?_
  refine Like.trans ?_ ((h.model n a).add (h.model n b)).symm
  simp_rw [← mul_add, ← smul_add]
  refine h.like_amp (Like.smul ?_ (dial_mag d).1.modt)
  simp_rw [sample, listen_add, smul_add]
  exact h.reply_add (sample_room a) (sample_room b) n

lemma observe_scale {a : ℋ ℝ} (ha : K.Modt a) (hf : Can x f) :
    Like (r.observe n x ω (a • f)) (a • r.observe n x ω f) := by
  obtain ⟨d, hf⟩ := hf
  have e : Ev (listen x (a • f) = (a * dial d) • sample d x f) := by
    evt [dial_sample d x f] with h
    rw [listen_scale, h, smul_smul]
  refine (h.represent n (sample_band (by price) hf) (ha.mul (dial_mag d).1.modt) e).trans ?_
  refine Like.trans (Like.of_eq ?_) ((h.model n hf).smul ha).symm
  evt []; rw [← smul_smul, mul_smul_comm]

lemma observe_sync (m : ℋ ℤ) {x' : ℋ (X 4)} (hx : Ev (x' = x + X.cons (Ep.mark m) 0))
    (hf : Can x f) (hg : Can x' g)
    (he : ∀ y : ℋ (X 4), (panel x).has y → K.Negl (f y - g (y + X.cons (Ep.mark m) 0))) :
    Like (r.observe n x ω f) (r.observe (n+m) x' ω g) := by
  obtain ⟨d, a, b⟩ := share hf hg
  refine (h.model n a).trans (Like.trans ?_ (h.model (n+m) b).symm)
  refine h.like_amp (Like.smul (h.reply_sync (sample_room a) (sample_room b) n m ?_)
    (dial_mag d).1.modt)
  intro y
  simp only [sample, Pi.smul_apply, ← smul_sub, listen]
  let v : ℋ (Ten ℝ) := curtain x y • (f y - g (y + X.cons (Ep.mark m) 0))
  have hv : K.Negl v := by
    by_cases hy : (panel x).has y
    · unfold v; dominance only [he y hy, curtain_bd x y]
    · apply Scale.Negl.zero.congr
      evt [curtain_outside hy] with e
      simp [v, e.self_of_nhds]
  refine Scale.Negl.congr (x := (dial d)⁻¹ • (v, 0)) ?_ ?_
  · dominance only [hv, dial_mag d]
  · evt [hx]; simp [hx, v, curtain, smul_sub]

lemma observe_plot {k : PlotKind} {F : ℋ (ℝ → TenF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom k t → In x d (F t))
    (hp : (panel x).Plot k F) :
    K.Plot k (fun t => r.observe n x ω (F t)) := by
  have p : RoomPath k (fun t => sample d x (F t)) := by
    refine ⟨fun _ ht => sample_room (hf _ ht), fun y _ => ?_⟩
    simp only [sample, Pi.smul_apply]
    refine (Scale.Plot.const (dial_mag d).inv.1.modt).smul ?_
    unfold listen
    refine Scale.Plot.prodMk ?_ .zero
    by_cases hy : (panel x).has y
    · exact (Scale.Plot.const (curtain_bd x y).modt).smul (hp y hy)
    · apply Scale.Plot.zero.congr
      intro t _
      evt [curtain_outside hy] with e
      simp [show K.window crop (y-x) = 0 from e.self_of_nhds]
  apply ((Scale.Plot.const h.amp.modt).mul
    ((Scale.Plot.const (dial_mag d).1.modt).smul (h.reply_plot p n))).congr_negl
  intro t ht
  exact (h.model n (hf t ht)).symm
end Primed

namespace Listening
variable (h : Listening r ω) (n : ℋ ℤ)
include h

lemma observe_deaf {y : ℝ} (hy : y < qbar) (hf : (panel x).Cap y f) :
    K.Negl (r.observe n x ω f) := by
  obtain ⟨d, hf⟩ := hf
  apply (h.primed.model n (hf.widen (by price))).vanish
  have a := h.deaf (y := max crop y) (by price)
    ((sample_band (le_max_left ..) (hf.widen (le_max_right ..))).restrict View.of_sub_all) n
  dominance only [a, h.primed.amp, dial_mag d]

/-- Low derivative gain by blurring just below resonance. -/
lemma observe_low_step {y : ℝ} (hy : crop ≤ y) (hy' : y < qbar)
    {N : ℕ} (hf : Can x f) (hb : (panel x).Low N d f) :
    K.Bd (d-N*y + qbar*Ep.s + 80) (r.observe n x ω f) := by
  let z : ℋ ℝ := K.val ^ (-y)
  have hz : K.Mag (-y) z := by unfold z; dominance
  have hp : Ev (0 < z) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have ha : (panel x).Access (panel x) (BlurWindow.omni.reach z) := by
    intro t ht u hu
    have b : K.Bd (-y) (u-t) := by
      apply Scale.Bd.of_le
      evt [hp, hu] with hp hu
      rwa [BlurWindow.omni_reach hp.le, Metric.mem_closedBall, dist_eq_norm] at hu
    exact ⟨by simpa using panel_add ht (b.mono (by price)), .refl⟩
  let g : ℋ TenF := K.blur .omni z f
  have hg : (panel x).Cap y g :=
    (hb.blur_band K.blurry_omni hp hz.2 ha.of_reach).cap
  have he : Can x (g-f) := (hg.mono (by price)).sub hf
  have bd : (panel x).Bd (d-N*y) (g-f) := by
    simpa only [Nat.cast_zero, sub_zero] using (hb.blur_error K.blurry_omni hp (by price)
      hz.1 ha (Nat.zero_le _)).bd
  have e := h.primed.observe_add n he hf
  simp only [sub_add_cancel, Like] at e
  dominance only [e, h.observe_deaf n hy' hg, h.primed.observe_bd n he bd]

lemma observe_low {N : ℕ} (hf : Can x f) (hb : (panel x).Low N d f) :
    K.Bd (d-qbar*N + qbar*Ep.s + 20000) (r.observe n x ω f) := by
  have e : ∀ᶠ y in 𝓝[<] qbar, d-N*y + qbar*Ep.s + 80 < d-qbar*N + qbar*Ep.s + 20000 := by
    apply (show Continuous (fun y : ℝ => d-N*y + qbar*Ep.s + 80) by fun_prop)
      |>.continuousWithinAt |>.eventually (p := fun t => t < d-qbar*N + qbar*Ep.s + 20000)
    apply gt_mem_nhds
    dsimp
    rw [mul_comm (N : ℝ)]
    linarith only
  have i : ∀ᶠ y in 𝓝[<] qbar, y ∈ Set.Ioo crop qbar := Ioo_mem_nhdsLT (by price)
  obtain ⟨y, hy, hy'⟩ := (i.and e).exists
  exact (h.observe_low_step n hy.1.le hy.2 hf hb).mono hy'.le

end Listening

def unboost [Cur] (r : Reset) (ω : ℝ) (v : ℂ) :=
  K.val ^ (-(qbar*Ep.s)) • (r.ratio ω * v)

lemma Primed.unboost (h : Primed r ω) {u v : ℋ ℂ}
    (he : Like u (r.amplifier ω * v)) :
    Like (r.unboost ω u) v := by
  refine ((he.smul h.ratio.1.modt).smul (a := K.val ^ (-(qbar*Ep.s))) (by dominance)).trans ?_
  apply Like.of_eq
  evt [h.ratio.2.ne_zero] with a
  rw [smul_eq_mul, amplifier, Complex.real_smul, Real.rpow_neg K.pos.le, Complex.ofReal_inv]
  have b := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos K.pos (qbar*Ep.s)).ne'
  field_simp

lemma Primed.unit (h : Primed r ω) (n : ℋ ℤ)
    (hf : World.Band 0 0.051 (-1.001) (listen x f)) :
    Like (r.unboost ω (r.observe n x ω f)) (r.reply n ω (listen x f)) := by
  have a := h.represent n hf (z := 1) (by dominance) (x := x) (f := f) (Ev.all (one_smul ℝ _).symm)
  simpa using h.unboost a

lemma curtain_one {y : ℋ (X 4)} (hy : K.Bd (-0.882*q) (y-x)) :
    Ev (curtain x y = 1) := by
  have e : Ev (‖K.val ^ crop • (y-x)‖ < ‖(1/2 : ℝ)‖) :=
    ((show K.Bd crop (K.val ^ crop) by dominance).smul hy).ev_lt
      (b := 0) (by dominance) (by price)
  evt [e]; apply K.window_one
  simpa using e.le

namespace Listening
variable (h : Listening r ω) (n : ℋ ℤ) [Ep.Detune]
include h

lemma metric {F : ℋ LF} (hf : Room F) (he : Ev (∀ y, (F y).2 = 0))
    (hx : Ev (x = center r n)) (hs : (panel x).Sub Ep.lfView) :
    Like (r.unboost ω (r.observe n x ω (fun y => (F y).1))) (r.reply n ω F) := by
  have hg := listen_band (by price) (hf.fst.restrict hs)
  refine (h.primed.unit n hg).trans (h.locality (hg.restrict View.of_sub_all) hf n ?_)
  intro y hy
  have hv : K.Bd (-0.882*q) (y-x) := hy.congr (by evt [hx]; rw [hx])
  evt [curtain_one hv, he] with c e
  unfold curtain at c
  simp [listen, c, ← e y]

lemma tiny {F : ℋ LF} {t : ℝ} (ht : Ep.b ≤ t) (hf : LFGood (4*q) t F)
    (he : Ev (∀ y, (F y).2 = 0)) (hx : Ev (x = center r n))
    (hs : (panel x).Sub Ep.lfView)
    {P : ℋ Payload} (hp : Beat.Match r.first (r.initial ω) P) :
    Air (t-500) (r.source F n P) ∧
    K.Bd (-t-0.3*Ep.b)
      (r.read (r.source F n P) - r.unboost ω (r.observe n x ω (fun y => (F y).1))) := by
  have room : Room F := hf.mono le_rfl (by price) (by price)
  have a := h.metric n room he hx hs
  obtain ⟨b, c⟩ := h.selective.tiny ht hf n hp
  have d : K.Fx _ (r.read (r.source F n P)) (r.reply n ω F) :=
    h.reset.read_diff (airy b) (h.toHeadGood.brush.loom.airy (airy (h.primed.coef_air room n))) c
  refine ⟨b.mono le_rfl (by price), ?_⟩
  exact (d.trans (a.symm.negl _)).bd.mono (by price)

end Listening

end Reset

/-! ### Applying to installed detectors -/

namespace Detector

variable [Ep.GatePatches] [Ep.ProbeGeometry] [Ep.BeamOK] [Ep.DetectorRecords]
open Ep (DetectorRecords detFreq detReset detWave detAddr detCenter detPay sillAt)
variable (P : ℋ Probe) (b : ℋ Bool)
omit [Ladder]

lemma address : Ev (detAddr P ∈ Ep.board.gates) := by
  evt [(DetectorRecords.valid P false).detector.onBoard,
    DetectorRecords.addr P false] with h a
  rw [← a]
  exact Layout.addr_mem h

lemma solid (n : ℋ ℤ) :
    Sill.Solid (sillAt (detAddr P) n) (ER.tensor Ep.g0) :=
  (Ep.GatePatches.patch n (address P)).toSolid

lemma ghost : Kit.ghost.cov = Soft.pole := by
  ext i; fin_cases i <;> simp [Label.cov, Kit.ghost, Soft.pole]
  all_goals rfl

/-- Calibration of the scalar probing frequency. -/
lemma wave : K.Mag qbar (detFreq P) ∧
    Ev (∀ n, detWave P = detFreq P • (sillAt (detAddr P) n).coframe.tp.mv Soft.pole) := by
  obtain ⟨k, hk, e⟩ := (Ep.ProbeGeometry.flight P).incident
  have f : Ev (∀ n, detWave P = k • (sillAt (detAddr P) n).coframe.tp.mv Soft.pole) := by
    evt [e] with e
    simpa only [detWave, Sill.cov, ghost] using e.2
  have r : Ev (k = detFreq P) := by
    evt [f, (solid P 0).normal] with f h
    rw [detFreq, f 0, Mat.mv_smul, ← Mat.mm_mv, ← Mat.tp_mm,
      Mat.mm_inv h.frame.det_pos.ne', Mat.tp_one, Mat.one_mv]
    simp [Soft.pole]
  refine ⟨hk.congr r, ?_⟩
  evt [f, r]; rwa [← r]

open Ep (detRays)

lemma pole : ∃ p : Bool → Fin 4 → X 4, Soft.Good p ∧ Ev (detRays P = p) := by
  obtain ⟨p, hp, he⟩ := DetectorRecords.pole P
  exact ⟨p, hp, he.mono fun e => funext e⟩

lemma gap (j : ℋ (Fin 4)) : K.Mag 0 (dotProduct Soft.pole (detRays P b j)) := by
  obtain ⟨p, hp, he⟩ := pole P
  obtain ⟨b₀, hb⟩ := Ev.exists_const b
  obtain ⟨j₀, hj⟩ := Ev.exists_const j
  have h : K.Mag 0 (dotProduct Soft.pole (p b₀ j₀)) := by
    exact K.const_mag (hp.1 b₀ j₀)
  apply h.congr
  evt [he, hb, hj]; rw [he, hb, hj]

lemma rank : K.Lo 0 (Soft.det Soft.pole (detRays P)) := by
  obtain ⟨p, hp, he⟩ := pole P
  have h : K.Lo 0 (Soft.det Soft.pole p) := (K.const_mag hp.2).2
  apply h.congr
  evt [he]; rw [he]

lemma rays : K.Bd 0 (detRays P b) := by
  obtain ⟨p, hp, he⟩ := pole P
  have h : K.Bd 0 p := by dominance
  apply (h.coord b).congr
  evt [he]; rw [he]

lemma pair_balance {c : Collision 3} (hc : c.Ok) :
    Soft.rays c 0 + Soft.rays c 1 = Soft.rays c 2 + Soft.rays c 3 := by
  have a : (c.leaf 0).cov + (c.leaf 1).cov = (c.leaf 2).cov + c.out.cov := by
    rw [← hc.resonance]
    simp [Fin.sum_univ_three, Far.sign]
  apply_fun (mink 3).mv at a
  simp only [Mat.mv_add, Label.mv_cov] at a
  exact a

lemma listening : Reset.Listening (detReset P b) (detFreq P) where
  toHeadGood := DetectorRecords.valid P b
  freq := (wave P).1
  gap
    | none => gap P b 3
    | some i => by
        fin_cases i
        · exact gap P b 0
        · exact gap P b 1
        · exact gap P b 2

lemma payload : Beat.Match (detReset P b).first
    ((detReset P b).initial (detFreq P)) (detPay P) := by
  intro j
  apply Ev.all
  intro
  have e : (((detReset P b).first.leaf j).tail == Soft.key true) = b := by
    change (Soft.key b == Soft.key true) = b
    cases b <;> rfl
  simp only [detPay, e]

lemma center_add (n m : ℋ ℤ) :
    Ev (detCenter (n+m) P = detCenter n P + X.cons (Ep.mark m) 0) := by
  apply Ev.all
  intro
  simp [detCenter, sillAt, Sill.shift, Ep.mark, add_assoc, add_mul, ← X.cons_add]

lemma detectorOK [Ep.Detune] : Ep.DetectorOK where
  law P b := by
    have h := listening P b
    have hp := payload P b
    refine ⟨(h.primed.load.matchPay hp).allows, ?_, h.primed.ratio,
      fun hy hf i => h.activation hy hf i hp, ?_⟩
    · intro n hn
      have e : n%4 ≠ 0 := by omega
      simp_rw [Reset.pay, ite_eq_right e]
      exact (h.first.good n hn).unit.allows
    · intro f t ht hf he i
      exact h.tiny i ht hf he (by
        evt [DetectorRecords.addr P b] with a
        unfold Reset.Listening.center detCenter Reset.first
        rw [a]) (Ep.detView_sub i P) hp

end Detector

namespace Reset
open ER

/-- Test data at a detector head. -/
structure Test where
  sill : Sill
  ω : ℝ
  ξ : X 4
  h : X 4 → Ten ℂ

namespace Test
variable [Cur] (t : Test)

abbrev center := t.sill.x

def phase (x : X 4) := dotProduct t.ξ (x - t.center)

def metric : TenF :=
  fun x j => (Imprint.cis (t.phase x) * t.h x j).re

def tensor : Ten ℂ := pullSymℂ t.sill.coframe.inv (t.h t.center)

def row (g : Beat) := Soft.row Soft.pole (Soft.rays g.collision) t.tensor

end Test

structure Calibrated (t : ℋ Test) (d : ℝ) : Prop where
  solid : Sill.Solid t.sill (ER.tensor Ep.g0)
  freq : K.Mag qbar t.ω
  wave : Ev (t.ξ = t.ω • t.sill.coframe.tp.mv Soft.pole)
  band : (panel t.center).Band 0 (0.88*qbar) d t.h

def Here (r : ℋ Reset) (n : ℋ ℤ) (t : ℋ Test) : Prop :=
  Ev (Ep.sillAt r.first.gate.addr n = t.sill)

def Lead : Prop :=
  ∀ {r : ℋ Reset} {t : ℋ Test} {d : ℝ} (n : ℋ ℤ), Listening r t.ω →
    Calibrated t d → Here r n t →
    K.Bd (d-0.09*qbar) (K.val ^ (-(qbar*Ep.s)) • r.observe n t.center t.ω t.metric -
      t.row r.first)

end Reset

omit [Ladder] in
lemma sensor [Ep.BeamOK] [Ep.GatePatches] [Ep.ProbeGeometry] [Ep.DetectorRecords]
    (L : Reset.Lead) : Ep.Sensor where
  law n P b := by
    have h := Detector.listening P b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Detector.rays P b, ?_,
      fun j => (Detector.gap P b j).2, Detector.rank P⟩
    · intro f d hf hb
      exact (h.primed.observe_bd n hf hb).mono (by price)
    · exact fun hf hg => h.primed.observe_add n hf hg
    · exact fun ha hf => h.primed.observe_scale n ha hf
    · exact fun hf hp => h.primed.observe_plot n hf hp
    · intro m f g hf hg he
      exact h.primed.observe_sync n m (Detector.center_add P n m) hf hg he
    · exact fun hy hf => h.observe_deaf n hy hf
    · exact fun hf hb => h.observe_low n hf hb
    · intro d H hH
      let t : ℋ Reset.Test := ⟨Ep.sillAt (Ep.detAddr P) n, Ep.detFreq P, Ep.detWave P, H⟩
      have a := Detector.wave P
      refine L (t := t) n h ⟨Detector.solid P n, a.1, a.2.mono (fun e => e n), hH⟩ ?_
      evt [Ep.DetectorRecords.addr P b] with e
      unfold Reset.first
      rw [e]
    · evt [h.collision.ok] with a
      exact Detector.pair_balance a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
