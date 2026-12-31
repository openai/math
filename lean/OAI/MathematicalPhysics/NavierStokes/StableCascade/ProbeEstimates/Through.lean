module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Wages through ascent

1. Capture aperture prices through the ascent on **representative** fields.
   Uses moments. Thus, also usable when tracking sharp Euler fields in the ascent.
2. Special low conditional price at shallow depth, for lit deals. This is where
   the benefit of sharp Euler matching passes through depth decay to the
   actuator's weather credit.
3. Convert to prices on the tape, using graph factors as well as deterministic
   rates at earlier times. Recall that on this part of the tape there's no
   need to track any sharp forecast with the solution.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open CavityDisplay
open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open scoped FastCol

open LayerGeneration GaugeSpace ChamberPackets VX Theater

open PhysicalCascade Entry

open VorticityPreparation.LayerGeneration.Premiere renaming program → P

/-! ## Capture on representatives -/

section
open CavityDisplay

lemma Small.mono {w : VF} {A B} (h : Small w A) (hab : A ≤ B) : Small w B where
  bound x := (h.bound x).trans hab
  lip x y := (h.lip x y).trans <| mul_le_mul_of_nonneg_right hab (norm_nonneg _)

lemma Small.add {w v : VF} {A B} (hw : Small w A) (hv : Small v B) :
    Small (w + v) (A + B) where
  bound x := (norm_add_le ..).trans <| add_le_add (hw.bound x) (hv.bound x)
  lip x y := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans <| add_le_add (hw.lip x y) (hv.lip x y)

variable [Scale] [p : Params]

@[expose] public section

abbrev prep := scalePower (-Expo.visc - 10 * Expo.memOrd)

lemma prep_le [HarmonicTransfer.FarApart] : Ev i, ∀ g : Grade, prep i ≤ (g.reserve i)⁻¹ := by
  filter_upwards [eventually_funded]
  intro i _ g
  cases g <;> bank

end

variable [LayerGeneration.Premiere]

@[expose] public section

/-- The moments suffice for all of these prices. -/
structure Capture (i : ℕ) (g : Grade) (w e : R.Movie) : Prop where
  early : ∀ t ∈ Icc LayerGeneration.start (P i).g,
    Small (peek i (w t)) (prep i)
  graph : ∀ t ∈ Icc (P i).g (P i).s,
    Small (peek i (w t)) ((g.reserve i)⁻¹ * (P i).R t ^ (-1.3 : ℝ))
  replay : ∀ t ∈ (P i).deep,
    Small (peek i (e t)) (big 360 i * (P i).R t ^ (-1.999 : ℝ))
  deep : ∀ t ∈ (P i).deep,
    Small (peek i (w t) - peek i (e t)) ((g.reserve i)⁻¹ * (P i).R t ^ (-1.3 : ℝ))
  cont : ∀ t ∈ (P i).deep, Continuous (e t)

end

wvariable LayerGeneration.Cache

section
wvariable View.Booked

omit p in
lemma plans : Ev i, (P i).OK (Cache.p i) :=
  View.Booked.seats.clear.mono fun _ h => h.ok

end

wvariable Width FourierSynthesis.Machine

lemma lamp_pi {i g E w u} (h : Lamp g i E w u) :
    ∀ t ∈ (P i).deep, SpatiallyPeriodic 1 (P i).L (E.π t) := fun t ht =>
  (h.good.choose_spec.π_reg.slice t ht).of_le (by decide)

wvariable View.Booked Cache.Pins
variable [HarmonicTransfer.FarApart] [KernelTheory]

public lemma capture :
    Ev i, (P i).L = AmbientField.P i →
      ∀ {g E w u}, Lamp g i E w u →
        CxPer ∞ (AmbientField.P i) w (R.life i) →
        CxPer ∞ (AmbientField.P i) u (R.life i) →
        ProbeEstimates.Capture i g w E.ω ∧ ProbeEstimates.Capture i g u E.tangent := by
  filter_upwards [moment_price, Cache.Pins.has, eventually_funded, plans]
    with i price pin _ ok hL g E w u lamp hw hu
  have pp : big 360 i * ((Cache.p i).V⁻¹ *
    (Cache.p i).T ^ (-20 : ℝ)) ≤ prep i := by
    rw [(show (Cache.p i).V = scalePower Expo.visc i from pin.at_250000),
      (show (Cache.p i).T = scalePower Expo.memOrd i from pin.T)]
    bank
  have gp : big 360 i * (Cache.p i).τ ≤ (g.reserve i)⁻¹ := by
    rw [TierBudgets.τ,
      (show (Cache.p i).Rs = scalePower Expo.eulerDepth i from pin.at_220000)]
    cases g <;> bank
  have dp : big 360 i * g.precision i ≤ (g.reserve i)⁻¹ := by cases g <;> bank
  change _ = cash 218 i at hL
  rw [← hL] at price
  obtain ⟨ag, gs, sf, f⟩ := ok.timeline
  have depth (t) (ht : t ∈ Icc (P i).g (P i).f) :
      0 ≤ (P i).R t ^ (-1.3 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans <| ok.depth.one t ht) _
  suffices ∀ {w e : R.Movie},
      LayerGeneration.EarlyMoments (Cache.p i) (P i) w →
      LayerGeneration.DeepMoments (P i) (g.precision i) w (fun t => curl (e t)) →
      CxPer ∞ (AmbientField.P i) w (R.life i) →
      (∀ t ∈ (P i).deep, SpatiallyPeriodic 1 (P i).L (e t)) →
      Capture i g w (fun t => curl (e t)) from
    ⟨this lamp.early lamp.deep hw (fun t ht =>
        (lamp.good.choose_spec.m_reg.slice t ht).of_le (by decide)),
      this lamp.early_dot lamp.deep_dot hu (lamp_pi lamp)⟩
  intro w e early deep hw hs
  have base (t) (ht : t ∈ (P i).I) : Continuous (w t) ∧ IsPer (P i).L (w t) := by
    have late : (0.30 : ℝ) ≤ lastTime i := le_trans (by norm_num) (Age.R.good i).one_lt_last.le
    have h := hw.slice t ⟨ht.1, ht.2.trans (f.trans late)⟩
    rw [hL]
    exact ⟨h.smooth.continuous, h.per⟩
  have replay (t) (ht : t ∈ (P i).deep) :
      Continuous (curl (e t)) ∧ IsPer (P i).L (curl (e t)) :=
    ⟨(contDiff_curl (hs t ht).smooth (k := 0) (by simp)).continuous, (hs t ht).per.curl⟩
  constructor
  · intro t ht
    obtain ⟨hw, pw⟩ := base t ⟨ht.1, ht.2.trans (gs.trans sf)⟩
    exact (price _ hw pw (early.early _ ht)).mono pp
  · intro t ht
    obtain ⟨hw, pw⟩ := base t ⟨ag.trans ht.1, ht.2.trans sf⟩
    refine (price _ hw pw (early.late _ ht)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right gp (depth t ⟨ht.1, ht.2.trans sf⟩)
  · intro t ht
    obtain ⟨he, pe⟩ := replay t ht
    exact price _ he pe (deep.size _ ht)
  · intro t ht
    obtain ⟨he, pe⟩ := replay t ht
    obtain ⟨hw, pw⟩ := base t ⟨ag.trans (gs.trans ht.1), ht.2⟩
    have sub : peek i (w t - curl (e t)) = peek i (w t) - peek i (curl (e t)) :=
      BoxTheory.box_sub (post_pos i) (reach_pos i) hw he
    rw [← sub]
    refine (price _ (hw.sub he) (pw.sub pe) (deep.close _ ht)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right dp (depth t ⟨gs.trans ht.1, ht.2⟩)
  · exact fun t ht => (replay t ht).1

end

/-! ## Discount from warm matching -/

section

variable [Scale] [p : Params]

section
variable [LayerGeneration.Premiere]

/-- Warm-leg price at shallow depth. -/
def Low (i : ℕ) (e : R.Movie) : Prop :=
  ∀ t ∈ (P i).deep, (P i).R t ≤ big 897 i →
    ∀ x, ‖peek i (e t) x‖ ≤ (big 899 i)⁻¹

end

wvariable View.Booked

wvariable Timed
variable [HarmonicTransfer.FarApart]

def Shallow (K : Spark) : Prop :=
  ∀ t ∈ View.S.I, ‖View.S.R t‖ ≤ stepFee 897 →
    ∀ y, ‖K.π t y‖ ≤ stepFee 900 ^ (-0.49 : ℝ)

lemma per_cheap {K} (hk : Shallow K) {E : RepresentativeSequence LayerGeneration.Deep}
    (hb : BridgeSpark P K 1 E) :
    Ev i, ∀ t ∈ (P i).deep, (P i).R t ≤ big 897 i →
      ∀ y ∈ perBox (P i).L, ‖(E i).π t y‖ ≤ (big 899.5 i)⁻¹ := by
  refine holds_all.mpr fun T => holds_imp.mpr fun h => holds_imp.mpr fun hd =>
    holds_all.mpr fun Y => holds_imp.mpr fun hy => ?_
  obtain ⟨t, ht, rep⟩ :=
    View.Booked.seats.s.capture_Icc View.Booked.seats.f h
  have th : Through P T t := ⟨rep, h⟩
  have cheap := hk t ht (by
    refine (View.Booked.seats.depth th).norm_le_exp_iff.mpr
      (Growth.of_le_scalePower ?_)
    have ok := plans
    internal i
    have ge := ok.depth.one (T i) ⟨ok.timeline.2.1.trans h.1, h.2⟩
    rwa [Real.norm_of_nonneg (zero_le_one.trans ge)])
  have yp : PolyGrowth Y := by
    refine (polyGrowth_scalePower (p.S 218)).mono ?_
    have len := Timed.length
    internal i
    rw [len] at hy
    exact (norm_le_side_of_mem_perBox (reach_pos i).le hy).trans (le_abs_self _)
  obtain ⟨y, yr⟩ := VRep.of_poly yp
  have hy' : Ev i, Y i ∈ LayerGeneration.cube 0 (P i).L := by
    internal i
    intro j
    simpa [neg_div] using Ico_subset_Icc_self (hy j)
  have rep : VRep (fun i => (E i).π (T i) (Y i)) (K.π t y) := by
    simpa only [Pi.one_apply, one_smul] using hb.impulse th yr hy'
  have sm : ‖K.π t y‖ ≤ Real.exp (-p.B 899.9) := (cheap y).trans (by trop [])
  growth [rep.norm_le_exp_iff.mp sm]

lemma rebate {K} (hk : Shallow K) {E : RepresentativeSequence LayerGeneration.Deep}
    (hb : BridgeSpark P K 1 E)
    (hs : Ev i, ∀ t ∈ (P i).deep, SpatiallyPeriodic 1 (P i).L ((E i).π t))
    [KernelTheory] :
    Ev i, Low i (E i).tangent := by
  have fee : Ev i, big 355 i * (big 899.5 i)⁻¹ ≤ (big 899 i)⁻¹ := by growth
  filter_upwards [hs, per_cheap hk hb, vantage, fee, Timed.length]
    with i reg cheap peeked price hl
  intro t ht hd x
  refine (peeked.swirl (usable i) (reg t ht).smooth ?_).norm_le.trans price
  intro y _
  have pos : 0 < (P i).L := hl.symm ▸ reach_pos i
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox pos y
  rw [← (reg t ht).per.perShift y k]
  exact cheap _ ht hd _ hk

end

section

wvariable Actuator.Ignites LayerGeneration.Premiere

lemma reflector {v lit light E}
    (h : Mirror v light E) (hl : lit → light) (hd : Discount v lit) :
    ∃ K, Shallow K ∧ BridgeSpark P K 1 E := by
  have ok := hl hd.1
  rcases hd.2 with rfl | ⟨u, hu, rfl⟩
  · refine ⟨darkSpark, ?_, h.empty ok rfl⟩
    intro t _ _ y
    change ‖(0 : AsymptoticVector3)‖ ≤ _
    rw [norm_zero]
    exact Real.rpow_nonneg (Real.exp_pos _).le _
  · obtain ⟨_, K, _, _, column, price⟩ := Actuator.Ignites.column hu
    exact ⟨K, price, h.flash K ok column.lights column.engraved⟩

end

/-! ## Graph wages -/

section

variable [Scale] [p : Params]
variable [LayerGeneration.Premiere] [HarmonicTransfer.FarApart]

abbrev scale (a : ℝ) (i : ℕ) (r : ℝ) := scalePower a i * r ^ (-1.3 : ℝ)

variable {i : ℕ} {g : Grade} {w e : R.Movie} {t : ℝ}

omit [LayerGeneration.Premiere] in
lemma reserve [Funded i] : big 930 i ≤ g.reserve i := by
  cases g <;> bank

lemma Capture.rate [Funded i] (h : ProbeEstimates.Capture i g w e) (ht : t ∈ Icc (P i).g (P i).f)
    (ge : 1 ≤ (P i).R t) :
    Small (peek i (w t)) (scale (p.B 400) i ((P i).R t)) ∧
    (Low i e → ∀ x, ‖peek i (w t) x‖ ≤ scale (-p.B 896) i ((P i).R t)) := by
  have hg := reserve (i := i) (g := g)
  rcases le_total t (P i).s with u | u
  · have s := h.graph t ⟨ht.1, u⟩
    exact ⟨s.mono (by bank [hg, ge]), fun _ x => (s.bound x).trans (by bank [hg, ge])⟩
  · have mem : t ∈ (P i).deep := ⟨u, ht.2⟩
    have diff := h.deep t mem
    have coarse := h.replay t mem
    rw [← sub_add_cancel (peek i (w t)) (peek i (e t))]
    refine ⟨(diff.add coarse).mono (by bank [hg, ge]), ?_⟩
    intro hl x
    rw [Pi.add_apply]
    rcases le_total ((P i).R t) (big 897 i) with d | d
    · bank [hg, ge, diff.bound x, hl t mem d x, d]
    · bank [hg, ge, diff.bound x, coarse.bound x, d]

end

/-! ## Tape prices -/

section

variable [Scale] [p : Params]

lemma standard (b : PacketField) : Aperture b univ ‖b‖ where
  sup x _ := SolX.evalLift_bound (by decide) b x
  lip x _ y _ := SolX.evalLift_lip (by decide) b y x

lemma Projects.small {w y t} (h : Projects w y) (ht : Hyper.mk t ∈ activated)
    {a : RepresentativeSequence ℝ} {A : 𝓡} (ha : Represents a A)
    (hs : Ev i, Small (peek i (w i (t i))) (a i)) :
    Aperture (y (Hyper.mk t)) univ ‖A‖ where
  sup _ _ := h.price ht ha fun _ _ => hs.mono fun _ b => b.bound _
  lip _ _ _ _ := h.lip ht ha fun _ _ _ _ => hs.mono fun _ b => b.lip _ _

variable [Tests.Weight]

variable [HarmonicTransfer.FarApart] [Cuts] [Weight.OK]

lemma bargain_le (t) : bargain t ≤ tariff t := by
  apply le_min <;> trop [Weight.OK.lo t]

lemma check {y : Tape} {bonus t} {a} (h : Aperture (y t) univ a)
    (hle : a ≤ bargain t) : Check y bonus t where
  gross := widen h Subset.rfl (hle.trans (bargain_le t))
  lit _ x := (h.sup x trivial).trans hle

wvariable Cuts.OK Cuts.Layer Weight.Layer View.Booked

lemma Negative.check {y w} {bonus : Prop}
    {e : RepresentativeSequence R.Movie} {g} (neg : Negative w y)
    (hr : Ev i, ProbeEstimates.Capture i g (w i) (e i)) (low : bonus → (Ev i, Low i (e i))) :
    ∀ t ∈ Ico 0.18 ti, Check y bonus t := by
  rintro ⟨T⟩
  change Hyper.mk T ∈ _ → Check _ _ (Hyper.mk T)
  intro ht
  have ha : Hyper.mk T ∈ activated := ⟨ht.1, ht.2.trans ti_last⟩
  rcases lt_or_ge (Hyper.mk T) tg with h | h
  · have tprep : Ev i, T i ∈ Icc LayerGeneration.start (P i).g := by
      have lo := ht.1
      rw [← Hyper.std_ofScientific] at lo
      rw [Cuts.Layer.g] at h
      transfer i [lo, h]
      exact ⟨lo, h.le⟩
    have hs := neg.projects.small ha (represents_cpowN _) (show Ev i, Small _ (prep i) from by
      internal i; exact hr.early _ tprep)
    refine ProbeEstimates.check hs ?_
    rw [norm_cpowN, bargain, Weight.OK.ord ((by norm_num : (0.173 : Tm) ≤ 0.18).trans ht.1) h]
    trop []
  · have tgraph : Ev i, T i ∈ Icc (P i).g (P i).f := by
      have hi := ht.2
      rw [Cuts.Layer.g] at h
      rw [Cuts.Layer.i] at hi
      transfer i [h, hi]
      exact ⟨h, hi.le⟩
    let d : RepresentativeSequence ℝ := fun i => (P i).R (T i)
    let r := (Hyper.mk d).col
    obtain ⟨mod, dep⟩ := Weight.Layer.graph T ⟨h, ht.2⟩
    have hd : Represents d r := Hyper.projectsTo_mk.mp mod.represents
    have ok := plans
    have funded := eventually_funded
    have ge : Ev i, 1 ≤ d i := by
      internal i
      exact ok.depth.one _ tgraph
    have pos : 0 < r := zero_lt_one.trans_le (Represents.one.le hd ge)
    have cr : Represents (fun i => d i ^ (-1.3 : ℝ)) (crpow r (-1.3)) := by
      refine (hd.crpow pos.ne' _).congr ?_
      internal i
      rw [abs_of_nonneg (zero_le_one.trans ge)]
    have repr (a) : Represents (fun i => scale a i (d i)) (cpowN a * crpow r (-1.3)) :=
      (represents_cpowN a).mul cr
    have lo : 1 ≤ ‖r‖ ^ (1.3 : ℝ) := dep ▸ Weight.OK.depth_lo _
    constructor
    · refine widen (neg.projects.small ha (repr (p.B 400)) ?_) Subset.rfl ?_
      · internal i; exact (hr.rate tgraph ge).1
      · rw [norm_mul, norm_cpowN, norm_crpow, tariff, Weight.OK.graph h ht.2, dep]
        apply le_min <;> trop [lo]
    · intro hb x
      refine (neg.projects.price ha (repr (-p.B 896)) ?_).trans ?_
      · intro X _
        have k := low hb
        internal i; exact (hr.rate tgraph ge).2 k _
      · rw [norm_mul, norm_cpowN, norm_crpow, bargain, Weight.OK.graph h ht.2, dep]
        trop [lo]

end

/-! ## Collect on both base and deals -/

section
variable [Scale] [p : Params]
variable [KernelTheory]
wvariable Cache.Pins View.Booked Timed HarmonicTransfer.FarApart
wvariable Cuts.OK Weight.OK Cuts.Layer Weight.Layer Actuator.Ignites
wvariable Scenery Cage.Cloud

lemma through {b y g v light H w u lit} (hl : lit → light) (engr : Engraving g v light H w u)
    (nb : Negative w b) (ny : Negative u y) :
    (∀ t ∈ Ico 0.18 ti, Check b False t) ∧
      ∀ t ∈ Ico 0.18 ti, Check y (Discount v lit) t := by
  obtain ⟨E, lamp, m⟩ := engr.warm
  have cap : Ev i, ProbeEstimates.Capture i g (w i)
    (E i).ω ∧ ProbeEstimates.Capture i g (u i) (E i).tangent := by
    filter_upwards [capture, Timed.length, lamp, nb.smooth, ny.smooth] with i c len h hw hu
    exact c len h hw hu
  obtain ⟨bw, yu⟩ := holds_and.mp cap
  refine ⟨nb.check bw False.elim, ny.check yu (fun bon => ?_)⟩
  obtain ⟨K, cheap, bridge⟩ := reflector m hl bon
  exact rebate cheap bridge (lamp.mono fun _ => lamp_pi)

wvariable Activation.Exposure Chronicle Passport

lemma wages {y v lit w} (c : Deal y v lit w) :
    ∀ t ∈ rise, Check y (Discount v lit) t := by
  intro t ht
  rcases lt_or_ge t 0.18 with he | he
  · exact check (standard _) (by trop [Weight.OK.lo t, c.early t ⟨ht.1, he⟩])
  obtain ⟨x, _, hx, hd, light, _, hy⟩ := c.entry
  obtain ⟨_, _, _, _, _, engr, nb, ny⟩ := developed hx hd (eqOn_refl (burned x) _) hy
  exact (through light engr nb ny).2 t ⟨he, ht.2⟩

lemma focus {x b} (f : Film x b) : Focus b rise := by
  intro t ht
  rcases lt_or_ge t 0.18 with he | he
  · refine widen (standard _) (subset_univ _) ((f.early t ⟨ht.1, he⟩).trans ?_)
    have hi := Weight.OK.anti ht.1
    rw [Weight.OK.spec (by norm_num : (0 : Tm) < 0.173)] at hi
    apply le_min
    · trop []
    · trop [hi, Weight.OK.lo t]
  obtain ⟨_, _, _, _, _, engr, nb, ny⟩ :=
    developed f.ok Tickles.zero f.runs (eqOn_refl (spun x 0) _)
  refine widen ((through id engr nb ny).1 t ⟨he, ht.2⟩).gross (subset_univ _) (min_le_min ?_ ?_)
  · trop []
  · trop [Weight.OK.lo t]

end

public theorem start [KernelTheory] :
    WStep (Chronicle Activation.Exposure Passport
      View.Booked Cache.Pins Actuator.Ignites
      Timed Cuts.OK Weight.OK Cuts.Layer Weight.Layer HarmonicTransfer.FarApart) (: Start) := by
  filter_upwards
  intros
  exact ⟨wages, focus⟩

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
