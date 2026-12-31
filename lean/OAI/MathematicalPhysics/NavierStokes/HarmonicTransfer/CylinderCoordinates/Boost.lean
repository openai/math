module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderCoordinates.CylinderCoordinatesTransfer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreRealize

/-!
# The incoming high signal in material coordinates

We start with the core right compact lane. For the boost this
signal still needs to be multiplied by the axial Jacobian.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Set Filter Topology Packet
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

variable [Scale]

open FocusingFixedPoint Memory

private theorem baseWeight_range (b i x q) : 0 ≤ baseWeight b i x q ∧ baseWeight b i x q ≤ 1 := by
  unfold baseWeight
  split_ifs <;> constructor <;> tfast

theorem baseWeight_nonneg (b i x q) : 0 ≤ baseWeight b i x q :=
  (baseWeight_range ..).1

abbrev deck := slab.qSlab.dom

section

variable [Nominal]
variable {x : TZYQ}

/-- Change in axial material coordinate from the free one. -/
def gap (b : Block) (i : Strip) (x) := cre (nominal.del b i 0 x)

theorem reg_gap (b i) : RegularOn (gap b i) deck :=
  (nominal.del b i 0).reg.cre

variable [Layout] [LayoutBounds]

def mark (b : Block) (i : Strip) (x : TZYQ) : 𝓡 :=
  (Itin.cyl b i).A x + gap b i x

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {R : Set E} {g : E → TZYQ} {u : E}

theorem gap_jet {b i m} (p : Probe b i x R g u)
    (h : Pays (chart.boxQ x) (nominal.del b i) m) :
    JetBound R (fun y => gap b i (g y)) u m := by
  have hx : JetBound (chart.dirQ x) (gap b i) (g u) m := by
    rw [p.hit]
    unfold gap
    simpa [Label.low] using (h.cjet (chart.dirQ_zero x) 0).cre
  exact hx.comp p.map

end

namespace Signal

abbrev atlas := Itin.cyl .core .rc

abbrev key := memBox .core .rc
abbrev fee (x : TZYQ) := baseWeight .core .rc x.1.1 x.2

def beat (x : TZYQ) := mark .core .rc x / x.2
def correction (x : TZYQ) := gap .core .rc x * x.2⁻¹

def sample (x : TZYQ) : 𝓡 × 𝓡 := (-beat x, x.2)

theorem beat_eq (y) : beat y = chart.b atlas y + correction y := by
  rw [beat, mark, add_div, div_eq_mul_inv (gap _ _ _), chart_b]
  rfl

omit [Nominal] in
theorem A (y) : atlas.A y = y.1.1.2 - y.1.1.1 * y.2 := by
  rw [Atlas.A, atlas, Itin.cyl_v, LayoutBounds.compact (by rfl)]

theorem reg_beat : RegularOn beat deck := by
  refine .div (.add ?_ (reg_gap _ _)) RegularOn.id.snd (fun _ hx => qBand.ne hx.2)
  rw [show (Itin.cyl .core .rc).A = _ from funext A]
  fun_prop

variable [NomExtra]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {R : Set E} {g : E → TZYQ} {u : E}

theorem correction_jet (hx : x ∈ deck) (p : Probe .core .rc x R g u) :
    JetBound R (fun y => correction (g y)) u ‖P‖⁻¹ :=
  (gap_jet p (NomExtra.del _ _ hx)).mul_one_right (p.inv_q hx.2)

theorem beat_close (hx : x ∈ deck) : ‖chart.b atlas x - beat x‖ ≤ ‖P‖⁻¹ := by
  rw [norm_sub_rev, beat_eq, add_sub_cancel_left]
  exact (correction_jet hx (R := univ) (u := (0 : 𝓡)) .const).norm

theorem sample_jet (hx : x ∈ deck) (h : chart.Hot atlas x)
    (p : Probe .core .rc x R g u) :
    PositiveOrderJetBound R (fun y => sample (g y)) u (GratingSpectrum.profileCap .wide) := by
  have hj : CJetOffset R (fun y => beat (g y)) u ‖Om‖⁻¹ := by
    refine (((p.hot h).add (correction_jet hx p).toOffset).mono (by tfast)).congr ?_
    filter_upwards with y
    rw [beat_eq, chart_b, Function.comp_apply, chart_branch]
  exact hj.neg.toMap.prod ((p.q.mono (by tfast : ‖B‖⁻¹ ≤ ‖Bf‖⁻¹)).toMap)

-- Region (time, space, stripe, label) where the signal may be nonzero;
-- see `Attested.burst` in ../ScoreRealize.lean. Here the phase is hot with
-- matching ramp weight. The germ version of vanishing is needed to pay
-- the correct fee outside.
private abbrev Live (x : TZYQ) (j : Label) := Attested.Burst (beat x) x.2 j

variable {j : Label}

private theorem Live.hot (h : Live x j) (hx : x ∈ deck) : chart.Hot atlas x :=
  ⟨rfl, Itin.heat_shift h.heat (by simp) ((beat_close hx).trans_lt (by tfast))⟩

private theorem Live.weight (h : Live x j) (hx : x ∈ deck) :
    (key x).weight.w j = (rampWeight (-beat x)).eval j := by
  rw [chart.weight_hot _ (h.hot hx), Itin.cyl_weight,
    Itin.weight_eq (by rw [sub_self]; tfast)
      ((beat_close hx).trans_lt (by rw [Time.norm_rise]; tfast)),
    Itin.weight_eq_of_license h.license]

private theorem Live.fee_eq (h : Live x j) (hx : x ∈ deck) :
    fee x = Real.exp (-0.275) := by
  have hm := (h.hot hx).bar_A
  rw [chart_bar, A] at hm
  exact ite_eq_left ⟨h.heat.1, h.peak, hm.trans (by tfast)⟩

omit [NomExtra] in
private theorem live_stable (hx : x ∈ deck) :
    ∀ᶠ y in 𝓝 x, Live y j → Live x j := by
  have hx' := (reg_beat.regAt (slab.qSlab.isOpen.mem_nhds hx)).diff.continuousAt
  filter_upwards [hx' (Metric.ball_mem_nhds _ (by tfast : 0 < ‖emissionTimescale‖)),
      (continuous_snd.tendsto x) (Metric.ball_mem_nhds _ (by tfast : 0 < ‖K‖⁻¹))]
    with y hb hq h
  rw [mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm] at hb hq
  exact ⟨h.short.shift hb,
    h.peak.imp (um_trans (hq.le.trans (by tfast))) (um_trans (hq.le.trans (by tfast))),
    h.license.shift hq.le⟩

variable [Capacity] [GratingSpectrum]

def coeff (n : Note) (j : Label) (x : TZYQ) : 𝓒 :=
  wave (Label.ω j * beat x) * spectra n.gr j (sample x)

omit [NomExtra] in
theorem reg_coeff (n j) : RegularOn (coeff n j) deck :=
  ((RegularOn.const _).mul reg_beat).wave.mul
    ((spectra n.gr j).reg.comp (reg_beat.neg.prod RegularOn.id.snd) (fun _ hy => ⟨trivial, hy.2⟩))

variable [LaunchLaw] [Params] {n : Note} (hn : n.OK)
include hn

theorem dem_jet (hx : x ∈ deck) (j) (p : Probe .core .rc x R g u) :
    JetBound R (fun y => (key x).dem j (coeff n j) (g y)) u (fee x * (key x).weight.w j) := by
  by_cases h : Live x j
  · have hw := ((JetBound.const (Label.ω j)).mul (correction_jet hx p)).toOffset.wave
      ((mul_le_mul_of_nonneg_right (Label.norm_ω_le j) (by tfast)).trans (by tfast))
    rw [h.weight hx, h.fee_eq hx]
    have hs := hn.gr.spectral hx.2 (-beat x) j
    rw [show (-beat x, x.2) = sample (g u) by rw [p.hit]; rfl] at hs
    have hf := hs.comp (f := fun y => sample (g y)) (sample_jet hx (h.hot hx) p)
    refine ((hw.mul hf).mono (one_mul _).le).congr ?_
    filter_upwards with y
    rw [Key.dem, chart.phase_hot _ (h.hot hx), chart_branch, coeff, ← mul_assoc, ← wave_add,
      beat_eq, chart_b, mul_add, neg_add_cancel_left]
  · refine (JetBound.zero (mul_nonneg (baseWeight_nonneg ..) ((key x).weight.nonneg j))).congr ?_
    filter_upwards [p.tendsto.eventually (live_stable (j := j) hx),
      p.tendsto.eventually (slab.qSlab.isOpen.mem_nhds hx)] with y hy hy'
    have hz : coeff n j (g y) = 0 := by_contra fun k =>
      h (hy (hn.gr.burst hy'.2 (right_ne_zero_of_mul k)))
    rw [Key.dem, hz, mul_zero]

theorem sees (hx : x ∈ deck) (j) :
    (key x).Sees ((key x).dem j (coeff n j)) (fee x * (key x).weight.w j) :=
  .of_probe (((key x).reg_demFactor j).mul
    ((reg_coeff n j).regAt (slab.qSlab.isOpen.mem_nhds hx))) (fun _ => dem_jet hn hx j)

variable [Differential]

-- Raw cap directions already see regularity; this lets us make a packet.
theorem fits (j) : slab.qSlab.Fits (coeff n j) := by
  refine ⟨reg_coeff n j, 1, fun x hx => ?_⟩
  have ht := norm_time_le hx.1.1.1
  have hc : ‖ns (-0.002)‖ * ‖P‖ * chart.S x.1.1.1 ≤ ‖K‖⁻¹ := by
    rw [chart_S hx.1.1.1]
    exact (mul_le_mul_of_nonneg_left ht (by tfast)).trans (by tfast)
  exact ((sees hn hx j).cjet_cap hx.2 (by tfast) hc).mono
    ((mul_le_of_le_one_right (baseWeight_nonneg ..) ((key x).weight.le j)).trans
      (baseWeight_range ..).2)

def signal (n : Note) : Lanelet :=
  Classical.epsilon fun f => ∀ j x, x ∈ deck → f j x = coeff n j x

theorem signal_eq : ∀ j x, x ∈ deck → signal n j x = coeff n j x := by
  apply Classical.epsilon_spec (p := fun f : Lanelet => ∀ j x, x ∈ deck → f j x = coeff n j x)
  have ht : Tendsto (fun j => ‖spectra n.gr j‖) cofinite (𝓝 0) := by
    simpa using (spectra n.gr).tendsto.norm
  let f j := TrigonometricField.of _ (fits hn j)
  have eq j x (hx : x ∈ deck) : f j x = coeff n j x := TrigonometricField.of_apply _ _ hx
  refine ⟨⟨f, squeeze_zero_norm (fun j => TrigonometricField.norm_le ?_) ht⟩, eq⟩
  intro x hx
  rw [eq j x hx, coeff, norm_mul, norm_wave, one_mul]
  exact (spectra n.gr j).norm_apply_le _

theorem pays (hx : x ∈ deck) : Pays (key x) (signal n) (fee x) := by
  refine ⟨hx, fun j => (sees hn hx j).congr ?_⟩
  filter_upwards [slab.qSlab.isOpen.mem_nhds hx] with y hy
  rw [Key.dem, Key.dem, signal_eq hn _ _ hy]

theorem real : star (signal n) = signal n := by
  refine Pack.ext fun j => TrigonometricField.ext fun x hx => ?_
  rw [Pack.star_apply, TrigonometricField.star_apply,
    signal_eq hn _ _ hx, signal_eq hn _ _ hx, coeff, coeff,
    star_mul', star_wave, map_neg, neg_mul,
      neg_neg, ← TrigonometricField.star_apply, ← Pack.star_apply,
    ← LaunchLaw.star, hn.gr.real]

theorem low (hj : Label.low j) : signal n j = 0 := by
  refine TrigonometricField.ext fun x hx => ?_
  have hz : n.gr j = 0 := by_contra fun h =>
    (hn.gr.toGrateShape.k_or_d h).elim hj.not_isK hj.not_isD
  rw [signal_eq hn _ _ hx, coeff, LaunchLaw.zero _ _ hz, TrigonometricField.zero_apply, mul_zero]
  rfl

omit hn in
theorem rig : RigOn signal noteSet := by
  have g : RigOn (fun n => spectra n.gr) noteSet := Asymptotic.RigOn.pmap RigOn.id.snd spectra
  rw [rigOn_coeff] at g ⊢
  intro j x hx
  exact ((RigOn.const (wave (Label.ω j * beat x))).mul
    (g j (sample x) ⟨trivial, hx.2⟩)).congr (fun _ hn => (signal_eq hn j _ hx).symm)

end Signal
end

/-!
## The boost

Multiply the high signal by the material Jacobian. At the same
time we obtain a representation of the ground (nominal mass plus
boost) by the free launch data in that material coordinate.
-/

variable [Nominal] {x : TZYQ}

def jac (b : Block) (i : Strip) : Lanelet :=
  1 + dz (nominal.del b i)

theorem single_jac (h : nominal.Good) (b i) : Single (jac b i) :=
  .add .one (h.single_del b i).dz

theorem jac_apply (b i) (x) :
    jac b i 0 x = 1 + dz (nominal.del b i) 0 x := by
  rw [jac, Pack.add_apply, TrigonometricField.add_apply]
  congr 1
  classical simp [Pack.one_apply]

variable [Layout] [LayoutBounds]

section Pays
variable [Differential] [NomExtra]

theorem pays_jac (b i) (hx : x ∈ deck) :
    Pays (memBox b i x) (jac b i) 1 :=
  ((Pays.one hx).add ((NomExtra.del b i hx).to_mem _).dz_mem).mono (by tfast)

theorem Quay.jac_sub (h : Quay x) (b i) :
    Pays (memBox b i x) (jac b i - 1) (scalePowerNorm (-0.0008)) := by
  rw [jac, add_sub_cancel_left]
  exact ((NomExtra.del_seam b i h.dom h.norm).to_mem _).dz_mem.mono (by tfast)

end Pays

section Low

variable [Challenge] [Vacuum] [KPop] [DPop] [PadPop] [WideOnly] [NominalLaw]
variable (b : Block) (i : Strip)

omit [LayoutBounds] in
theorem shift_apply (hx : x ∈ deck) :
    nominal.shift b i 0 x = ((-(Frame.t x * design b i x.2) : 𝓡) : 𝓒)
      + nominal.del b i 0 x := by
  rw [NominalLaw.spec.shift_apply b i hx, v0_apply b i hx, AxisymmetricTransport.origin,
    ite_eq_left WideOnly.eq, zero_sub, ← map_mul, neg_mul]

theorem mark_eq (hx : x ∈ deck) :
    Frame.z x + cre (nominal.shift b i 0 x) = mark b i x := by
  rw [shift_apply b i hx, map_add, cre_ofReal, ← add_assoc, ← sub_eq_add_neg]
  rfl

omit [LayoutBounds] in
theorem jac_shift (hx : x ∈ deck) :
    1 + dz (nominal.shift b i) 0 x = jac b i 0 x := by
  rw [jac_apply]
  apply congrArg (1 + ·)
  let c : 𝓒 := (-(Frame.t x * design b i x.2) : 𝓡)
  refine (GratingSpectrum.pd_dir (nominal.shift b i 0) hx Frame.ez).unique
    (((GratingSpectrum.pd_dir (nominal.del b i 0) hx Frame.ez).const_add c).congr_of_eventuallyEq ?_)
  filter_upwards [GratingSpectrum.dir_mem Frame.ez hx] with s hs
  rw [shift_apply b i hs, GratingSpectrum.q_fixed rfl,
    map_add, map_smul, Frame.t_ez, smul_zero, add_zero]

omit [Nominal] [NominalLaw] [Layout] [LayoutBounds] [Vacuum] [KPop] [DPop] [PadPop] in
theorem window_eq (q z) : AxisymmetricTransport.window b i q z = SeedWidth.curtain b i q z := by
  exact congrArg (fun c => @AxisymmetricTransport.window _ c b i q z)
    (congrArg Challenge.mk WideOnly.eq)

theorem mass_apply (hx : x ∈ deck) :
    nominal.m b i 0 x = jac b i 0 x * SeedWidth.base b i x.1.2 x.2 (mark b i x) := by
  rw [NominalLaw.spec.m_apply _ _ hx, NominalLaw.spec.masked_apply _ _ hx,
    AxisymmetricTransport.amplitude, AxisymmetricTransport.dust,
      ite_eq_left WideOnly.eq, add_zero, mark_eq _ _ hx, jac_shift _ _ hx,
    window_eq, SeedWidth.base, map_mul, ← mul_assoc, mul_comm]

end Low

variable [Capacity] [GratingSpectrum]

def boost (n : Note) : Bulk :=
  fun b i => if b = .core ∧ i = .rc then jac .core .rc * Signal.signal n else 0

theorem boost_pad (n : Note) (b i) (h : AxisymmetricTransport.padded b i) : boost n b i = 0 :=
  ite_eq_right (by rintro ⟨rfl, rfl⟩; exact (by decide : ¬ AxisymmetricTransport.padded .core .rc) h)

variable [Params] [Differential] [NomExtra] [LaunchLaw]

theorem rig_boost : RigOn boost noteSet := by
  refine .pi fun b => .pi fun i => ?_
  unfold boost
  by_cases h : b = .core ∧ i = .rc
  · simp only [ite_eq_left h]
    exact Asymptotic.RigOn.pmul (.const _) Signal.rig
  · simp only [ite_eq_right h]
    exact .const _

variable {n : Note} (hn : n.OK)
include hn

theorem pays_boost (b i) (hx : x ∈ deck) :
    Pays (memBox b i x) (boost n b i) (baseWeight b i x.1.1 x.2) := by
  unfold boost
  split
  · next h =>
    rcases h with ⟨rfl, rfl⟩
    exact ((pays_jac _ _ hx).mul (Signal.pays hn hx)).mono (one_mul _).le
  · exact (Pays.zero hx).mono (baseWeight_nonneg ..)

variable [Challenge] [Vacuum] [KPop] [DPop] [PadPop] [NominalLaw]

theorem real_boost : star (boost n) = boost n := by
  funext b i
  change star (boost n b i) = _
  unfold boost
  split
  · rw [star_mul', (single_jac NominalLaw.law.toGood _ _).real, Signal.real hn]
  · exact star_zero _

theorem boost_low (b i j) (hj : Label.low j) : boost n b i j = 0 := by
  unfold boost
  split
  · rw [(single_jac NominalLaw.law.toGood _ _).sole.mul_apply, Signal.low hn hj, mul_zero]
  · rfl

theorem boost_apply (b i j) (hx : x ∈ deck) :
    boost n b i j x = jac b i 0 x * SeedWidth.ping n.gr b i x.2 (mark b i x) j := by
  rw [boost, SeedWidth.ping]
  split
  · next h =>
    rcases h with ⟨rfl, rfl⟩
    rw [(single_jac NominalLaw.law.toGood _ _).sole.mul_apply, TrigonometricField.mul_apply,
      Signal.signal_eq hn _ _ hx]
    rfl
  · rw [mul_zero]; rfl

variable [WideOnly]

theorem ground_apply (b i j) (hx : x ∈ deck) :
    (nominal.m b i + boost n b i) j x =
      jac b i 0 x * SeedWidth.data n.gr b i x.1.2 x.2 (mark b i x) j := by
  rw [Pack.add_apply, TrigonometricField.add_apply, boost_apply hn _ _ _ hx, SeedWidth.data, mul_add]
  split
  · subst j; rw [mass_apply _ _ hx]
  · next h => rw [(NominalLaw.law.single_m _ _).sole _ h, TrigonometricField.zero_apply, mul_zero]

private theorem boost_ride (j) (hx : x ∈ deck) :
    boost n .core .rc j x =
      GratingSpectrum.ride n.gr 0 (nominal.shift .core .rc) j x := by
  rw [boost_apply hn _ _ _ hx, SeedWidth.ping, ite_eq_left ⟨rfl, rfl⟩, GratingSpectrum.ride,
    mark_eq _ _ hx, zero_sub, jac_shift _ _ hx, neg_mul_neg]

theorem continuity (b i) :
    dt (boost n b i) + dz (boost n b i * nominal.u b i) = 0 := by
  rw [mul_comm]
  refine GratingSpectrum.continuity (NominalLaw.law.single_u ..) (NominalLaw.law.shift_eq b i)
    0 n.gr (fun _ hx => hx.2) ?_
  intro j x hx
  by_cases h : b = .core ∧ i = .rc
  · rcases h with ⟨rfl, rfl⟩
    exact .inr (Eventually.mono (slab.qSlab.isOpen.mem_nhds hx) fun _ hy => boost_ride hn j hy)
  · rw [boost, ite_eq_right h]
    exact .inl (Eventually.of_forall fun _ => rfl)

theorem boost_sync [AxisymmetricTransport] [NominalSync] [Birth] [BirthLaw] (b i) :
    Sync univ (boost n b i) (if b = .core ∧ i = .rc then born n.gr else 0) := by
  split
  · next h =>
    rcases h with ⟨rfl, rfl⟩
    intro j x hx hx' ht
    have s := NominalSync.sync.del .core .rc
    rw [boost_ride hn j hx, GratingSpectrum.ride_eq hx hx.2 (δ := nominal.del .core .rc),
      BirthLaw.born_eq _ _ _ hx']
    · rw [s 0 x hx hx' ht, s.dz 0 x hx hx' ht]
    · filter_upwards [slab.qSlab.isOpen.mem_nhds hx] with y hy
      rw [shift_apply _ _ hy, LayoutBounds.compact (by rfl), zero_sub, neg_mul]
  · next h =>
    rw [boost, ite_eq_right h]
    intro _ _ _ _ _
    rfl

end HarmonicTransfer.CylinderCoordinates

end

end OAI.MathematicalPhysics.NavierStokes
