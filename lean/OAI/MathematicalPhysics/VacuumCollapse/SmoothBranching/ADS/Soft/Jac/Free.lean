module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacChorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Free columns in the regular action
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open Action Action.Adapter CEFE RM MeasureTheory Filter Matrix TT.Theory
open Years Wave.WStable Micro Ultra WGeo Set
open scoped Topology ContDiff ComplexConjugate FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise FastInstances.Euclidean
sb_fix_matrix

/-! ## Real free note -/

section
variable [Request] [Design] [Moment]

def solo (i : Tone) (c : ℂ) : Wave :=
  (2 : ℂ)⁻¹ • (c • note i + conj c • note i.flip)

section
variable [Mode]

omit [Mode] in
lemma sum_solo [JointAPI] [BaseAPI] [TT.Theory] [WaveTTAPI] {x : Tune} (hx : Tune.real x) :
    ∑ i : Cal, solo i.tone (x i) = mix x := by
  have e : ∑ i : Cal, conj (x i) • note i.tone.flip = mix x := by
    conv_rhs => rw [← show Tune.rev x = x from hx]
    rw [← sum_flip, mix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show i.flip.tone.flip = i.flip.flip.tone from rfl, Cal.flip_flip, Tune.rev_apply]
  simp only [solo, ← Finset.smul_sum, Finset.sum_add_distrib, ← mix_apply, e,
    ← two_smul ℂ, inv_smul_smul₀ (show (2:ℂ) ≠ 0 by norm_num)]

lemma audible_note (i) : Audible (note i) :=
  ⟨fun _ => (Mode.finite_note _).fits _, Mode.cone_note _ (by norm_num), Mode.tt_note _, Mode.mirror_note _⟩

lemma audible_solo (i : Tone) (c) : Audible (solo i c) where
  rapid s := (((Mode.finite_note i).smul c).add
    ((Mode.finite_note i.flip).smul (conj c))).smul ((2:ℂ)⁻¹) |>.fits _
  cone := (((audible_note _).cone.smul _).add ((audible_note _).cone.smul _)).smul _
  tt := (((audible_note _).tt.smul _).add ((audible_note _).tt.smul _)).smul _
  mirror := by simp only [solo, map_smul, map_add, Mode.mirror_note]
end
end

/-! ## Readout of the free note -/

lemma reading_one (i c p) (l : Label) :
    reading (eyeOne i c p) l = ↑(c * eyeEl i p l.2 l.1).re := by
  rw [reading, Matrix.mulVec, dotProduct]
  simp only [sensor, Matrix.of_apply, ite_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pack.enc_apply]
  change -(↑(-(c * eyeEl i p l.2 l.1).re) : ℂ) = _
  simp only [Complex.ofReal_neg, neg_neg]

section
variable [TT.Theory] [BaseAPI] [JointAPI] [WaveTTAPI]

lemma eye_symm (i : Tone) (p : ESU) (a b) :
    eyeEl i p a b = eyeEl i p b a := by
  have h := both_tt (both_blade i) (.inl rfl)
  obtain ⟨t, q⟩ := p
  rw [(eye_eq ..).1, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
      (h.stf q).symm a b, ((tt_mirror h).stf q).symm a b]

lemma plume_basis (i : Tone) : stoFn (basis i) = lightIn i.1 ∘ plume i := by
  rw [basis_eq, lightCoeff_apply]
  have h := (both_cm (both_blade i)).continuous
  exact stoFn_scoeff (continuous_light _ ((h.add (continuous_mirror h)).const_smul _))

variable [Request] [Design] [Moment] [TimeAPI] [Mode]

lemma flash_note (i : Tone) (p : ESU) (l : Label) :
    flash (note i) p l = eyeEl i p l.1 l.2 := by
  have h := (audible_note i).rapid
  have g : bright (note i) = (elAmp i.vol : ℂ) • note i :=
    Mode.csp_note (fun _ _ n => electricFactor n) i
  obtain ⟨t, q⟩ := p
  rw [electric_flash h, hearing, g, map_smul, Pi.smul_apply, ← stoFn_atTime (h 3),
      Mode.atTime_note, oneAt, map_smul, Pi.smul_apply, plume_basis, (eye_eq ..).1]
  simp [Matrix.mulVec, dotProduct, whisper, plume, Fintype.sum_prod_type, lightIn_apply, mul_add, Finset.sum_add_distrib]
  have hc : (elAmp i.vol : ℂ) ≠ 0 := by exact_mod_cast (amp_pos i).ne'
  field_simp

lemma flash_solo (i : Tone) (c : ℂ) (p : ESU) :
    flash (solo i c) p = reading (eyeOne i c p) := by
  funext l
  rw [flash]
  simp only [solo, map_smul, map_add, Pi.smul_apply, Pi.add_apply, reading_one, smul_eq_mul]
  rw [← flash, ← flash, flash_note, flash_note, e_flip, TT.bar, Matrix.map_apply, ← map_mul,
      eye_symm i p l.1 l.2, Complex.re_eq_add_conj]
  ring

end

/-! ## Empty equations -/

lemma error_empty [SplitAPI] [RawAPI] [GeoExterior] :
    residual 0 = 0 := by
  funext p
  refine (rawError_toRaw_eq_zero_iff (f := 0) cmAt_const).mp ?_
  have e : toRaw 0 = fun q => (ESU.I₀ q, ESU.A₀, 0) := by
    rw [toRaw_clean rfl]
    funext q
    change (_, ESU.A₀ + 0, 0) = _
    rw [add_zero]
    rfl
  let I := ESU.I₀ p
  have d : Ed₂ (0 : ESU → Two LorAlg) p = 0 := by
    have h : CmAt ESU 1 (0 : ESU → Two LorAlg) p := cmAt_const
    have j := GeoExterior.Ed₂_add h h
    rw [add_zero] at j
    exact add_eq_left.mp j.symm
  erw [e, rawError, unsplit]
  refine Prod.ext (GeoExterior.par_I₀ _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change Ed₁ (fun _ => ESU.A₀) p + tSquare ESU.A₀ - map₂ (insertJ I) 0 = 0
    rw [GeoExterior.flat_A₀, (show IsLinearMap ℝ (map₂ (insertJ I)) by poly_fam).map_zero, sub_zero]
  · change Ed₂ 0 p + opWedge ESU.A₀ 0 + gSource I 0 = 0
    rw [d, (show IsLinearMap ℝ (opWedge _) by poly_fam).map_zero,
        (show IsLinearMap ℝ (gSource I) by poly_fam).map_zero, add_zero, add_zero]
  · have g : IsLinearMap ℝ (fun z : Two LorAlg × Current =>
        resH I.Ω (legs ESU.A₀) z.1 z.2) := by poly_fam
    exact g.map_zero

section
variable [ReflectionAPI]

lemma other_zero (p : ESU) : otherConn 0 p = 0 :=
  ((ReflectionAPI.turnOne_unit ReflectionAPI.turnAlg_unit).lin _).map_zero

lemma empty [Period] [StabilizerAPI] : Background (0 : Thread) where
  per _ := rfl
  smooth := cm_const
  good p :=
    ⟨(StabilizerAPI.zero p).a, (map_zero (wrist p 0)).symm⟩
  c_zero _ := rfl
  inversion := funext fun _ => ((ReflectionAPI.viaPhase_unit _).lin _).map_zero
  conn_eq p _ := (other_zero p).symm
  solder_eq _ _ _ _ := by
    have e : (fun _ : ESU => (0 : Phase).solder) = otherSolder 0 := by
      funext p
      rw [otherSolder, other_zero]
      rfl
    rw [← e]
    rfl
end

lemma dNorm_nil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k μ) :
    dNorm k μ (0 : ESU → E) = 0 := by simp [dNorm, Ederivs, frDs_zero]

section
variable [Primitive] [Recovery] [PrimitivePhysical] [ReflectionAPI] [Period]
  {u : Thread}

lemma fees_nil (hu : Cm ESU ∞ u) (hr : response u = 0)
    (hf : EqOn (fault 0 u) 0 ESU.phys) (i : Pane) :
    fees 0 u i = 0 := by
  have he : hem u = 0 := by rw [hem_rsp, hr]; rfl
  have ha : halfA₁ (aw u) = 0 := by rw [ha_rsp, hr, he, map_zero, gain_halfA₁.zero, sub_zero]; rfl
  rw [fees, ha_aw hu, ha, doubled_zero turns_σ, r_hem hu, he, doubled_zero turns_c,
    dNorm_nil, dNorm_nil, zero_add, zero_add]
  have e : fault 0 u =ᵐ[iSlabVol (unroll i)] 0 :=
    (SlabLaw.ae_pos measurableSet_Icc).mono fun _ hp => hf hp
  exact (lpNorm_eq_zero ((memLp_congr_ae e).mpr MemLp.zero) (by norm_num)).mpr e

variable [RawKit] [EulerAPI] [ClipAPI] [StarFacts.Shutters] [StarFacts.Partitions]
  [FreightAPI] [StabilizerAPI] [EdgeAPI] [RawBasic]

lemma empty_entry (hu : Day 0 u) (hr : response u = 0)
    (hf : EqOn (fault 0 u) 0 ESU.phys) :
    opEmpty (entryData u) = 0 ∧ reflectState .wall (entryData u) = entryData u ∧
      CRep (projectPhase (entryData u)) (entryZ u) := by
  let : StagePt := ⟨0⟩
  let : KitPt := ⟨opEmpty, 0, 0, 0, 0, 0, 0, 0⟩
  have hb : baseMatrix = 0 := by
    have hd : doublePhase pump = 0 :=
      doubled_zero (ReflectionAPI.viaPhase_unit _).toTurns
    funext p
    rw [baseMatrix, hd, Pi.zero_apply, smul_zero, RawBasic.baseCell_zero]
    rfl
  have ha : Assembled := ⟨empty, by rw [hb, map_zero, MatOp.zero_mul, MatOp.mul_zero, add_zero]; rfl⟩
  have hj := EulerAPI.onPaper ha hu.entry
  refine ⟨?_, hj.data_wall, hj.phase⟩
  obtain ⟨C, h⟩ := day_bound
  change opK (entryData u) = _
  rw [← MatOp.one_ap (x := opK (entryData u)), ← sum_tile, MatOp.sum_ap]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := h ha u hu i
  rw [show fees pump u i = 0 from fees_nil hu.smooth hr hf i, mul_zero] at e
  exact e.eq_zero
end

lemma physical {p} (hp : p ∈ ESU.phys) : p ∈ ESU.half := (show 0 < ESU.z p from hp).le

/-! ## Extend and gauge-free the free columns -/

section
variable [SecMetric]

def pre (i : Tone) (c : ℂ) : Thread := halfExt (Geo.free i c)

variable [Primitive] [Kinematics]
def overt (i : Tone) (c : ℂ) : Thread := lace 0 (pre i c) 3

end

section
variable [SecMetric] [Geo.FreeLift]

lemma free_var (i c) (p) (hp : p ∈ ESU.half) :
    ∃ f, Geo.Variation 0 f (Geo.free i c) p 0 := by
  obtain ⟨f, h⟩ := Geo.FreeLift.variation i c
  exact ⟨f, h p hp⟩

lemma plain_free [Symphony] (i c) : Plain univ (Geo.free i c) :=
  Symphony.plain_of_variation fun _ hp => free_var _ _ _ hp.2

variable [HalfTheory]

lemma pre_cm (i c) : Cm ESU ∞ (pre i c) :=
  cm_halfExt (fun p hp => (Geo.FreeLift.smooth i c p hp).self_of_nhds)

omit [Geo.FreeLift] [HalfTheory] in
lemma pre_germ (i c) {p} (hp : p ∈ ESU.phys) :
    pre i c =ᶠ[𝓝 p] Geo.free i c := by
  filter_upwards [north_open.mem_nhds hp] with _ hq
  exact halfExt_half (physical hq)

omit [HalfTheory] in
lemma fault_pre (i c) :
    EqOn (fault 0 (pre i c)) 0 ESU.phys := by
  intro p hp
  obtain ⟨_, h⟩ := free_var i c p (physical hp)
  exact (fault_germ (pre_germ i c hp)).trans (fault_variation h)

variable [Request] [Design] [Moment]

lemma pre_day [StabilizerAPI] [EdgeAPI] (i c) : Day 0 (pre i c) where
  smooth := pre_cm i c
  dawn p hp := by
    rw [pre, halfExt_half hp]
    obtain ⟨_, h⟩ := free_var i c p hp
    exact dawn_variation h
  per := by
    have h : modulation i (-Period.len) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      use -(i.freq * ⌊Yradius⌋)
      rw [len_eq, Yperiod]
      have e : (⌊Yradius⌋ : ℂ) = (Yradius : ℂ) := by simp [Yradius]
      push_cast
      rw [e]
      ring
    have h₁ : EqOn (Geo.free i c ∘ ESU.shift Period.len) (Geo.free i c) ESU.half := by
      intro p hp
      rw [Function.comp_apply, ESU.shift, Geo.FreeLift.shift i c p hp, h, one_mul]
    exact congrFun ((halfExt_time _ _).symm.trans (halfExt_eq h₁))
end

lemma stitch_vacuum [Period] [ReflectionAPI] [StabilizerAPI]
    [Kinematics] [Ray.GaugeTheory] [GeoExterior] [RawAPI] [SplitAPI] [ChangeAPI] [EdgeAPI]
    {x : Knot} (hx : Hoop x) {p} (hp : p ∈ ESU.half) :
    fault 0 (stitch 0 x) p = 0 := by
  rw [stitch_fault empty hx hp, error_empty, jet_zero, snag_zero]
  rfl

set_option linter.unusedSectionVars false

section
variable [Request] [Design] [Moment] [SecMetric] [Geo.FreeLift]
  [StabilizerAPI] [EdgeAPI] [PairingAPI] [ReflectionAPI] [CovarianceAPI]
  [Kinematics] [Ray.GaugeTheory] [GeoExterior] [RawAPI] [SplitAPI] [ChangeAPI]
  [Primitive] [Recovery] [PrimitivePhysical] [HalfTheory]

lemma overt_stitch (i c) :
    overt i c = pre i c + stitch 0 (weft 0 (pre i c) 3) :=
  lace_eq cm_const (pre_cm i c) _

lemma overt_day (i c) : Day 0 (overt i c) :=
  (pre_day i c).lace empty _

lemma overt_fault (i c) : EqOn (fault 0 (overt i c)) 0 ESU.phys := by
  intro p hp
  have x := (pre_day i c).weft empty 3
  rw [overt_stitch, fault_add ((pre_cm i c p).of_le (by decide))
    ((stitch_cm empty.smooth x.smooth p).of_le (by decide)), fault_pre i c hp,
    stitch_vacuum x (physical hp), add_zero]

variable [Symphony] [FreeEye]

lemma overt_high (i c) {p} (hp : p ∈ ESU.phys) :
    high (overt i c) p = eyeOne i c p := by
  let x := weft 0 (pre i c) 3
  have hx : Hoop x := (pre_day i c).weft empty 3
  have e : cw (overt i c) =ᶠ[𝓝 p] cw (stitch 0 x) := by
    filter_upwards [north_open.mem_nhds hp] with q hq
    have h := (plain_free i c).c_zero q ⟨trivial, physical hq⟩
    rw [overt_stitch]
    change cw (pre i c) q + _ = _
    rw [cw, pre, halfExt_half (physical hq), h, zero_add]
    rfl
  change highDiff _ p + fw _ p = _
  rw [highDiff_bird, jet_germ e, ← highDiff_bird, overt_stitch]
  change _ + (fw (pre i c) p + _) = _
  rw [add_left_comm]
  change fw _ _ + high (stitch 0 x) p = _
  rw [stitch_empty_high hx (physical hp), add_zero, fw, pre, halfExt_half (physical hp)]
  exact FreeEye.half i c (physical hp)

variable [Mode] [TT.Theory] [BaseAPI] [TimeAPI] [JointAPI] [WaveTTAPI]
  [RawKit] [EulerAPI] [ClipAPI] [StarFacts.Shutters] [StarFacts.Partitions]
  [FreightAPI] [RawBasic] [StationAPI] [RawStation] [MirrorOK]
  [ExtOpAPI] [Vac] [VacBasic] [VacStation] [Resonance]

lemma entry_fits {u} (hu : Entry u) (s) :
    Fits (temp s) (entryData u) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s
  obtain ⟨C, hC, h⟩ := FreightAPI.global_bound k
  exact (h hu 0).fits.wmono (temp.mono hk.le)

lemma overt_read (i c) :
    freeV† (entryData (overt i c)) = solo i c ∧
    freeU (solo i c) = entryData (overt i c) ∧
    CRep (projectPhase (freeU (solo i c))) (entryZ (overt i c)) := by
  have d := overt_day i c
  obtain ⟨k, r, h⟩ := empty_entry d (response_lace_empty empty (pre_day i c) 2) (overt_fault i c)
  obtain ⟨v, u⟩ := spark (entry_fits d.entry) r k d.smooth h (audible_solo i c)
    (fun p hp => by rw [flash_solo, overt_high i c hp])
  exact ⟨v, u, by rw [u]; exact h⟩

end

/-! ## Free chorus -/

variable [Request] [Design] [SecMetric] [Geo.FreeLift]
  [StabilizerAPI] [EdgeAPI] [PairingAPI] [ReflectionAPI] [CovarianceAPI]
  [Kinematics] [Ray.GaugeTheory] [GeoExterior] [RawAPI] [SplitAPI] [ChangeAPI]
  [Primitive] [Recovery] [PrimitivePhysical] [HalfTheory] [Symphony] [FreeEye]

lemma wrist_nil (p : ESU) (x : Phase) :
    wrist p 0 x = Generator.bCoord (ESU.I₀ p) (x.plane 1) := by
  have e : (0 : Phase).solder = 1 := by
    rw [PairingAPI.solder_eq, (show (0 : Phase).a = 0 from rfl), PairingAPI.legPart_lin.map_zero,
        add_zero]
  rw [← e]
  rfl

lemma legato_stitch [Period] {x} (hx : Hoop x) : Legato univ (stitch 0 x) := by
  have h := stitch_cm empty.smooth hx.smooth
  apply Symphony.legato_of_linear isOpen_univ (fun p _ => h p)
  · exact fun p hp hz => ((dawn_stitch empty hx hp.2).wall hz).vanishes
  · exact fun p hp => (dawn_stitch empty hx hp.2).dual.trans (wrist_nil p _)
  intro p hp
  simpa only [zero_smul, zero_add, stitch_vacuum hx hp.2] using
    fault_line (empty.smooth p) (h p) 0

lemma entryZ_eq {u v : Thread} (e : EqOn u v ESU.half) : entryZ u = entryZ v := by
  suffices h : doublePhase u = doublePhase v by rw [entryZ, entryZ, h]
  funext p
  unfold doublePhase Reflection.doubled
  split
  · exact e ‹_›
  · exact congrArg _ (e (wall_in ‹_›))

variable [ModeAPI] [TT.Theory] [BaseAPI] [TimeAPI] [JointAPI] [WaveTTAPI]
  [RawKit] [EulerAPI] [ClipAPI] [GalaxyAPI]
  [FreightAPI] [RawBasic] [StationAPI] [RawStation] [MirrorOK]
  [ExtOpAPI] [Vac] [VacBasic] [VacStation] [Resonance]

lemma play_sum [Moment] (x : Tune) (s : Finset Cal) :
    ∃ y, Hoop y ∧
      CRep (projectPhase (freeU (∑ i ∈ s, solo i.tone (x i))))
        (entryZ (∑ i ∈ s, Geo.free i.tone (x i) + stitch 0 y)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, Hoop.zero, by simp [stitch_zero, entryZ_lin.map_zero, CRep.zero]⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, ey⟩ := ih
    have hx := (pre_day i.tone (x i)).weft empty 3
    refine ⟨_, hx.add hy, ?_⟩
    rw [stitch_add hx.smooth hy.smooth, Finset.sum_insert hi, Finset.sum_insert hi,
        add_add_add_comm, entryZ_lin.map_add, map_add, map_add]
    refine CRep.add ?_ ey
    refine (entryZ_eq (u := overt i.tone (x i)) ?_) ▸ (overt_read i.tone (x i)).2.2
    intro p hp
    rw [overt_stitch, Pi.add_apply, pre, halfExt_half hp]
    rfl

theorem chorus [Scene] : Chorus where
  play := by
    refine Ev.of_forall ?_
    intro _ x hx
    obtain ⟨y, hy, ey⟩ := play_sum x Finset.univ
    rw [sum_solo hx] at ey
    refine ⟨song x, song x + stitch 0 y, plain_song x, F_song x,
      Symphony.add (plain_song x).toLegato (legato_stitch hy), ey, fun t s h => ?_⟩
    have r := half_pos (dist_pos.mpr h.symm)
    let b : ContDiffBump t := ⟨_, _, half_pos r, half_lt_self r⟩
    have g := hy.weight (ESU.cm_fst.postcomp b.contDiff)
    refine ⟨_, legato_stitch g, fun q _ => ?_, fun q _ => ?_⟩
    · rw [Pi.add_apply, add_sub_cancel_left]
      refine stitch_germ ?_
      filter_upwards [continuousAt_fst.eventually b.eventuallyEq_one] with p hp
      change b p.1 • _ = _
      rw [hp, Pi.one_apply, one_smul]
    · suffices h : stitch 0 _ (s, q) = stitch 0 0 (s, q) by rw [h, stitch_zero, Pi.zero_apply]
      refine stitch_germ ?_
      filter_upwards [(continuousAt_fst.dist continuousAt_const).eventually
        (lt_mem_nhds (show b.rOut < dist s t from half_lt_self (dist_pos.mpr h.symm)))] with p hp
      change b p.1 • _ = _
      rw [b.zero_of_le_dist (le_of_lt hp), zero_smul]
      rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Jac.chorus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
