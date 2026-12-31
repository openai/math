module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReader
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartition

/-!
# Estimates and parameter calculus for repeated channels

Common tools for ReadAPI and the settings estimates. Organization:

* smoothness through order k, from hypotheses on the closed sensor supports;
* `scan` (the refined stencil) and uniform active lists;
* calculus on response as a germ;
* mixed-symbol costs included, by putting parameter derivatives inside
  (innermost, hence **right** end of the derivative list), commuting
  them through the response, then invoking FIR for the remaining
  spacetime derivatives — only values of the parameter derivatives
  are needed there;
* tightness to get the sensitivity result;
* `Gentle.reader` and fixed-list criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Topology MeasureTheory Function

/-! ## Integrating one sensor

Bundle the input on the sensor support as a continuous function.
Smoothness into this Banach space follows by `joint_curry`.
Sensor readout commutes with parameter derivatives because it acts
linearly and continuously on this space (as do point evaluations).
-/

variable {E F I ι : Type} [Fintype ι]
    {k : ℕ∞}

section Sensor

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Channel ι F} {u : E → X 4 → ι → ℝ} {p : E}

/-- Sensor hypotheses for our parameter calculus. -/
def SensorReg (c : Channel ι F) : Prop :=
  Continuous c.sensor ∧ HasCompactSupport c.sensor

namespace SensorReg

variable (h : SensorReg c)
include h

local notation "S" => tsupport c.sensor
local notation "R" => (ι → ℝ)

/-- Readout as a bounded functional on the sensor support. -/
private theorem operator [CompactSpace S] :
    ∃ L : C(S, R) →L[ℝ] ℝ, ∀ (f : C(S, R)) (v : X 4 → R),
      (∀ y : S, f y = v y) → L f = c.read v := by
  classical
  let extend (f : C(S, R)) (y : X 4) : R := if h : y ∈ S then f ⟨y, h⟩ else 0
  have e (f) (y : S) : extend f y = f y := dite_eq_left y.property
  have hi f := c.integrable_test h.1 h.2 (u := extend f)
    (continuousOn_iff_continuous_domRestrict.mpr <|
      f.continuous.congr (fun y => (e f y).symm))
  let L : C(S, R) →ₗ[ℝ] ℝ :=
    { toFun := fun f => c.read (extend f)
      map_add' := fun f g => (c.read_congr (fun y hy => by simp [extend, hy])).trans
        (c.read_add (hi f) (hi g))
      map_smul' := fun a f => (c.read_congr (fun y hy => by simp [extend, hy])).trans
        (c.read_smul a (extend f)) }
  refine ⟨L.mkContinuous _ (fun f => c.norm_read_le h.1 h.2 (fun y hy => ?_)),
    fun _ _ hv => c.read_congr fun y hy => (e _ ⟨y, hy⟩).trans (hv _)⟩
  exact (congrArg norm (e f ⟨y, hy⟩)).trans_le (f.norm_coe_le_norm _)

omit h in
private theorem curry [CompactSpace S] (hu : ∀ y ∈ S, CAt k (uncurry u) (p, y)) :
    ∃ g : E → C(S, R), CAt k g p ∧ ∀ᶠ q in 𝓝 p, ∀ y : S, g q y = u q y := by
  have hj (y : S) : Joint k (fun z : Unit × S => fun q => u q z.2) ((), y) p :=
    (joint_id.prodMk (joint_const_space' (continuous_subtype_val.comp continuous_snd))).post
      (g := uncurry u) (hu y y.property)
  obtain ⟨g, hg, he⟩ := joint_curry hj
  exact ⟨g (), hg.contDiffAt, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he⟩

theorem read_cat (hu : ∀ y ∈ tsupport c.sensor, CAt k (uncurry u) (p, y)) :
    CAt k (fun q => c.read (u q)) p := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp h.2
  obtain ⟨L, hL⟩ := h.operator
  obtain ⟨g, hg, he⟩ := curry hu
  exact (hg.clm L).congr (he.mono fun _ he => (hL _ _ he).symm)

variable [Axes E I]

theorem read_pds (w : List I)
    (hu : ∀ y ∈ tsupport c.sensor, CAt w.length (uncurry u) (p, y)) :
    pds w (fun q => c.read (u q)) p =
      c.read (fun y => pds w (fun z => u z y) p) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp h.2
  obtain ⟨L, hL⟩ := h.operator
  obtain ⟨g, hg, he⟩ := curry hu
  refine (pds_congr w ?_).trans ((pds_clm L w hg).trans (hL _ _ (fun y => ?_)))
  · exact he.mono fun _ he => (hL _ _ he).symm
  · exact (pds_clm (ContinuousMap.evalCLM ℝ y) w hg).symm.trans
      (pds_congr w (he.mono fun _ he => he y))

omit [Axes E I] in
private theorem near (w : List I)
    (hu : ∀ y ∈ tsupport c.sensor, CAt w.length (uncurry u) (p, y)) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ tsupport c.sensor, CAt w.length (uncurry u) (q, y) :=
  h.2.eventually_forall_of_forall_eventually fun y hy => (hu y hy).ev_nat

end SensorReg
end Sensor

local notation:max "T(" t ")" => (X.cons t (0 : X 3))

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

section Single

variable {cs : List (Channel ι F)} {t P d : ℝ} {x : X 4} {V W : Set (X 4)}

/-! ## Geometry of the scan -/

theorem scan_delay {y} (hy : y ∈ scan t P d W x) : y 0 + d ≤ x 0 :=
  le_sub_iff_add_le.mp hy.2.2

theorem scan_subset (hp : 0 < P) (hd : 0 ≤ d) :
    scan t P d W x ⊆ stencil P W x := by
  intro y hy
  exact ⟨hy.1, by linarith only [hy.2.1, (shiftBlock_back t x hp).2],
    by linarith only [hd, scan_delay hy]⟩

theorem scan_slab (hp : 0 < P) (hd : 0 ≤ d)
    (m : ℤ) (hx : x 0 - m * P ∈ Ico t (t + P)) {y}
    (hy : y ∈ scan t P d W x) : y 0 - m * P ∈ Ioo t (t + P) :=
  ⟨lt_sub_iff_add_lt.mpr ((shiftBlock_eq hp m hx) ▸ hy.2.1),
    by linarith only [hd, scan_delay hy, hx.2]⟩

theorem scan_trans (hp : 0 < P) (hd : 0 ≤ d) {y z}
    (hy : y ∈ scan t P d W x) (hz : z ∈ scan t P d W y) :
    z ∈ scan t P d W x := by
  let m := ⌊(x 0 - t) / P⌋
  have w := scan_slab hp hd m (shiftBlock_back t x hp) hy
  have e : shiftBlock t P y = shiftBlock t P x := shiftBlock_eq hp m ⟨w.1.le, w.2⟩
  exact ⟨hz.1, e ▸ hz.2.1, by linarith only [hd, scan_delay hy, scan_delay hz]⟩

theorem RepeatOn.scanned (h : RepeatOn k V d t P cs)
    (hV : repeatSet P V ⊆ W)
    (m : ℤ) {c} (hc : c ∈ cs) (ha : x - T(m * P) ∈ tsupport c.act) {y}
    (hy : y ∈ tsupport c.sensor) :
    y + T(m * P) ∈ scan t P d W x := by
  obtain ⟨hw, ht⟩ := h.toChannelsOn.sample hc ha hy
  have act := h.active _ hc _ ha
  have e : shiftBlock t P x = m * P := shiftBlock_eq h.pos m ⟨act.1.le, act.2⟩
  refine ⟨hV ⟨m, y, hw, rfl⟩, ?_⟩
  change y 0 + d ≤ x 0 - m * P at ht
  rw [tick_time, e]
  exact ⟨add_lt_add_left (h.window y hw).1 _, by linarith only [ht]⟩

/-! ## Local dependence and commutation -/

theorem ChannelsOn.sensor_reg (h : ChannelsOn k W d cs) {c} (hc : c ∈ cs) : SensorReg c :=
  ⟨(h.sensorCD _ hc).continuous, h.sensorCompact _ hc⟩

namespace RepeatOn
variable (h : RepeatOn ⊤ V d t P cs)
  (hV : repeatSet P V ⊆ W)

include h

private theorem reg (i) : SensorReg (cs.get i) :=
  h.sensor_reg (cs.get_mem i)

include hV

/-- Keep only active channels, valid as a germ jointly in the input. -/
private theorem active_joint (x) :
    ∃ b : ℝ, ∃ J : Finset (Fin cs.length),
      (∀ i ∈ J, ∀ y ∈ tsupport (cs.get i).sensor, y + T(b) ∈ scan t P d W x) ∧
      ∀ᶠ y in 𝓝 x, ∀ u, responseRep t P cs u y =
        ∑ i ∈ J, (cs.get i).read (shift b u) • (cs.get i).act (y - T(b)) := by
  let m := ⌊(x 0 - t) / P⌋
  have c : ContinuousAt (fun y => y - T(m * P)) x := by fun_prop
  obtain ⟨J, hJ, e⟩ := response_joint cs (x - T(m * P))
  refine ⟨m * P, J, fun i hi _ hy =>
    h.scanned hV m (cs.get_mem i) (hJ i hi) hy, ?_⟩
  filter_upwards [h.trans_uniform m (Ico_subset_Icc_self (shiftBlock_back t x h.pos)),
    c.eventually e] with y h₁ h₂ u
  rw [h₁, h₂]

theorem congr_scan_aux {u v} (hu : EqOn u v (scan t P d W x)) :
    responseRep t P cs u =ᶠ[𝓝 x] responseRep t P cs v := by
  obtain ⟨b, J, hJ, e⟩ := h.active_joint hV x
  filter_upwards [e] with y he
  rw [he, he]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (· • _) ((cs.get i).read_congr (fun _ hy => hu (hJ i hi _ hy)))

variable {p : E} {u v : E → X 4 → ι → ℝ}

theorem germ_scan [TopologicalSpace E]
    (hu : ∀ y ∈ scan t P d W x, uncurry u =ᶠ[𝓝 (p, y)] uncurry v) :
    ∀ᶠ z : E × X 4 in 𝓝 (p, x),
      responseRep t P cs (u z.1) z.2 = responseRep t P cs (v z.1) z.2 := by
  obtain ⟨b, J, hJ, e⟩ := h.active_joint hV x
  have eq : ∀ᶠ q in 𝓝 p, ∀ i ∈ J,
      EqOn (shift b (u q)) (shift b (v q)) (tsupport (cs.get i).sensor) := by
    refine J.eventually_all.mpr fun i hi => ?_
    unfold EqOn
    refine (h.reg i).2.eventually_forall_of_forall_eventually fun y hy => ?_
    have c : ContinuousAt (fun z : E × X 4 => (z.1, z.2 + T(b))) (p, y) := by fun_prop
    exact c.eventually (hu _ (hJ i hi y hy))
  filter_upwards [continuousAt_snd.eventually e, continuousAt_fst.eventually eq] with z he heq
  rw [he, he]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (· • _) ((cs.get i).read_congr (heq i hi))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit h hV in
private theorem cat_shift (b : ℝ) (y : X 4) (hu : CAt k (uncurry u) (p, y + T(b))) :
    CAt k (uncurry (fun q => shift b (u q))) (p, y) :=
  hu.chain (x := (p, y)) (f := fun z => (z.1, z.2 + T(b))) (by unfold CAt; fun_prop)

theorem cat_scan
    (hu : ∀ y ∈ scan t P d W x, CAt k (uncurry u) (p, y)) :
    CAt k (fun z : E × X 4 => responseRep t P cs (u z.1) z.2) (p, x) := by
  obtain ⟨b, J, hJ, e⟩ := h.active_joint hV x
  have he := (continuousAt_snd (p := (p, x))).eventually e
  refine CAt.congr ?_ (he.mono fun z hz => hz (u z.1))
  refine ContDiffAt.sum fun i hi => ?_
  have g := (h.reg i).read_cat (fun y hy => cat_shift b y (hu _ (hJ i hi y hy)))
  exact (g.chain (x := (p, x)) contDiffAt_fst).smul
    (CAt.chain (CAt.lower (h.actCD _ (cs.get_mem i)).contDiffAt le_top)
      (contDiffAt_snd.sub contDiffAt_const))

theorem pds_scan [Axes E I] (w : List I)
    (hu : ∀ y ∈ scan t P d W x, CAt w.length (uncurry u) (p, y)) :
    ∀ᶠ z : E × X 4 in 𝓝 (p, x),
      pds w (fun q => responseRep t P cs (u q) z.2) z.1 =
        responseRep t P cs (fun y => pds w (fun q => u q y) z.1) z.2 := by
  obtain ⟨b, J, hJ, e⟩ := h.active_joint hV x
  have near : ∀ᶠ q in 𝓝 p, ∀ i ∈ J, ∀ y ∈ tsupport (cs.get i).sensor,
      CAt w.length (uncurry (fun q => shift b (u q))) (q, y) :=
    J.eventually_all.mpr fun i hi =>
      (h.reg i).near w (fun y hy => cat_shift b y (hu _ (hJ i hi y hy)))
  filter_upwards [continuousAt_snd.eventually e, continuousAt_fst.eventually near] with z he hn
  simp_rw [he]
  rw [pds_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight ((cs.get i).act (z.2 - T(b)))
    exact (pds_clm L w ((h.reg i).read_cat (hn i hi))).trans
      (congrArg L ((h.reg i).read_pds w (hn i hi)))
  · exact fun i hi => ((h.reg i).read_cat (hn i hi)).smul contDiffAt_const

theorem param_impl (hd : 0 ≤ d) : ReadParam P W (responseRep t P cs) where
  cAt hu := h.cat_scan hV (fun _ hy => hu _ (scan_subset h.pos hd hy))
  pds w hu := h.pds_scan hV w (fun _ hy => hu _ (scan_subset h.pos hd hy))
  germ hu := h.germ_scan hV (fun _ hy => hu _ (scan_subset h.pos hd hy))

end RepeatOn
end Single

/-! ## Parameter estimates -/

open Gauge

variable {K : Scale} {G : Gauge}
  {cs : ℋ (List (Channel ι F))} {c : ℋ (Channel ι F)}
  {V W : ℋ (Set (X 4))} {t P d b : ℋ ℝ} {x : ℋ (X 4)}

section Param

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  {pc : ℋ (I → ℝ)} {u : ℋ (E → X 4 → ι → ℝ)} {p : ℋ E}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem reg_ev
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ W) →
      ∃ cost : ℋ (Fin 4 → ℝ), G.Sym k (uncurry u) (p, y) (Sum.elim pc cost) b)
    (n : ℕ) (hn : n ≤ k) :
    Ev (∀ y ∈ W, CAt n (uncurry u) (p, y)) :=
  Ev.forall_imp.mpr fun y hy =>
    let ⟨_, h⟩ := hu y hy
    h.uc n hn

theorem Soft.read_sym (h : Soft G cs) (hc : Ev (c ∈ cs)) (hr : Ev (SensorReg c))
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ tsupport c.sensor) →
      ∃ cost : ℋ (Fin 4 → ℝ), G.Sym k (uncurry u) (p, y) (Sum.elim pc cost) b) :
    G.Sym k (fun q => c.read (u q)) p pc b := by
  constructor
  · intro n hn
    evt [hr, reg_ev hu n hn] with h hg
    exact h.read_cat hg
  intro w hw _
  refine (h.read hc hr
    (u := fun y => pds w (fun q => u q y) p) ?_).congr ?_
  · intro y hy
    obtain ⟨_, h⟩ := hu y hy
    exact (h.curryLeft (m := ⊤) (fun _ _ => trivial)).bound w hw
  · evt [hr, reg_ev hu _ hw] with h hg
    exact (h.read_pds _ hg).symm

/-- The exact commutations and FIR pricing imply parameter estimates. -/
private theorem FIR.param_sym
    {L : ℋ ((X 4 → ι → ℝ) → X 4 → F)}
    (h : FIR K P W L) (hp : Ev (ReadParam P W L))
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) →
      ∃ cost : ℋ (Fin 4 → ℝ),
        K.g.Sym k (uncurry u) (p, y) (Sum.elim pc cost) b) :
    K.g.Sym k (fun z => L (u z.1) z.2) (p, x) (Sum.elim pc 1) b := by
  have reg : UCAt k (fun z => L (u z.1) z.2) (p, x) :=
    fun n hn => (hp.and (reg_ev hu n hn)).mono fun ⟨h, hr⟩ => h.cAt hr
  refine ⟨reg, ?_⟩
  intro w hw _
  obtain ⟨l, r, hperm⟩ : ∃ (l : List I) (r : List (Fin 4)), w.Perm (r.map Sum.inr ++ l.map Sum.inl) :=
    ⟨_, _, perm_join' w⟩
  have len : w.length = r.length + l.length := by simpa using hperm.length_eq
  have wl : (l.length : ℕ∞) ≤ w.length := by rw [len, Nat.cast_add]; exact le_add_self
  have g : K.g.Sym ⊤ (L (fun y => pds l (fun q => u q y) p))
      x 1 (b * (l.map pc).prod) :=
    h.sym fun y hy =>
      let ⟨_, h⟩ := hu y hy
      (h.curryLeft (m := ⊤) (fun _ _ => trivial)).bound l (wl.trans hw)
  refine ((g.bound r le_top).congr ?_).congr_right ?_
  · evt [hp, reg _ hw, reg_ev hu _ (wl.trans hw)] with hp hr hl
    rw [pds_perm hperm hr, pds_rl r l (len ▸ hr)]
    have c : ContinuousAt (fun y => (p, y)) x := by fun_prop
    exact pds_congr r ((c.eventually (hp.pds l hl)).mono fun _ e => e.symm)
  · evt []
    rw [(hperm.map (Sum.elim pc 1)).prod_eq]
    simp only [List.map_append, List.prod_append, List.map_map]
    exact (mul_right_comm ..).trans (mul_assoc ..)

end Param

/-! ## Suppression of quiet test inputs -/

theorem unit_band {u : ℋ (X 4 → F)} {has : (ℋ (X 4)) → Prop}
    (hu : ∀ y : ℋ (X 4), has y → K.g.Sym ⊤ u y 1 1) :
    (View.mk (K := K) has (fun _ => 1)).Band 0 0 0 u := by
  intro n y hy
  simp only [max_self, mul_zero, add_zero, Real.rpow_zero, mul_one]
  exact (hu y hy).lower le_top

section Quiet

omit [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem SensorReg.split {c : Channel ι F} (h : SensorReg c) (b : ℝ)
    {u : X 4 → ι → ℝ} (hu : ContinuousOn (shift b u) (tsupport c.sensor)) :
    (∑ i, ∫ y, c.sensor (y + -T(b)) i * u y i) = c.read (shift b u) := by
  rw [Channel.read, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add_right_eq_self _ T(b)]
    simp only [add_neg_cancel_right]
    rfl
  · intro i _
    have hc := h.1
    have g : ContinuousOn (fun y => c.sensor y i * shift b u y i) (tsupport c.sensor) := by
      fun_prop
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp
      (g.integrableOn_compact h.2)
    intro y hy
    by_contra h
    exact hy (by simp [image_eq_zero_of_notMem_tsupport h])

theorem QuietTest.read {u : ℋ (X 4 → ι → ℝ)} (h : QuietTest K W u)
    (hr : Ev (SensorReg c)) (hb : Ev (∀ y ∈ tsupport c.sensor, ‖y‖ ≤ K.val))
    (hs : ∀ y : ℋ (X 4), K.g.Sym ⊤ c.sensor y 1 1) (b : ℋ ℝ)
    (hW : Ev (∀ y ∈ tsupport c.sensor, y + T(b) ∈ W)) :
    K.Negl (c.read (shift b u)) := by
  have q (i : ι) : K.Negl (∫ y, c.sensor (y + -T(b)) i * u y i) := by
    refine h.quiet (fun y => c.sensor (y + -T(b)) i) T(b) i ⟨0, unit_band ?_⟩ ?_
    · exact fun y _ => (hs (y + -T(b))).translate.apply i
    · evt [hb, hW]
      intro y hy
      have hy' : y + -T(b) ∈ tsupport c.sensor :=
        tsupport_comp_subset_preimage _ (continuous_id'.add_const (-T(b)))
          (tsupport_comp_subset (g := fun v : ι → ℝ => v i) rfl _ hy)
      exact ⟨by simpa using hW _ hy',
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm, sub_eq_add_neg]; exact hb _ hy')⟩
  intro a
  rw [Scale.bd_iff_dom]
  refine (Dom.sum Finset.univ (fun i _ => (q i a).dom)).congr ?_
  evt [hr, h.continuous, hW] with hr hc hW
  exact hr.split b (hc.comp (continuous_id'.add continuous_const).continuousOn (fun _ => hW _))

end Quiet

/-! ## Reader assembly -/

theorem Soft.scan_sym (h : Soft G cs)
    (hr : Ev (RepeatOn ⊤ V d t P cs)) (hw : Ev (repeatSet P V ⊆ W))
    {u : ℋ (X 4 → ι → ℝ)}
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Dom (u y) b) :
    G.Sym ⊤ (ER.responseRep t P cs u) x 1 b := by
  apply h.responseRep hr
  intro m y hy c hc ha
  refine h.read hc ?_ ?_
  · evt [hr, hc]
    exact hr.sensor_reg hc
  intro z hz
  apply hu (z + T(m * P))
  evt [hr, hw, hy, hc, ha, hz]
  apply hr.scanned hw m hc _ hz
  rwa [hy.2, add_sub_cancel_right]

/-- A soft list with localized sensors. -/
structure Gentle (K : Scale) (cs : ℋ (List (Channel ι F))) : Prop extends Soft K.g cs where
  tight {c : ℋ (Channel ι F)} : Ev (c ∈ cs) →
    Ev (∀ y ∈ tsupport c.sensor, ‖y‖ ≤ K.val)

theorem Gentle.quiet (h : Gentle K cs)
    (hr : Ev (RepeatOn ⊤ V d t P cs)) (hw : Ev (repeatSet P V ⊆ W))
    {u : ℋ (X 4 → ι → ℝ)} (hu : QuietTest K W u)
    (hc : Ev (c ∈ cs)) (m : ℋ ℤ) :
    K.Negl (c.read (shift (m * P) u)) := by
  refine hu.read ?_ (h.tight hc) (h.sensor hc) _ ?_
  · evt [hr, hc]
    exact hr.sensor_reg hc
  · evt [hr, hw, hc]
    exact fun _ hy => hw ⟨m, _, hr.sensorSupp _ hc hy, rfl⟩

theorem Gentle.reader (h : Gentle K cs) {d : ℝ}
    (hr : Ev (RepeatOn ⊤ V d t P cs)) (hw : Ev (repeatSet P V ⊆ W)) (hd : 0 < d) :
    Reader K P W (responseRep t P cs) := by
  have hf := h.fir hr (Ev.all hd.le) hw
  have hp := (hr.and hw).mono (fun ⟨hr, hw⟩ => hr.param_impl hw hd.le)
  refine ⟨hf, ⟨d, hd, ?_⟩, hp, ?_, fun hu => hf.param_sym hp hu⟩
  · intro u x b hu
    apply h.scan_sym hr hw
    intro y hy
    exact hu y ((hr.and hy).mono fun ⟨r, s⟩ => scan_subset r.pos hd.le s)
      (hy.mono fun g => scan_delay g)
  · intro u hu n a x _
    refine (h.responseRep hr ?_).lower le_top
    intro m y _ c hc _
    exact ((h.quiet hr hw hu hc m) a).dom.congr_right (Ev.all (one_mul _).symm)

theorem Reader.congr {L M : ℋ ((X 4 → ι → ℝ) → X 4 → F)}
    (h : Reader K P W L) (he : Ev (L = M)) : Reader K P W M where
  exact := by evt [h.exact, he] with r e; rw [← e]; exact r
  param_exact := by evt [h.param_exact, he] with r e; rw [← e]; exact r
  sym a := (h.sym a).congr (by evt [he] with e; rw [e])
  param a := (h.param a).congr (by evt [he] with e; rw [e])
  delay := by
    obtain ⟨d, hd, h'⟩ := h.delay
    exact ⟨d, hd, fun a => (h' a).congr (by evt [he] with e; rw [e])⟩
  sensitive := fun a n b y hy => (h.sensitive a n b y hy).congr (by evt [he] with e; rw [e])

/-! ## Fixed channels -/

private theorem fixed_list
    (hf : ∃ l : List (Channel ι F), Ev (cs = l))
    (h : Ev (ChannelsOn ⊤ V d cs)) (hc : Ev (∀ c ∈ cs, HasCompactSupport c.act)) :
    ∃ l : List (Channel ι F), Ev (cs = l) ∧
      (∃ V d, ChannelsOn ⊤ V d l) ∧ (∀ c ∈ l, HasCompactSupport c.act) := by
  obtain ⟨l, e⟩ := hf
  refine ⟨l, e, Ev.const_iff.mp ?_⟩
  evt [h, hc, e]
  rw [e] at h hc
  exact ⟨⟨_, _, h⟩, hc⟩

private theorem pick {l : List E} {xs : ℋ (List E)} {x : ℋ E}
    (e : Ev (xs = l)) (h : Ev (x ∈ xs)) : ∃ y ∈ l, Ev (x = y) :=
  Ev.exists_mem_const l.finite_toSet (by evt [e, h]; rwa [e] at h)

theorem Soft.of_fixed
    (hf : ∃ l : List (Channel ι F), Ev (cs = l))
    (h : Ev (ChannelsOn ⊤ V d cs))
    (hc : Ev (∀ c ∈ cs, HasCompactSupport c.act)) :
    Soft G cs := by
  obtain ⟨l, e, ⟨_, _, h⟩, hc⟩ := fixed_list hf h hc
  refine ⟨(Dom.const (l.length : ℝ)).congr (by evt [e]; rw [e]), ?_, ?_, ?_⟩ <;>
    intro c hm <;> obtain ⟨c', m, e⟩ := pick e hm
  · exact (Dom.const c'.mass).congr (e.mono fun e => congrArg _ e.symm)
  · intro y
    apply (G.sym_of_compactSupport (h.sensorCompact _ m) (h.sensorCD _ m) y).congr
    evt [e]
    rw [e]
  · intro y
    apply (G.sym_of_compactSupport (hc _ m) (h.actCD _ m) y).congr
    evt [e]
    rw [e]

theorem compact_tight (K : Scale) {s : Set (X 4)} (h : IsCompact s) :
    Ev (∀ y ∈ s, ‖y‖ ≤ K.val) := by
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuousOn continuousOn_id
  exact (K.large B).mono fun hb _ hy => (hB _ hy).trans hb

theorem Gentle.of_fixed
    (hf : ∃ l : List (Channel ι F), Ev (cs = l))
    (h : Ev (ChannelsOn ⊤ V d cs))
    (hc : Ev (∀ c ∈ cs, HasCompactSupport c.act)) :
    Gentle K cs := by
  refine ⟨Soft.of_fixed hf h hc, ?_⟩
  intro c hm
  obtain ⟨l, e, ⟨_, _, h⟩, _⟩ := fixed_list hf h hc
  obtain ⟨_, m, e⟩ := pick e hm
  have hc' := h.sensorCompact _ m
  evt [e, compact_tight K hc'] with e ht
  rwa [e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
