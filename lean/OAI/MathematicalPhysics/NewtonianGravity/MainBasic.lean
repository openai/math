module

public import OAI.MathematicalPhysics.NewtonianGravity.MainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Basic properties of the outcome and prescription events

Paper I §§1, 2, 27. Measurability, symmetries used to change volume or end.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity
open OAI.MathematicalPhysics.NewtonianGravity.One Set Filter Asymptotics
open scoped Topology ENNReal

section
variable {X : Type*} [MeasurableSpace X] {T : X → ℝ≥0∞} {f g : X → ℝ → ℝ}

private structure GoodPath (T : X → ℝ≥0∞) (f : X → ℝ → ℝ) : Prop where
  meas (t : ℝ) : Measurable (f · t)
  cont (x : X) : ∀ᶠ t in endFilter (T x), ContinuousAt (f x) t

namespace GoodPath

theorem measE (hf : GoodPath T f) (t : ℝ) : Measurable fun x => (f x t : EReal) :=
  continuous_coe_real_ereal.measurable.comp (hf.meas t)

theorem contE (hf : GoodPath T f) (x : X) :
    ∀ᶠ t in endFilter (T x), ContinuousAt (fun u => (f x u : EReal)) t :=
  (hf.cont x).mono fun _ ht => continuous_coe_real_ereal.continuousAt.comp ht

theorem div (hf : GoodPath T f) (hg : GoodPath T g)
    (hg' : ∀ x, ∀ᶠ t in endFilter (T x), 0 < g x t) :
    GoodPath T (fun x t => f x t / g x t) where
  meas t := (hf.meas t).div (hg.meas t)
  cont x :=
    ((hf.cont x).and ((hg.cont x).and (hg' x))).mono fun _ h =>
      h.1.div h.2.1 h.2.2.ne'

theorem meas_tends (hf : GoodPath T f) (hT : Measurable T) :
    MeasurableSet {x | ∃ c, 0 < c ∧ Tendsto (f x) (endFilter (T x)) (𝓝 c)} := by
  have hu := measurable_limsup_end hT hf.measE hf.contE
  have hl := measurable_liminf_end hT hf.measE hf.contE
  refine ((measurableSet_eq_fun hu hl).inter
    (measurableSet_Ioo (a := 0) (b := ⊤) |>.preimage hu)).congr ?_
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨he, hpos, hfin⟩
    have hc := EReal.coe_toReal hfin.ne (bot_le.trans_lt hpos).ne'
    refine ⟨_, EReal.coe_lt_coe_iff.mp (hpos.trans_eq hc.symm), EReal.tendsto_coe.mp ?_⟩
    rw [hc]
    exact tendsto_of_le_liminf_of_limsup_le he.le le_rfl
  · rintro ⟨c, hc, h⟩
    have ht := EReal.tendsto_coe.mpr h
    exact ⟨ht.limsup_eq.trans ht.liminf_eq.symm,
      (EReal.coe_lt_coe_iff.mpr hc).trans_eq ht.limsup_eq.symm,
      ht.limsup_eq.trans_lt (EReal.coe_lt_top _)⟩

theorem meas_isBigO (hf : GoodPath T f) (hg : GoodPath T g) (hT : Measurable T) :
    MeasurableSet {x | f x =O[endFilter (T x)] g x} := by
  have key (k : ℕ) : MeasurableSet {x | ∀ᶠ t in endFilter (T x), ‖f x t‖ ≤ k * ‖g x t‖} :=
    measurableSet_eventually_end hT (f := fun x t => (f x t, g x t))
      (fun t => (hf.meas t).prodMk (hg.meas t))
      (fun x => ((hf.cont x).and (hg.cont x)).mono fun _ h => h.1.prodMk h.2)
      (isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm))
  refine (MeasurableSet.iUnion key).congr (Set.ext fun x => ?_)
  rw [mem_iUnion, mem_ofPred_eq, isBigO_iff]
  refine ⟨fun ⟨k, hk⟩ => ⟨k, hk⟩, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c
  exact ⟨k, hc.mono fun _ ht =>
    ht.trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))⟩

theorem meas_isTheta (hf : GoodPath T f) (hg : GoodPath T g) (hT : Measurable T) :
    MeasurableSet {x | f x =Θ[endFilter (T x)] g x} :=
  (hf.meas_isBigO hg hT).inter (hg.meas_isBigO hf hT)

theorem le_exp {T : ℝ≥0∞} {s : ℝ → ℝ} {a b : ℝ}
    (hs : Tendsto s (endFilter T) atTop)
    (h : (fun t => Real.exp (a * s t)) =O[endFilter T] (fun t => Real.exp (b * s t))) :
    a ≤ b := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  refine not_lt.mp fun hab => ?_
  have ht := Real.tendsto_exp_atTop.comp (hs.const_mul_atTop (sub_pos.mpr hab))
  obtain ⟨t, ht, hc⟩ := ((ht.eventually (eventually_gt_atTop c)).and hc).exists
  rw [Function.comp_apply, sub_mul, Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at ht
  simp only [Real.norm_eq_abs, Real.abs_exp] at hc
  exact ht.not_ge hc

-- Borel projection using uniqueness of the exponent.
theorem meas_exp [StandardBorelSpace X] (hf : GoodPath T f) (hg : GoodPath T g)
    (hs : ∀ x, Tendsto (g x) (endFilter (T x)) atTop) (hT : Measurable T) :
    MeasurableSet {x | ∃ c, 0 < c ∧
      f x =Θ[endFilter (T x)] (fun t => Real.exp (c * g x t))} := by
  have h₁ : GoodPath (fun p : X × ℝ => T p.1) (fun p => f p.1) :=
    ⟨fun t => (hf.meas t).comp measurable_fst, fun p => hf.cont p.1⟩
  have h₂ : GoodPath (fun p : X × ℝ => T p.1)
      (fun p t => Real.exp (p.2 * g p.1 t)) :=
    ⟨fun t => (measurable_snd.mul ((hg.meas t).comp measurable_fst)).exp,
      fun p => (hg.cont p.1).mono fun _ ht => (continuousAt_const.mul ht).rexp⟩
  have h := (measurableSet_lt (measurable_const (a := 0)) measurable_snd).inter
    (h₁.meas_isTheta h₂ (hT.comp measurable_fst))
  refine (h.image_of_measurable_injOn measurable_fst ?_).congr (Set.ext fun x => ?_)
  · rintro ⟨x, a⟩ ⟨-, h⟩ ⟨_, b⟩ ⟨-, k⟩ (rfl : x = _)
    have hab := IsTheta.trans (IsTheta.symm h) k
    exact Prod.ext rfl ((le_exp (hs x) hab.1).antisymm (le_exp (hs x) hab.2))
  · exact ⟨by rintro ⟨⟨_, c⟩, h', rfl⟩; exact ⟨c, h'⟩, fun ⟨c, hc⟩ => ⟨(x, c), hc, rfl⟩⟩

theorem tends_posLog {l : Filter ℝ} {f g : ℝ → ℝ} (hg : ∀ᶠ x in l, 0 < g x)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => Real.posLog (f x) / g x) l (𝓝 c) ↔
      Tendsto (fun x => Real.log (f x) / g x) l (𝓝 c) := by
  constructor
  · intro h
    refine h.congr' ((hg.and (h.eventually (lt_mem_nhds hc))).mono ?_)
    rintro x ⟨hg, hx⟩
    have hp := (div_pos_iff_of_pos_right hg).mp hx
    exact congrArg (· / g x) (max_eq_right (lt_max_iff.mp hp |>.resolve_left (lt_irrefl _)).le)
  · intro h
    refine h.congr' ((hg.and (h.eventually (lt_mem_nhds hc))).mono ?_)
    rintro x ⟨hg, hx⟩
    exact congrArg (· / g x) (max_eq_right ((div_pos_iff_of_pos_right hg).mp hx).le).symm

theorem meas_rate [StandardBorelSpace X] (law : Law)
    (hf : GoodPath T f) (hl : GoodPath T (fun x t => Real.log (f x t)))
    (hg : GoodPath T g) (hs : ∀ x, Tendsto (g x) (endFilter (T x)) atTop)
    (hT : Measurable T) :
    MeasurableSet {x | law.Rate (f x) (g x) (endFilter (T x))} := by
  have hp x := (hs x).eventually (eventually_gt_atTop 0)
  have pow (a : ℝ) : GoodPath T (fun x t => g x t ^ a) :=
    ⟨fun t => (hg.meas t).pow_const a, fun x => ((hg.cont x).and (hp x)).mono
      fun _ h => h.1.rpow_const (.inl h.2.ne')⟩
  cases law with
  | finite a b => exact .imp (.const _) (hf.meas_isTheta (pow a) hT)
  | unbounded => exact MeasurableSet.univ
  | stretched a =>
    exact (hl.div (pow a) (fun x => (hp x).mono fun _ h => Real.rpow_pos_of_pos h _)).meas_tends hT
  | exp => exact hf.meas_exp hg hs hT
  | doubleExp =>
    -- The second log need not be continuous. Replace by positive part.
    have h : GoodPath T (fun x t => Real.posLog (Real.log (f x t))) :=
      ⟨fun t => Real.continuous_posLog.measurable.comp (hl.meas t),
        fun x => (hl.cont x).mono fun _ ht => Real.continuous_posLog.continuousAt.comp ht⟩
    exact ((h.div hg hp).meas_tends hT).congr (Set.ext fun x =>
      exists_congr fun _ => and_congr_right fun hc => tends_posLog (hp x) hc)

end GoodPath
end

variable {ι : Type} [Fintype ι] {d : ℕ} (m : Mass ι) (s : Side) (z : Phase ι d)

namespace Mass

private theorem good_scale : GoodPath ((m.vf d).life s) (m.endScale s) where
  meas t :=
    let h := (m.vf d).measurable_life s
    Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const
      (h.ennreal_toReal.sub_const t).inv
  cont z := by
    unfold endFilter endScale
    split
    · exact .of_forall fun _ => continuousAt_id
    · exact eventually_mem_nhdsWithin.mono fun _ ht =>
        (continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr (mem_Iio.mp ht).ne')

private theorem good_path {f : Config ι d → ℝ} (hf : Measurable f)
    (hc : ∀ q ∈ regularConfig, ContinuousAt f q) :
    GoodPath ((m.vf d).life s) (fun z t => f ((m.vf d).flow (s.time t) z).1) where
  meas _ :=
    hf.comp ((m.vf d).measurable_flow_const _).fst
  cont z := by
    by_cases hz : z ∈ (m.vf d).dom
    · exact ((m.vf d).eventually_time_mem_times s hz).mono fun _ ht =>
        (hc _ ((m.vf d).flow_mem ht.2)).comp
          (f := fun t => ((m.vf d).flow (s.time t) z).1)
          (((m.vf d).hasDerivAt_flow ht.2).continuousAt.comp s.continuous_time.continuousAt).fst
    · have e t : (m.vf d).flow t z = z :=
        (m.vf d).flow_of_notMem fun ht => hz ((m.vf d).mem_dom ht)
      simp only [e]
      exact .of_forall fun _ => continuousAt_const

private theorem good_diam : GoodPath ((m.vf d).life s) (m.endDiam s) :=
  good_path m s continuous_diameter.measurable (fun _ _ => continuous_diameter.continuousAt)

private theorem good_logDiam :
    GoodPath ((m.vf d).life s) (fun z t => Real.log (m.endDiam s z t)) := by
  refine good_path m s continuous_diameter.measurable.log fun q hq => ?_
  rcases subsingleton_or_nontrivial ι with _ | _
  · have h (q : Config ι d) : diameter q = 0 := Metric.diam_subsingleton (subsingleton_range q)
    simp only [h]
    exact continuousAt_const
  · exact continuous_diameter.continuousAt.log (diameter_pos hq).ne'

private theorem good_power : GoodPath ((m.vf d).life s) (m.power s) :=
  let h := good_scale (d := d) m s
  have hp (z : Phase ι d) := (m.endScale_tendsto s z).eventually (eventually_gt_atTop 1)
  (good_logDiam m s).div (g := fun z t => Real.log (m.endScale s z t))
    ⟨fun t => (h.meas t).log, fun z =>
      ((h.cont z).and (hp z)).mono fun _ hh => hh.1.log (zero_lt_one.trans hh.2).ne'⟩
    (fun z => (hp z).mono fun _ => Real.log_pos)

private theorem cluster_tail {T : ℝ≥0∞} {f : ℝ → EReal}
    (hf : ∀ᶠ t in endFilter T, ContinuousAt f t) :
    {x | MapClusterPt x (endFilter T) f} = Icc (liminf f (endFilter T)) (limsup f (endFilter T)) := by
  have : (endFilter T).NeBot := by unfold endFilter; split <;> infer_instance
  have shrink : ∀ A ∈ endFilter T, ∃ I ∈ endFilter T, I ⊆ A ∧ IsPreconnected I := by
    unfold endFilter
    split
    · intro A h
      obtain ⟨a, ha⟩ := mem_atTop_sets.mp h
      exact ⟨_, Ici_mem_atTop a, ha, isPreconnected_Ici⟩
    · intro A h
      obtain ⟨a, ha, ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
      exact ⟨_, Ioo_mem_nhdsLT ha, ha', isPreconnected_Ioo⟩
  ext x
  rw [mem_ofPred]
  refine ⟨fun hx => ⟨hx.liminf_le, hx.le_limsup⟩, fun hx => ?_⟩
  refine clusterPt_iff_forall_mem_closure.mpr fun s hs => ?_
  obtain ⟨I, hI, hsub, hc⟩ := shrink _ (inter_mem (mem_map.mp hs) hf)
  have hp := (hc.image f fun t ht => (hsub ht).2.continuousWithinAt).closure.ordConnected
  have hm {w} (hw : MapClusterPt w (endFilter T) f) : w ∈ closure (f '' I) :=
    clusterPt_iff_forall_mem_closure.mp hw _ (image_mem_map hI)
  exact closure_mono (image_subset_iff.mpr fun _ ht => (hsub ht).1)
    (hp.out (hm MapClusterPt.liminf) (hm MapClusterPt.limsup) hx)

public theorem power_cluster :
    {x | MapClusterPt x ((m.vf d).endFilter s z) (fun t => (m.power s z t : EReal))} =
      Icc (m.lowerPower s z) (m.upperPower s z) :=
  cluster_tail (((good_power m s).cont z).mono fun _ h =>
    continuous_coe_real_ereal.continuousAt.comp h)

end Mass

public section

open Topology in
private theorem sumBorel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] :
    BorelSpace (X ⊕ Y) := by
  refine ⟨MeasurableSpace.ext fun s => ?_⟩
  rw [measurableSet_sum_iff]
  let : MeasurableSpace (X ⊕ Y) := borel _
  have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hl := (IsOpenEmbedding.inl (X := X) (Y := Y)).measurableEmbedding
  have hr := (IsOpenEmbedding.inr (X := X) (Y := Y)).measurableEmbedding
  constructor
  · rintro ⟨h, h'⟩
    rw [← image_preimage_inl_union_image_preimage_inr s]
    exact (hl.measurableSet_image.mpr h).union (hr.measurableSet_image.mpr h')
  · exact fun h => ⟨hl.measurable h, hr.measurable h⟩

theorem One.Outcome.borelSpace : BorelSpace Outcome :=
  haveI : BorelSpace (Powers ⊕ Lifetime × Powers) := sumBorel
  sumBorel

namespace Mass

/-! ### All statistics are measurable. -/

theorem measurable_lowerPower : Measurable (m.lowerPower (d := d) s) :=
  let h := good_power (d := d) m s
  measurable_liminf_end ((m.vf d).measurable_life s) h.measE h.contE

theorem measurable_upperPower : Measurable (m.upperPower (d := d) s) :=
  let h := good_power (d := d) m s
  measurable_limsup_end ((m.vf d).measurable_life s) h.measE h.contE

theorem measurable_lifeParam : Measurable (m.lifeParam (d := d) s) := by
  have h := ((m.vf d).measurable_life s).ennreal_toReal
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_comp_iff.mp
  simp only [Function.comp_def, lifeParam, apply_dite Subtype.val, dite_eq_ite]
  exact .ite (measurableSet_lt measurable_const h) h measurable_const

theorem measurable_outcome : Measurable (m.outcome (d := d) s) := by
  classical
  have h := (m.measurable_lowerPower (d := d) s).prodMk (m.measurable_upperPower s)
  exact .ite (m.measurableSet_super s) (measurable_inr.comp (measurable_inl.comp h))
    (.ite (m.measurableSet_explosive s)
      (measurable_inr.comp (measurable_inr.comp ((m.measurable_lifeParam s).prodMk h)))
      measurable_const)

theorem measurable_outcomePair : Measurable (m.outcomePair (d := d)) :=
  (m.measurable_outcome _).prodMk (m.measurable_outcome _)

theorem measurableSet_classified : MeasurableSet {z : Phase ι d | m.Classified s z} :=
  (m.measurableSet_normal s).union ((m.measurableSet_super s).union (m.measurableSet_explosive s))

end Mass

namespace One

theorem Law.measurableSet_holds (l : Law) :
    MeasurableSet {z : Phase ι d | l.Holds m s z} :=
  (measurableSet_eq_fun (m.measurable_lowerPower s) measurable_const).inter
    ((measurableSet_eq_fun (m.measurable_upperPower s) measurable_const).inter
      (GoodPath.meas_rate l (Mass.good_diam m s) (Mass.good_logDiam m s)
        (Mass.good_scale m s) (m.endScale_tendsto s) ((m.vf d).measurable_life s)))

theorem Prescription.Valid.measurableSet_holds {p : Prescription} {n : ℕ} (hp : p.Valid n d) :
    MeasurableSet {z : Phase ι d | p.Holds m s z} := by
  cases p with
  | normal => exact m.measurableSet_normal s
  | super l => exact (m.measurableSet_super s).inter (l.measurableSet_holds m s)
  | explosive l _ =>
    exact (m.measurableSet_explosive s).inter ((l.measurableSet_holds m s).inter
      (hp.2.2.1.preimage ((m.vf d).measurable_life s).ennreal_toReal))

end One

/-! ### Outcome on classified ends -/

section
variable {m s z}
namespace Mass

theorem Normal.outcome (h : m.Normal s z) : m.outcome s z = .normal := by
  rw [Mass.outcome, ite_eq_right h.not_super, ite_eq_right (fun h' => h'.2.1 h.2.1)]

theorem Super.outcome (h : m.Super s z) :
    m.outcome s z = .super (m.lowerPower s z, m.upperPower s z) :=
  ite_eq_left h

theorem Explosive.outcome (h : m.Explosive s z) :
    m.outcome s z = .explosive (m.lifeParam s z) (m.lowerPower s z, m.upperPower s z) := by
  rw [Mass.outcome, ite_eq_right (fun h' => h.2.1 h'.2.1), ite_eq_left h]

theorem Explosive.coe_lifeParam (h : m.Explosive s z) :
    (m.lifeParam s z : ℝ) = ((m.vf d).life s z).toReal := by
  rw [lifeParam, dite_eq_left (ENNReal.toReal_pos ((m.vf d).life_pos s h.1).ne' h.2.1)]

end Mass

theorem One.Prescription.Holds.outcome_mem {p : Prescription} (h : p.Holds m s z) :
    m.outcome s z ∈ p.outcomes := by
  cases p with
  | normal => exact Mass.Normal.outcome h
  | super l =>
    rw [h.1.outcome, h.2.1, h.2.2.1]
    exact rfl
  | explosive l w =>
    rw [h.1.outcome, h.2.1.1, h.2.1.2.1]
    exact ⟨_, h.1.coe_lifeParam.symm ▸ h.2.2, rfl⟩

end

/-! ### Invariance -/

namespace Mass

/-- Same statistics and diameter profile. -/
structure SameEnd (s : Side) (z : Phase ι d) (s' : Side) (z' : Phase ι d) : Prop where
  life : (m.vf d).life s z = (m.vf d).life s' z'
  endDiam : m.endDiam s z = m.endDiam s' z'
  normal : m.Normal s z ↔ m.Normal s' z'
  super : m.Super s z ↔ m.Super s' z'
  explosive : m.Explosive s z ↔ m.Explosive s' z'

namespace SameEnd

variable {m s z} {s' : Side} {z' : Phase ι d} (h : m.SameEnd s z s' z')
include h

theorem endScale : m.endScale s z = m.endScale s' z' := by
  funext t
  simp only [Mass.endScale, h.life]

theorem power : m.power s z = m.power s' z' := by
  funext t
  simp only [Mass.power, h.endDiam, h.endScale]

theorem lowerPower : m.lowerPower s z = m.lowerPower s' z' := by
  simp only [Mass.lowerPower, h.power, VF.endFilter, h.life]

theorem upperPower : m.upperPower s z = m.upperPower s' z' := by
  simp only [Mass.upperPower, h.power, VF.endFilter, h.life]

theorem classified : m.Classified s z ↔ m.Classified s' z' :=
  or_congr h.normal (or_congr h.super h.explosive)

theorem outcome : m.outcome s z = m.outcome s' z' := by
  classical
  simp only [Mass.outcome, h.super, h.explosive, h.lowerPower, h.upperPower, lifeParam, h.life]

theorem holds (p : Prescription) : p.Holds m s z ↔ p.Holds m s' z' := by
  have hh (l : Law) : l.Holds m s z ↔ l.Holds m s' z' := by
    simp only [Law.Holds, h.lowerPower, h.upperPower, h.endDiam, h.endScale, VF.endFilter, h.life]
  cases p <;>
    simp only [Prescription.Holds, h.normal, h.super, h.explosive, hh, h.life]

end SameEnd

theorem sameEnd_galilean (w : V d × V d) : m.SameEnd s (galilean w z) s z where
  life := m.life_galilean s w z
  endDiam := by
    funext t
    unfold endDiam
    by_cases ht : s.time t ∈ (m.vf d).times z
    · rw [m.flow_galilean w ht, galilean_fst, diameter_add_constConfig]
    · have ht' : s.time t ∉ (m.vf d).times (galilean w z) := by
        rwa [m.times_galilean]
      rw [(m.vf d).flow_of_notMem ht', (m.vf d).flow_of_notMem ht, galilean_fst,
        diameter_add_constConfig]
  normal := m.normal_galilean s w z
  super := m.super_galilean s w z
  explosive := m.explosive_galilean s w z

theorem sameEnd_reversePhase : m.SameEnd s (reversePhase z) s.flip z where
  life := m.life_reversePhase s z
  endDiam := by
    funext t
    simp only [endDiam, m.flow_reversePhase, reversePhase_fst, Side.time_flip]
  normal := m.normal_reversePhase s z
  super := m.super_reversePhase s z
  explosive := m.explosive_reversePhase s z

end Mass

end

end OAI.MathematicalPhysics.NewtonianGravity
