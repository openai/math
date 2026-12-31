module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProcessorSpec
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers

/-!
# Measured permutations: Borel supplement

In T(ii) we work with sections at fixed energy. Actually the Borel statements
hold **also** jointly in energy.

Here we derive that bonus from the specification, mainly by
equivariance under similarities. Roughly, to get Borel locally,
rescale from evaluating at (e,x) to evaluating in *fixed* energy
(provided e ≠ 0). For this it suffices to work on domains with fibers open
or suitable relative versions, so rescaling to fixed energy works locally.
This argument applies to the success indicator too, on the cylinder.
Then verify joint Borel domains directly (the cylinder uses
fiberwise open thickenings of jointly closed regions).
See `Setup.jointBorel` (applies directly to the conclusion `digital`
of the encounter theorem or the analogous guarantee on each prefix).
Still working at fixed masses.
-/

noncomputable section
open Set Function Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Digital

variable {D : Dim}

@[expose] public section

/-- Set with fibers `s e`. -/
def joint {X : Type*} (s : ℝ → Set X) : Set (ℝ × X) :=
  {x | x.2 ∈ s x.1}

def JointMeasurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : ℝ → Set X) (f : ℝ → X → Y) : Prop :=
  Measurable ((joint s).domRestrict (uncurry f))

structure JointBorel (q : Goal D) (p : Processor D) (F : ℝ → D.Box → D.Box) : Prop where
  pad : MeasurableSet (joint q.pad)
  cylinder : MeasurableSet (joint q.cylinder)
  buffer : MeasurableSet (joint q.buffer)
  bus : JointMeasurable q.pad q.bus
  cell : JointMeasurable q.buffer (p.cell q.grid)
  ordinary : JointMeasurable q.buffer (p.ordinary q.grid)
  success : MeasurableSet (joint p.success)
  action : JointMeasurable p.success (p.actionOf q.grid F)
  domain : MeasurableSet (joint (p.domain q.grid))
  passage : JointMeasurable (p.domain q.grid) F

end

/-! ## Borel maps from Borel fibers -/

lemma measurable_local {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (h : ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ Measurable (s.domRestrict f)) :
    Measurable f := by
  choose s ho hx hf using h
  obtain ⟨I, hI, hU⟩ := TopologicalSpace.isOpen_iUnion_countable s ho
  rw [show (⋃ x, s x) = univ from eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hx x⟩] at hU
  intro t ht
  rw [← inter_univ (f ⁻¹' t), ← hU, inter_iUnion₂]
  refine MeasurableSet.biUnion hI fun i _ => ?_
  have h' : MeasurableSet ((Subtype.val : s i → X) ⁻¹' f ⁻¹' t) := hf i ht
  have := (ho i).measurableSet.subtype_image h'
  rwa [image_preimage_eq_inter_range, Subtype.range_coe] at this

/-- Rescaling, with parameter logarithmic change in energy. -/
structure Rescale (X : Type*) [MeasurableSpace X] where
  act : ℝ → X → X
  zero x : act 0 x = x
  neg t x : act (-t) (act t x) = x
  meas : Measurable (uncurry act)

def Rescale.trivial (X : Type*) [MeasurableSpace X] : Rescale X where
  act _ := id
  zero _ := rfl
  neg _ _ := rfl
  meas := measurable_snd

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X]

/-- The property we need of the domains. E.g., fibers open and
action continuous. Also allows fibers that are open relative to some
common invariant set. -/
def Absorbs (R : Rescale X) (s : ℝ → Set X) : Prop :=
  ∀ e x, x ∈ s e → ∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ e', p.2 ∈ s e' → R.act p.1 p.2 ∈ s e

lemma absorbs_open {R : Rescale X} (h : Continuous (uncurry R.act)) {s : ℝ → Set X}
    (hs : ∀ e, IsOpen (s e)) : Absorbs R s := by
  intro e x hx
  have : uncurry R.act (0, x) ∈ s e := by simpa only [uncurry_apply_pair, R.zero]
  exact (h.continuousAt.eventually ((hs e).eventually_mem this)).mono fun p hp _ _ => hp

/-- On the nonzero energy part, locally relate any (energy,input) to a point in
a fixed fiber. -/
lemma joint_measurable [SecondCountableTopology X] [BorelSpace X] (R : Rescale X)
    (T : Rescale Y) {s : ℝ → Set X} {f : ℝ → X → Y}
    (hs : Absorbs R s) (hf : ∀ e, Measurable ((s e).domRestrict (f e)))
    (equiv : ∀ t e x, x ∈ s e → R.act t x ∈ s (Real.exp t * e) →
      f (Real.exp t * e) (R.act t x) = T.act t (f e x)) :
    JointMeasurable s f := by
  let Z : Set (joint s) := {p | p.val.1 = 0}
  have hm : MeasurableSet Z := (measurableSet_singleton _).preimage measurable_subtype_coe.fst
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let A (p : Z) : s 0 := ⟨p.1.1.2, by rw [← show p.1.1.1 = 0 from p.2]; exact p.1.2⟩
    have : Z.domRestrict ((joint s).domRestrict (uncurry f)) = (s 0).domRestrict (f 0) ∘ A := by
      ext p
      change f p.1.1.1 _ = f 0 _
      rw [show p.1.1.1 = 0 from p.2]
    rw [this]
    exact (hf 0).comp (measurable_subtype_coe.comp measurable_subtype_coe).snd.subtype_mk
  -- The nonzero energy part
  let E (p : ↑(Zᶜ)) := p.1.1.1
  let x (p : ↑(Zᶜ)) := p.1.1.2
  have EC : Continuous E := (continuous_subtype_val.comp continuous_subtype_val).fst
  have xC : Continuous x := (continuous_subtype_val.comp continuous_subtype_val).snd
  have hn (p) : E p ≠ 0 := p.2
  have hx (p) : x p ∈ s (E p) := p.1.2
  apply measurable_local
  intro q
  -- Locally, rescale to the fixed energy E q.
  let t (p) := Real.log (E q / E p)
  have hratio : Continuous (fun p => E q / E p) := continuous_const.div EC hn
  have tc : Continuous t := hratio.log fun p => div_ne_zero (hn q) (hn p)
  have hloc : ∀ᶠ p in 𝓝 q, Real.exp (t p) * E p = E q ∧
      R.act (t p) (x p) ∈ s (E q) := by
    have tr : Tendsto (fun p => (t p, x p)) (𝓝 q) (𝓝 (0, x q)) := by
      have tq : t q = 0 := by unfold t; rw [div_self (hn q), Real.log_one]
      rw [← tq]
      exact (tc.prodMk xC).continuousAt
    have hpos : ∀ᶠ p in 𝓝 q, 0 < E q / E p :=
      hratio.continuousAt.eventually (lt_mem_nhds (by simp only [div_self (hn q), zero_lt_one]))
    filter_upwards [tr.eventually (hs _ _ (hx q)), hpos] with p hp h
    exact ⟨(by unfold t; rw [Real.exp_log h, div_mul_cancel₀ _ (hn p)]), hp _ (hx p)⟩
  obtain ⟨U, hU, hUo, hq⟩ := mem_nhds_iff.mp hloc
  refine ⟨U, hUo, hq, ?_⟩
  let A (p : U) : s (E q) := ⟨R.act (t p) (x p), (hU p.2).2⟩
  -- Evaluate via rescaling both the input and the output.
  change Measurable (fun p : U => f (E p) (x p))
  have eq (p : U) : f (E p) (x p) = T.act (-t p) (f (E q) (A p)) := by
    change _ = T.act _ (f _ (R.act _ _))
    rw [← (hU p.2).1, equiv _ _ _ (hx p), T.neg]
    rw [(hU p.2).1]; exact (hU p.2).2
  rw [funext eq]
  have mA : Measurable A :=
    (R.meas.comp ((tc.prodMk xC).measurable.comp measurable_subtype_coe)).subtype_mk
  exact T.meas.comp ((tc.measurable.neg.comp measurable_subtype_coe).prodMk ((hf _).comp mA))

end

/-! ## Rescaling by similarity -/

section
variable (D)
open Real

def sim (t : ℝ) : D.Symmetry :=
  D.diagonal (exp (-(t / 4))) (exp_pos _) _ (Spinor.dot_one D.hd)

lemma sim_action (t) : (sim D t).action = exp (-(t / 2)) := by
  change exp (-(t / 4)) ^ 2 = _
  rw [sq, ← exp_add]
  congr 1
  ring

lemma sim_length (t) : (sim D t).length = exp (-t) := by
  rw [Dim.Symmetry.length, sim_action, sq, ← exp_add]
  congr 1
  ring

lemma sim_energy (t) : (sim D t).energy = exp t := by
  rw [Dim.Symmetry.energy, sim_length, exp_neg, inv_inv]

lemma sim_base (t) (x : D.Base) :
    (sim D t).base x = (Y.scale (exp (-t)) (exp (t / 2)) x.1, exp (-(t / 4)) • x.2) := by
  change (Y.scale _ _ (Y.act (Spinor.one D.d).frame x.1),
    (sim D t).factor • Spinor.mul (Spinor.one D.d) x.2) = _
  rw [Spinor.frame_one D.hd, Y.act_one, Spinor.one_mul D.hd, sim_length,
    Dim.Symmetry.speed, sim_action, exp_neg (t / 2), inv_inv]
  rfl

lemma base_cont : Continuous (fun p : ℝ × D.Base => (sim D p.1).base p.2) := by
  simp only [sim_base]
  refine (continuous_pi ?_).prodMk
    ((continuous_fst.div_const _).neg.rexp.smul continuous_snd.snd)
  intro i
  have h : Continuous (fun p : ℝ × D.Base => p.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  exact (continuous_fst.neg.rexp.smul h.fst).prodMk
    ((continuous_fst.div_const _).rexp.smul h.snd)

def base : Rescale D.Base where
  act t := (sim D t).base
  zero x := by simp only [sim_base, neg_zero, zero_div, exp_zero, Y.scale_same, one_smul,
    Prod.mk.eta]
  neg t x := by
    simp only [sim_base, Y.scale_scale, smul_smul, ← exp_add, neg_div]
    simp only [neg_add_cancel, exp_zero, Y.scale_same, one_smul, Prod.mk.eta]
  meas := (base_cont D).measurable

lemma box_cont : Continuous (fun p : ℝ × D.Box => (sim D p.1).vbox p.2) :=
  ((base_cont D).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd

def box : Rescale D.Box where
  act t := (sim D t).vbox
  zero x := Prod.ext ((base D).zero x.1) rfl
  neg t x := Prod.ext ((base D).neg t x.1) rfl
  meas := (box_cont D).measurable

lemma absorbs_prod {s : ℝ → Set D.Base} (hs : ∀ e, IsOpen (s e)) (t : Set D.Z) :
    Absorbs (box D) (fun e => s e ×ˢ t) := by
  intro e x hx
  have hc : Tendsto (fun p : ℝ × D.Box => (p.1, p.2.1)) (𝓝 (0, x)) (𝓝 (0, x.1)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hb := absorbs_open (R := base D) (base_cont D) hs e x.1 hx.1
  filter_upwards [hc.eventually hb] with p hp
  exact fun e' hy => ⟨hp _ hy.1, hy.2⟩

end

/-! ## Application to measured permutations -/

section
variable {q : Goal D} {p : Processor D}

lemma meas_change {f f'} (h : Change q f f') : JointMeasurable q.buffer f := by
  refine joint_measurable (box D) (box D)
    (absorbs_prod _ (fun _ => Metric.isOpen_thickening) _) ?_ ?_
  · exact fun e => (h.carries e none).embedding.measurable
  · intro t e x hx
    rw [← sim_energy D]
    exact h.equivariant (sim D t) rfl e x hx

lemma transfer {X : Type*} [MeasurableSpace X] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet ((Subtype.val : s → X) ⁻¹' t)) (h : t ⊆ s) :
    MeasurableSet t := by
  have := hs.subtype_image ht
  rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left h] at this

variable {c : Rev.Circuit} {tgt : Checkpoint} {F : ℝ → D.Box → D.Box} (h : Motion q p c tgt F)
include h

lemma meas_success (hc : MeasurableSet (joint q.cylinder)) :
    MeasurableSet (joint p.success) := by
  have m : JointMeasurable q.cylinder (fun e x => x ∈ p.success e) := by
    refine joint_measurable (box D) (Rescale.trivial _)
      (absorbs_prod _ (fun _ => Metric.isOpen_thickening) _) ?_ ?_
    · exact fun e => (measurableSet_setOfPred.mp (h.success_open e).measurableSet).comp
        measurable_subtype_coe
    · have hforward t e x (hx : x ∈ p.success e) :
          (box D).act t x ∈ q.cylinder (Real.exp t * e) →
          (box D).act t x ∈ p.success (Real.exp t * e) := by
        rw [← sim_energy D]
        exact h.success_equivariant (sim D t) rfl e x hx
      intro t e x hx hy
      refine propext ⟨fun hs => ?_, fun hs => hforward _ _ _ hs hy⟩
      have := hforward (-t) _ _ hs
      rw [Rescale.neg, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne'] at this
      exact this hx
  exact transfer hc (measurableSet_setOfPred.mpr m) (fun _ hs => h.success_in _ hs)

lemma meas_domain (hb : MeasurableSet (joint q.buffer)) (hs : MeasurableSet (joint p.success)) :
    MeasurableSet (joint (p.domain q.grid)) := by
  let f (x : joint q.buffer) := (x.val.1, p.cell q.grid x.val.1 x.val.2)
  have mf : Measurable f := measurable_subtype_coe.fst.prodMk (meas_change h.cell)
  have eq : Subtype.val ⁻¹' joint (p.domain q.grid) = f ⁻¹' (joint p.success) := by
    ext x
    change x.val.2 ∈ p.domain q.grid x.val.1 ↔ p.cell q.grid x.val.1 x.val.2 ∈ p.success x.val.1
    refine ⟨?_, fun hx => ⟨_, hx, h.cell.inverse _ x.prop⟩⟩
    rintro ⟨y, hy, e⟩
    rw [← e, h.ordinary.inverse _ (q.cylinder_subset _ (h.success_in _ hy))]
    exact hy
  refine transfer hb ?_ (fun _ hs => h.domain_subset _ hs)
  rw [eq]
  exact hs.preimage mf

omit h in
lemma meas_thickening (hc : IsClosed (joint q.region)) (r : ℝ) :
    MeasurableSet (joint fun e => Metric.thickening r (q.region e)) := by
  let s : Set ((ℝ × D.Base) × D.Base) :=
    {p | dist p.1.2 p.2 < r} ∩ (fun p => (p.1.1, p.2)) ⁻¹' joint q.region
  have hs : IsLocallyClosed s :=
    ⟨_, _, isOpen_lt (continuous_fst.snd.dist continuous_snd) continuous_const,
      hc.preimage (continuous_fst.fst.prodMk continuous_snd), rfl⟩
  let := FiniteDimensional.proper_real D.Base
  have := hs.locallyCompactSpace
  have : IsSigmaCompact s := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have eq : (joint fun e => Metric.thickening r (q.region e)) = Prod.fst '' s := by
    ext p
    refine Metric.mem_thickening_iff.trans ⟨?_, ?_⟩
    · rintro ⟨y, hy, hd⟩
      exact ⟨(p, y), ⟨hd, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hd, hy⟩, rfl⟩
      exact ⟨_, hy, hd⟩
  obtain ⟨K, hK, he⟩ := this.image continuous_fst
  rw [eq, ← he]
  exact .iUnion (fun i => (hK i).measurableSet)

omit h in
lemma meas_prod {s : ℝ → Set D.Base} {t : Set D.Z} (hs : MeasurableSet (joint s))
    (ht : MeasurableSet t) : MeasurableSet (joint fun e => s e ×ˢ t) :=
  (hs.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    (ht.preimage measurable_snd.snd)

public theorem Motion.jointBorel (hc : IsClosed (joint q.region)) : JointBorel q p F := by
  have hp : MeasurableSet (joint q.pad) := meas_thickening hc _
  have hb := meas_prod hp q.grid.measurableSet_box
  have hcyl : MeasurableSet (joint q.cylinder) :=
    meas_prod (meas_thickening hc _) q.grid.measurableSet_box
  have hs := meas_success h hcyl
  refine ⟨hp, hcyl, hb, ?_, meas_change h.cell, meas_change h.ordinary, hs, ?_,
    meas_domain h hb hs, ?_⟩
  · refine joint_measurable (base D) (Rescale.trivial _)
      (absorbs_open (base_cont D) (fun _ => Metric.isOpen_thickening)) h.measurable_bus ?_
    intro t e x hx
    rw [← sim_energy D]
    exact h.bus_invariant (sim D t) rfl e x hx
  · refine joint_measurable (box D) (box D) (absorbs_open (box_cont D) h.success_open)
      (fun e => (h.action_carries e none).embedding.measurable) ?_
    intro t e x hx
    rw [← sim_energy D]
    exact fun hy => h.action_equivariant (sim D t) rfl e hx (h.success_in _ hy)
  · refine joint_measurable (box D) (box D) (absorbs_open (box_cont D) h.domain_open)
      (fun e => (h.passage_carries e none).embedding.measurable) ?_
    intro t e x hx
    rw [← sim_energy D]
    exact h.equivariant (sim D t) rfl e x hx

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.Digital

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Setup
open Dim Digital

/-! ## The regions in the encounter theorem -/

variable {D : Dim}

variable {S : Setup D} {k : Knobs} {j : ℝ} {K : D.Env} {C : ℝ} {w : D.Weights} {n : ℕ}

public theorem isClosed_joint_region (hK : Bounded S.idx K) :
    IsClosed (joint (S.region k j K C w n)) := by
  let P (x : ℝ × D.Base) := (D.physical n w x.1, x.2)
  have pc : Continuous P :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  apply isClosed_of_closure_subset
  intro x hx
  have h := mem_closure_iff_frequently.mp hx
  have hxK : P x ∈ K :=
    hK.compact.isClosed.mem_of_frequently_of_tendsto (h.mono fun _ hy => hy.1.mem) pc.continuousAt
  have g := hK.good _ hxK
  have hf : ContinuousAt (fun y : ℝ × D.Base => S.cf w n y.1 y.2) x :=
    g.ncAt_cf.1.continuousAt.comp (f := P) (x := x) pc.continuousAt
  obtain ⟨_, hy⟩ := h.exists
  refine ⟨⟨hxK, hy.1.mass, ?_⟩, Prony.Scene.geometry_of_freq hf.snd g.good_cf.nz
    (h.mono fun _ hz => hz.2)⟩
  exact le_of_tendsto_of_tendsto_of_frequently (hf.fst.fst.dist (continuousAt_const (y := j)))
    tendsto_const_nhds (h.mono fun _ hz => hz.1.spin)

/-- Joint Borel properties in T(ii). -/
public theorem jointBorel (hK : Bounded S.idx K) {V : Virtual D}
    {ch : ℕ → Setting D → D.Charts} {bus : BusFn D} {s : Setting D} {p : Processor D}
    {c tgt F} (h : Motion (S.goal k j V ch bus K C w n s) p c tgt F) :
    JointBorel (S.goal k j V ch bus K C w n s) p F :=
  h.jointBorel (isClosed_joint_region hK)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Setup
