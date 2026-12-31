module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PlateFacts
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RetargetLaw.SolvingJetTargetingProblem
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Jet solver: loading the graph, targeting, and the reference solution

The final wiring steps here:
* `solveStep`: construct solver. We can render engine data from feed
  and palette inputs by tuning; use the rectification result to see
  this hits the expected jet, up to a small rigid error. Retarget
  to convert requested jets into palette inputs for an exact hit.
* `reference`: solver initializes the direct unmasked reference,
  on the nominal request.
* `applyTransfer`: apply rectification result also to the reference,
  once given exact pressure match.

See `Aim` and `Delivery` for the contracts.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField ElasticDrive
open scoped FastPack

/-! ## Preparing graph data from the engine solutions -/

section

open Packet BoreBounds

variable [Scale]

variable [ElasticDrive.Elastic] [DirectMap] {s : State} {μ : Bool} {w : Width}

/-- Graph data for rectification. -/
def load [Capacity] (b : Partner trios) (s : State) : Graph :=
  ⟨b, s.Pk, s.iY, s.iF⟩

/-- Plate signal agrees with thickness after integration (sign
reversed upon passing to displacement). -/
lemma plate_integrated [CoreLaw] (hs : s.Core μ w) (i : Label) (hi : i.isD) :
    ‖s.N i - s.gr i‖ ≤ ‖A‖ * Real.exp (-0.145) := by
  have h (b : Bank) :
      ‖intY .core ((s.rows b).n - (if b = .core then liftY s.gr else 0)) i‖ ≤
        ‖A‖ * Real.exp (-0.145) := by
    rw [← Pack.part_pos _ _ hi, ← (vert_intY _).part]
    refine (Pack.norm_apply_le ..).trans ((norm_intY ..).trans ?_)
    rw [show Block.core.len = 1 by rfl, norm_one, one_mul]
    exact CoreLaw.n_plate hs b
  rw [State.N, Pack.add_apply, add_sub_right_comm]
  refine um_add ?_ ?_
  · have hb := h .core
    rw [ite_eq_left rfl, map_sub, intY_lift_one .core rfl] at hb
    exact hb
  · have hb := h .spin
    rw [ite_eq_right (by decide), sub_zero] at hb
    exact hb

lemma kinematic [Vacuum] [ElasticLaw] [BoreLaw] [BoreAfter]
    (hs : s.Core μ w) (i : Label) (hi : ¬i.low) :
    ‖(red s.iF - dt s.diY) i‖ ≤ Real.exp (-1) := by
  have h : ‖(red s.iF - cv s.diY) i‖ ≤ Real.exp (-20) := by
    rw [← cv_iY]
    exact BoreAfter.kin_high hs i hi
  rw [← sub_add_sub_cancel (red s.iF) (cv s.diY), Pack.add_apply]
  refine um_add (h.trans (by tfast)) ?_
  rw [cv, add_sub_cancel_left]
  have hb := hs.trial.bore.edge.diY.bound.norm_const
  have hd : ‖dz s.diY‖ ≤ ‖K‖ * BoreBounds.size :=
    (dz_bound _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  spend2 [hd]

variable [Capacity]

lemma asleep (hs : s.Core μ w) (i) (x) (hx : x ∈ slab.dom)
    (hz : Time.alpha x.1 = 0) : s.Pk (trios.primary i) x = 0 := by
  apply norm_le_zero_iff.mp
  refine (hs.trial.input.pk_le x hx trivial (trios.primary i)).trans ?_
  have he : (tWeight x : ℝ) = 0 := by
    change (rampWeight x.1 : ℝ) = 0
    rw [← norm_alpha_eq hx.1, hz, norm_zero]
  rw [Wt.charged _ (by rw [trios.charge_primary]; decide), he, zero_mul]

variable [Backdrop] [Plate] [PrecisePlate]

lemma displacement [CoreLaw] (hs : s.Core μ w)
    (hg : s.gr.part Label.isD = -Plate.data) (i : Label) (hi : i.isD) :
    ‖(s.diY - height) i‖ ≤ ‖A‖ * Real.exp (-0.145) := by
  have eq : height i = -(s.gr i) := by
    rw [← Pack.part_pos Label.isD s.gr hi, hg, PrecisePlate.data, Pack.neg_apply, neg_neg]
  rw [State.diY, Pack.sub_apply, Pack.sub_apply, eq, sub_neg_eq_add, sub_add, sub_eq_add_neg]
  refine um_add ?_ ?_
  · spend2 [hs.trial.input.feed.bounds.iY.norm_const]
  · rw [norm_neg]; exact plate_integrated hs i hi

variable [Vacuum] [ElasticLaw] [BoreLaw] [BoreAfter] [CoreLaw]

/-- Ready for rectification when tuned. -/
theorem loaded {b} (hs : s.Core μ w) (hb : b ∈ trios.partnerBox w)
    (hg : s.gr.part Label.isD = -Plate.data)
    (hm : ‖s.mismatch‖ ≤ ‖A‖ * Real.exp (-0.2))
    (hp : ResonanceTuning.Matches (preset b) s.Pk) :
    (load b s).Tested w := by
  have he := hs.trial.bore.edge
  have hy : (load b s).y = s.diY := iY_sub s
  have hv := BoreAfter.high hs (M := Graph.kError) (hm.trans (by tfast)) le_rfl
  exact {
    primary := ⟨hb, hp, hs.trial.input.Pk, asleep hs⟩
    valid := he.valid
    good_y := by rw [hy]; exact he.diY.good
    good_f := he.iF.good
    norm_y := by rw [hy]; exact he.diY.bound.norm_const
    norm_f := he.iF.bound.norm_const
    y_low := BoreAfter.y_low hs
    f_low := BoreAfter.f_low hs
    high i hi := by rw [hy]; exact kinematic hs i hi
    yD i hi := by rw [hy]; exact displacement hs hg i hi
    yK i hi := by
      have eq : (load b s).y i = s.iY i := by
        change (s.iY - ExteriorPotential.half : Skt) i = _
        classical
        rw [Pack.sub_apply, ExteriorPotential.half, Pack.smul_apply, Pack.one_apply,
          ite_eq_right hi.ne_zero.symm, smul_zero, sub_zero]
      rw [eq]; exact hv.yK i hi
    vxK := hv.vxK
    vaK i hi := (hv.vaK i hi).trans (by tfast)
  }

end

/-! ## Targeting the masked solution -/

section

open Cap Set

section
variable [Scale] [Capacity] [Meters] [Shade] {f : Skt} {g : Goal}

/-- Translate response (taking the real part for the solver). -/
lemma reads_of (h : ∀ l, ∀ t ∈ timeTile.dom, -emissionTimescale / 2 ≤ t →
    cre (response f l t) = cre (g l t)) : Reads f g := by
  intro l t ht ht'
  rw [← h l t ht ht', response, TrigonometricField.sub_apply, map_sub, add_sub_cancel,
    TrigonometricField.add_apply, map_add]
  split
  · rw [TrigonometricField.smul_apply, TrigonometricField.one_apply,
      map_smul, cre_one, smul_eq_mul, mul_one]
  · rw [TrigonometricField.zero_apply, map_zero]

end

namespace Target

variable [Scale] [Capacity] {w : Width}

/-- The rendering map takes feed and prescribed partner amplitudes
and gives engine instructions (by pressure matching). It works
on a larger feed box than used in the final solve. -/
def pool (w : Width) : Set (Feed × Partner trios) :=
  {d | d.OK w tol} ×ˢ trios.partnerBox w

lemma pool_zero {b} (hb : b ∈ trios.partnerBox w) : (0, b) ∈ pool w :=
  ⟨Feed.OK.zero (Real.exp_pos _).le, hb⟩

lemma box_wide : box w ⊆ box .wide := by
  cases w
  · exact fun x h => ⟨Feed.OK.widen h.1, goalBox_narrow _ h.2⟩
  · exact Subset.rfl

lemma box_pool {x b} (hx : x ∈ box w) (hb : b ∈ trios.partnerBox w) :
    (x.1, b) ∈ pool w :=
  ⟨Feed.OK.mono hx.1 (by tfast), hb⟩

variable [Backdrop] {y : Feed × Partner trios}

lemma admissible (hy : y ∈ pool w) : (y.1, preset y.2) ∈ ResonanceTuning.dom w :=
  ⟨hy.1, preset_valid hy.2⟩

variable [Plate] [Vacuum] [DirectMap] [ResonanceTuning.Certificate]
  [ResonanceTuning.Solver] [ResonanceTuning.Law]

def render (y : Feed × Partner trios) : Input := ResonanceTuning.tune (y.1, preset y.2)

lemma tuned (hy : y ∈ pool w) : ResonanceTuning.Tuned w (render y) :=
  ResonanceTuning.Law.tuned (admissible hy)

lemma feed (hy : y ∈ pool w) : (render y).feed = y.1 :=
  ResonanceTuning.Law.feed (admissible hy)

lemma portrait (hy : y ∈ pool w) : ResonanceTuning.Matches (preset y.2) (render y).Pk :=
  ResonanceTuning.Law.matches (admissible hy)

lemma rig_render (w) : RigOn render (pool w) :=
  (ResonanceTuning.Law.rig w).comp
    (RigOn.id.fst.prodMk (preset_rig.comp RigOn.id.snd (fun _ _ => trivial)))
    (fun _ hy => admissible hy)

variable [ElasticDrive.Elastic] [CoreLaw]

/-- Masked solution from these instructions. -/
def stage (y : Feed × Partner trios) : State := directSolve true (render y)

lemma stage_spec (hy : y ∈ pool w) :
    (stage y).input = render y ∧ (stage y).Core true w :=
  CoreLaw.solve (direct_mask w) (tuned hy).input

lemma stage_plate (hy : y ∈ pool w) :
    (stage y).gr.part Label.isD = -Plate.data := by
  change (stage y).input.gr.part _ = _
  rw [(stage_spec hy).1]
  exact (tuned hy).plate

lemma stage_feed (hy : y ∈ pool w) : (stage y).feed = y.1 :=
  (congrArg Input.feed (stage_spec hy).1).trans (feed hy)

lemma rig_stage (w) : RigOn stage (pool w) :=
  (CoreLaw.rig (direct_mask w)).comp (rig_render w) fun _ hy =>
    (tuned hy).input

/-- For quiet we compare to a narrow solution. Thus for now
we measure just at zero feed. -/
lemma quiet [ThroughLaw] {b} (hb : b ∈ trios.partnerBox w) :
    Quiet (stage (0, b)).iF := by
  have hy := pool_zero hb
  have hz := pool_zero (trios.partner_box .narrow).zero
  exact ThroughLaw.quiet (stage_spec hy).2 (stage_spec hz).2
    ((stage_feed hy).trans (stage_feed hz).symm)
    ((stage_plate hy).trans (stage_plate hz).symm)

variable [PrecisePlate] [ElasticLaw] [BoreLaw] [BoreAfter]

lemma tested (hy : y ∈ pool w) : (load y.2 (stage y)).Tested w := by
  refine loaded (stage_spec hy).2 hy.2 (stage_plate hy) (tuned hy).small ?_
  change ResonanceTuning.Matches _ (stage y).input.Pk
  rw [(stage_spec hy).1]
  exact portrait hy

variable [Meters] [Shade]

/-- Jet read on this masked solution, subtracting bias. -/
def obs (y : Feed × Partner trios) : Goal :=
  response (load y.2 (stage y)).g

lemma rig_obs [ExteriorPotential.API] (w) : RigOn obs (pool w) := by
  have h : RigOn (fun y => (load y.2 (stage y)).g) (pool w) :=
    (ExteriorPotential.all_rigOn (State.rig_iY.comp_image (rig_stage w))
      (State.rig_iF.comp_image (rig_stage w)) (fun _ hy => (tested hy).valid)).cvt .inner
  exact RigOn.pi fun l => ((h.cmap (readProbe l)).add (RigOn.const _)).sub (RigOn.const _)

variable [TransferLaw]

lemma rate (hy : y ∈ pool w) : ∀ l, Slow w (obs y l) := by
  unfold obs
  exact TransferLaw.slow (tested hy)

variable [ExteriorPotential.API]

/-- Feed dependence is tiny by rigidity on the larger feed box. -/
lemma obs_feed {x b} (hx : x ∈ box w) (hb : b ∈ trios.partnerBox w) :
    ‖obs (x.1, b) - obs (0, b)‖ ≤ Real.exp (-10) := by
  rw [← mul_one (Real.exp (-10))]
  refine (rig_obs w).norm_sub_le (fun _ hy => TransferLaw.size (tested hy))
    (by tfast) (by tfast) fun t ht => ?_
  have eq : t • ((x.1, b) - (0, b)) + (0, b) = (t • x.1, b) := by simp
  rw [eq]
  refine ⟨(Feed.OK.smul hx.1 t).mono ?_, hb⟩
  exact (mul_le_mul_of_nonneg_right ht (by tfast)).trans (by tfast)

variable [ThroughLaw]

lemma approx {x b} (hx : x ∈ box w) (hb : b ∈ trios.partnerBox w)
    (l) {t} (ht : t ∈ timeTile.dom) (ht' : -emissionTimescale ≤ t) :
    ‖emissionTimescale * cre (obs (x.1, b) l t) - trios.cross l
      (fun i => b i t)‖ ≤ Real.exp (-0.7 * Ex.g) := by
  refine um_via (emissionTimescale * cre (obs (0, b) l t)) ?_
    (TransferLaw.response_err (tested (pool_zero hb)) (quiet hb) l t ht ht')
  rw [← mul_sub, ← map_sub, ← TrigonometricField.sub_apply, ← Pi.sub_apply]
  have h : ‖(obs (x.1, b) - obs (0, b)) l‖ ≤ Real.exp (-10) :=
    (norm_le_pi_norm _ l).trans (obs_feed hx hb)
  spend2 [h]

variable [MetersLaw]

lemma target :
    ∃ pick : Feed × Goal → Partner trios, RigOn pick (box .wide) ∧
    ∀ w, ∀ x ∈ box w, pick x ∈ trios.partnerBox w ∧
      StateReads (stage (x.1, pick x)) x.2 ∧ PartnerSmall (pick x) x.2 := by
  -- Retarget on the larger width, exploiting preservation
  -- of the narrow rates throughout rendering.
  obtain ⟨pick, rig, maps, spec⟩ := RetargetLaw.solve
    .wide (box .wide) Prod.snd (fun _ h => h.2) RigOn.id.snd
    (fun p => obs (p.1.1, p.2))
    ((rig_obs .wide).comp (RigOn.id.fst.fst.prodMk RigOn.id.snd)
      (fun _ h => box_pool h.1 h.2))
    (fun _ h => rate (box_pool h.1 h.2))
    (fun _ h l _ => approx h.1 h.2 l)
  refine ⟨pick, rig, ?_⟩
  intro w x hx
  obtain ⟨hit, small, narrow⟩ := spec x (box_wide hx)
  unfold obs at hit
  refine ⟨?_, ?_, small⟩
  · cases w
    · exact narrow hx.2 (fun _ hb => rate (box_pool hx hb))
    · exact maps hx
  · change Reads (load (pick x) (stage (x.1, pick x))).g _
    exact reads_of hit

end Target

open Target

public theorem solveStep : WStep
    (TransferLaw ExteriorPotential.API PrecisePlate ElasticLaw BoreLaw BoreAfter
     ThroughLaw CoreLaw ResonanceTuning.Law MetersLaw)
    (Solver AimLaw ReadLaw TunedLaw : PortraitLaw) := by
  filter_upwards
  intros
  obtain ⟨pick, rig, spec⟩ := Target.target
  have maps (w) : MapsTo (fun x => (x.1, pick x)) (box w) (pool w) :=
    fun x h => box_pool h (spec w x h).1
  let solver : Solver := ⟨fun x => render (x.1, pick x)⟩
  refine ⟨solver, ?_, ?_, ?_, ?_⟩
  · exact {
      input h := (tuned (maps _ h)).input
      feed h := Target.feed (maps _ h)
      rig w := (rig_render w).comp (RigOn.id.fst.prodMk (rig.mono box_wide)) (maps w)
    }
  · exact ⟨fun h => (spec _ _ h).2.1⟩
  · exact ⟨fun h => tuned (maps _ h)⟩
  · exact ⟨fun h => ⟨_, (spec _ _ h).1, (spec _ _ h).2.2, portrait (maps _ h)⟩⟩

end

/-!
## Choosing the reference engine and applying rectification

We are just choosing the direct solve on the nominal demand; after
showing that this means exact pressure match, we verify that the
solution also has the needed spectral and trace properties.
-/

public theorem reference : WStep (Demand AimLaw CoreLaw) (Reference : ReferenceLaw) := by
  filter_upwards
  intros
  let i := aim (0, Demand.target)
  let ref : Reference := ⟨directSolve false i⟩
  have hd : Direct false .narrow := fun _ => rfl
  have nominal := ElasticDrive.nominal_mem_box .narrow
  obtain ⟨hi, hc⟩ := CoreLaw.solve hd (AimLaw.input nominal)
  refine ⟨ref, ⟨hc, hi, ?_⟩⟩
  exact (congrArg Input.feed hi).trans (AimLaw.feed nominal)

public theorem applyTransfer : WStep
    (ReferenceLaw TunedLaw PortraitLaw ExactLaw CoreLaw ElasticLaw BoreLaw BoreAfter
     TransferLaw PrecisePlate)
    (GuardLaw : TraceLaw) := by
  filter_upwards
  intros
  have nominal := ElasticDrive.nominal_mem_box .narrow
  have ht := TunedLaw.tuned nominal
  obtain ⟨b, hb, hs, hm⟩ := PortraitLaw.recover nominal
  rw [← ReferenceLaw.input] at ht hm
  have hsmall : ‖origin.mismatch‖ ≤ ‖A‖ * Real.exp (-0.2) := by
    rw [ExactLaw.exact, norm_zero]; positivity
  have h := loaded ReferenceLaw.core hb ht.plate hsmall hm
  have hm := BoreAfter.low ReferenceLaw.core
  have low : Still origin.iF :=
    ⟨fun i hi x hx => hm.f_near i hi x hx trivial, fun i hi x hx => hm.f_far i hi x hx trivial⟩
  exact ⟨⟨TransferLaw.spectrum h low hs⟩,
    ⟨PrecisePlate.pilot, TransferLaw.axial h low, TransferLaw.angular h low⟩⟩

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
