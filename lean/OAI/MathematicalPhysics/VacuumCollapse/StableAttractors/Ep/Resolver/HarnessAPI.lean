module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Harness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Buffer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtualAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

-- internal

/-!
# Estimates for the virtual-stage harness

* For a plot, the tapered scale and bump corrections are small slot
  drivers. Get symbol estimates for them, including the amplitude; for
  its primitive, charge duration to virtual length and compare to
  the present-time wage. Differentiation returns us to pointwise data.
* Use the virtual-alignment estimates, with zero corrections to treat
  the reference stage on the same footing. We have exact anchor and
  chart inverse identities.
* Transitions. Margin for offsets pays the depth loss. Compare
  charts by coming back on two different stages at a common point;
  smooth dependence on pose now transfers the Lipschitz gain.
* Whenever depth gets too small for the transitions (at fair costs) used in winding,
  we're early and can use exact equality of charts.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false
open Filter Topology

open scoped Tactic.Generic

open Harness Packet

open scoped Accelerate

-- begin internal

open ER Wedge Cyl Function Stroke

section
variable [Epoch] [Cur]

/-! ## Ordinary identities for the drive -/

lemma Harness.bump_zero {s : Stroke} (h : s.bump = 0) (b : Birth) :
    s.bumpAt b = 0 := by
  funext x
  simp [bumpAt, h]

lemma Harness.settings_zero {s : Stroke} (h : s.M = 0) (b : Birth) :
    s.settings b = (station.law .inner).base := by
  simp [settings, h, scaleAux_zero]

lemma Harness.amplitude_zero {s : Stroke} (h : s.M = 0) (b : Birth) :
    s.amplitude b = 1 := by
  funext t
  simp [amplitude, h, scaleZ_zero]

end

-- end internal

/-- No difference from reference stage when both tiny adjustments vanish. -/
public theorem Stroke.stage_eq [Epoch] [Cur] (s : Stroke)
    (hb : s.bump = 0) (hM : s.M = 0) (b : Birth) :
    s.stage b = s.reference := /-impl-/ by
  unfold stage reference
  rw [settings_zero hM, bump_zero hb, Draft.virtual_zero, amplitude_zero hM]
  unfold Draft.virtualLab
  rw [add_zero]
  rfl

-- begin internal

namespace Harness

section
variable [Epoch] [Cur]
variable (s : Stroke) (b : Birth)

/-- Instantaneous and cumulative scale correction. -/
def dotZ (t : ℝ) := ramp b t * scaleZ s.M t
def grow (t : ℝ) := ∫ r in (start b)..t, dotZ s b r

lemma dotZ_smooth : ContDiff ℝ (⊤ : ℕ∞) (dotZ s b) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul (scaleZ_smooth _)

lemma grow_der (t : ℝ) : HasDerivAt (grow s b) (dotZ s b t) t :=
  let h := (dotZ_smooth s b).continuous
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter ..) h.continuousAt

lemma grow_smooth : ContDiff ℝ (⊤ : ℕ∞) (grow s b) := by
  rw [contDiff_infty_iff_deriv, show deriv (grow s b) = dotZ s b from
    funext fun r => (grow_der ..).deriv]
  exact ⟨fun _ => (grow_der ..).differentiableAt, dotZ_smooth ..⟩

variable (h : station.Good)
include h

lemma fr_zero : (s.stage b).fr.lam = 0 ∧ (s.stage b).fr.f = 0 := by
  refine ⟨?_, h.bg.setup.inner.f⟩
  funext x
  change (station.par .inner).Lambda * _ = 0
  rw [h.bg.setup.inner.periodic.Lambda, zero_mul]

lemma base_z (x : X 4) :
    Raw.z ((station.law .inner).base.a x) = X.cons (-1) 0 := by
  change grad4 (station.par .inner).ell x = _
  rw [h.bg.setup.ell]
  exact scaleTime_grad (hasDerivAt_id' (x 0)).neg

lemma stage_z (x : X 4) :
    Raw.z ((s.stage b).fr.a x) = X.cons (-1 + dotZ s b (x 0)) 0 := by
  funext i
  change Raw.z ((station.law .inner).base.a x) i +
    ramp b (x 0) * X.cons (scaleZ s.M (x 0)) (0 : X 3) i = _
  rw [base_z h]
  cases i using Fin.cases <;> simp [X.cons, dotZ]

lemma potential (x : X 4) : Reed.PotentialAt (s.stage b).fr.a x := by
  let f := fun t => -t + grow s b t
  refine ⟨fun y => f (y 0), ?_, Eventually.of_forall fun y => ?_⟩
  · have hf : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) f :=
      (contDiff_id.neg.add (grow_smooth ..)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hf.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).contDiffAt
  · dsimp only
    rw [stage_z _ _ h]
    have hf : HasDerivAt f (-1 + dotZ s b (y 0)) (y 0) :=
      (hasDerivAt_id' (y 0)).neg.add (grow_der ..)
    exact (scaleTime_grad hf).symm

lemma glow (t : ℝ) : (s.stage b).Glow t := by
  unfold Stage.Glow
  rw [stage_z _ _ h]
  change X.tail (X.cons (-1 + dotZ s b t) _) = _ ∧
    HasDerivAt (fun t => Real.exp (-grow s b t))
      ((-1 - (-1 + dotZ s b t)) * Real.exp (-grow s b t)) t
  constructor
  · funext i
    simp [X.tail, X.cons]
  · rw [sub_add_cancel_left, mul_comm]
    exact (grow_der ..).neg.exp

end

section
open scoped Dominance EvRW Price
variable [Epoch]

/-! ## Imported estimates and the anchor -/

-- Internal chain of proofs under common ambient Desk, Buffer, Ladder hypotheses.

set_option linter.unusedSectionVars false

class Desk : Prop where
  kiln : Kiln
  virtual : VirtualFacts
  fw : Forward
  tape : TapeBook tuned
  station : Ev station.Good
  good : Source.Good cfg rates

omit [Epoch] in
lemma desk : Usually Desk := by
  generic e =>
    exact ⟨demand% kiln, demand% virtualFacts, demand% slowForward,
      (demand% tapeBook) _ (Ev.all tuned_norm), demand% station_good, demand% rates_good⟩

variable [Desk] [Buffer] [Ladder]

lemma draft_zero [Cur] : (0 : Stroke).draft = uDraftOn tuned := add_zero _
lemma raw_zero [Cur] : (0 : Stroke).rawB = uPartOn tuned := add_zero _
lemma at_zero (s : Strokes) : s.atQ 0 = 0 := by simp [Strokes.atQ]

lemma base :
    Ev ((0 : Stroke).reference = hearth ∧ (∀ b, (0 : Stroke).stage b = hearth) ∧
      (0 : Stroke).labB = hearth.g) := by
  evt [Desk.tape.part.trim] with he
  have hc := congrArg Draft.rem he
  change (uDraftOn tuned).rem + ((uDraftOn tuned).conf.correction rates).rem = _ at hc
  have hb : (0 : Stroke).reference = hearth := by
    unfold reference Draft.piece Draft.trimPart
    rw [draft_zero, raw_zero, he, add_eq_left.mp hc, add_zero]
    rfl
  refine ⟨hb, fun b => (Stroke.stage_eq 0 rfl rfl b).trans hb, ?_⟩
  rw [← hb]
  unfold labB regular
  rw [show (0 : Stroke).bump = 0 from rfl, add_zero]
  rfl

variable {m : Mode} {pc : ℋ Pay} {s : ℋ Strokes}

lemma plot (h : Rigged m pc s) : m.spool.Plot pc 0
    (fun q => (s.atQ q).draft) (fun q => (s.atQ q).rawB) where
  weight i := (h i).step.soft
  base := by
    simp only [at_zero, draft_zero, raw_zero]
    exact (Desk.tape.inner m.bounds).close.mono fun _ => by
      unfold trimSmall
      dominance only
  affine := by
    refine ⟨(fun i => (s i).dx), (fun i => (s i).dB), ?_, ?_, fun i => (h i).tiny⟩
    · exact Ev.all fun q => by simp only [at_zero, draft_zero, Fin.sum_univ_two,
        Pi.zero_apply, sub_zero]; rfl
    · exact Ev.all fun q => by simp only [at_zero, raw_zero, Fin.sum_univ_two,
        Pi.zero_apply, sub_zero]; rfl

open Gauge

/-! ## Symbol bounds on the drive -/

local notation "bud" => (pay (-0.006))
variable {t : ℋ ℝ} {x : ℋ (X 4)} {b : ℋ Birth}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Promote bounds on each direction to bounds on their linear plot. -/
lemma fromAxes [Fintype ι] (h : Rigged m pc s) {y : ℋ E} {σ : ℋ ℝ}
    {f : ℋ (Fin 2 → E → F)} {c : ℋ (ι → ℝ)}
    (hf : ∀ i, K.g.Sym ⊤ (f i) y c (σ * pc t i)) :
    K.g.Sym ⊤ (uncurry fun q : X 2 => q 0 • f 0 + q 1 • f 1)
      (0, y) (Sum.elim (pc t) c) σ := by
  have each (i : Fin 2) : K.g.Sym ⊤
      (fun z : X 2 × E => z.1 i • f i z.2) (0, y) (Sum.elim (pc t) c) σ := by
    have hp : Ev (0 < pc t i) := (h i).step.pos.mono fun hh => hh t
    have hq : K.g.Sym ⊤ (fun z : X 2 × E => z.1 i)
        (0, y) (Sum.elim (pc t) c) (pc t i)⁻¹ := by
      refine Drift.sym ?_ Dom.zero
      refine Drift.coord_self (E := X 2 × E) (.inl i) ?_
      dsimp
      dominance only [hp]
    exact (hq.smul (Sym.comp (hf i) Fits.id.snd)).mono (by dominance only [hp])
  exact (each 0).add (each 1)

lemma ramp_at {z : ℋ E} {c : ℋ (ι → ℝ)} (i : ι)
    (hc : K.g.Dom (1 : ℋ ℝ) (c i)) (b : ℋ Birth) :
    K.g.Sym ⊤ (fun y => ramp b (Axes.coord i y)) z c 1 :=
  Drift.smoothTransition ((Drift.coord_self i (by simpa using hc)).sub (Drift.const _))

end

lemma bump_sym (h : Rigged m pc s) (x : ℋ (X 4)) :
    K.g.Sym ⊤ (uncurry fun q => (s.atQ q).bump) (0, x)
      (Sum.elim (pc (x 0)) (fun _ => m.cap)) bud :=
  fromAxes h (f := fun i => (s i).bump) (fun i => (h i).small x)

lemma coeff {w : ℋ Wage} {u : ℋ Stroke} (h : Rig m w u) (i : ℋ ℤ)
    (hi : Ev (hitsScale t i)) :
    K.g.Dom (u.M i) (bud * w t) := by
  refine (h.scale i).trans (Dom.refl.mul (h.near ?_))
  refine Dom.trans (Dom.of_le ?_) (Dom.const Δ)
  evt [hi] with h
  obtain ⟨h₁, h₂⟩ := h.window
  rw [Real.norm_eq_abs]
  exact le_trans (abs_le.mpr ⟨by price only [h₁, h₂], by price only [h₁, h₂]⟩) (le_abs_self Δ)

lemma aux_sym (h : Rigged m pc s) (x : ℋ (X 4)) :
    K.g.Sym ⊤ (uncurry fun q => scaleAux (s.atQ q).M) (0, x)
      (Sum.elim (pc (x 0)) (fun _ => m.cap)) bud := by
  refine (fromAxes h (f := fun i => scaleAux (s i).M)
    (fun i => (scaleAux_sym (coeff (h i))).cost (fun _ => m.cap_big))).congr ?_
  apply Ev.all
  intro
  refine Eventually.of_forall fun ⟨q, y⟩ => ?_
  change scaleAux (q 0 • (s 0).M + q 1 • (s 1).M) y = _
  rw [scaleAux_add, scaleAux_smul, scaleAux_smul]
  rfl

lemma settings_sym (h : Rigged m pc s) (b : ℋ Birth) (x : ℋ (X 4)) :
    K.g.Sym ⊤ (uncurry fun q => ((s.atQ q).settings b).a - baseLoom.a)
      (0, x) (Sum.elim (pc (x 0)) (fun _ => m.cap)) bud := by
  have hr := ramp_at (E := X 2 × X 4) (z := (0, x))
    (c := Sum.elim (pc (x 0)) (fun _ => m.cap)) (.inr 0) m.cap_big b
  refine ((hr.smul (aux_sym h x)).mono (by simpa using Dom.refl)).congr ?_
  exact Ev.all (Eventually.of_forall fun z => add_sub_cancel_left _ _)

lemma dot_sym {w : ℋ Wage} {u : ℋ Stroke} (h : Rig m w u) (b : ℋ Birth) (t : ℋ ℝ) :
    K.g.Sym ⊤ (dotZ u b) t 1 (bud * w t) :=
  ((ramp_at () Dom.refl b).mul (scaleZ_sym (coeff h))).mono (by simpa using Dom.refl)

lemma ramp_zero [Cur] {b : Birth} {r : ℝ} (h : r ≤ start b + 1) : ramp b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

lemma len_pos [Cur] : 0 < virtualLength :=
  div_pos (mul_pos (mul_pos (by norm_num) (by price)) (Real.log_pos K.one_lt))
    Desk.good.pos

lemma len_sym : K.g.Dom virtualLength 1 := by
  have hl : K.g.Dom (Real.log K.val) 1 := by simpa using K.log_mag.1.dom
  unfold virtualLength
  simp only [div_eq_mul_inv]
  simpa using ((Dom.const (4*p)).mul hl).mul (Dom.const rates.κ⁻¹)

lemma grow_max [Cur] (u : Stroke) (b : Birth) {r : ℝ}
    (hr : r ≤ start b + virtualLength) :
    ∃ z, z ≤ r ∧ ‖grow u b r‖ ≤ |dotZ u b z * virtualLength| := by
  rcases le_total (start b) r with hs | hs
  · obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs)
      (dotZ_smooth u b).continuous.norm.continuousOn
    refine ⟨z, hz.2, (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖dotZ u b z‖) ?_).trans ?_⟩
    · rw [Set.uIoc_of_le hs]
      exact fun _ h => hm ⟨h.1.le, h.2⟩
    · rw [abs_mul, ← Real.norm_eq_abs (dotZ ..), abs_of_nonneg (sub_nonneg.mpr hs)]
      exact mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mpr hr).trans
        (le_abs_self _)) (norm_nonneg _)
  · refine ⟨r, le_rfl, ?_⟩
    have h0 : grow u b r = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      rw [Set.uIcc_of_ge hs]
      intro y hy
      rw [dotZ, ramp_zero (hy.2.trans (le_add_of_nonneg_right zero_le_one)), zero_mul]
    rw [h0, norm_zero]
    exact abs_nonneg _

abbrev runs (b : ℋ Birth) (t : ℋ ℝ) := Ev (t ≤ start b + virtualLength)

lemma pds_grow [Cur] (u : Stroke) (b : Birth) :
    pds [()] (grow u b) = dotZ u b :=
  funext fun _ => (pd_real ..).trans (grow_der ..).deriv

lemma grow_sym {w : ℋ Wage} {u : ℋ Stroke} (h : Rig m w u) (hr : runs b t) :
    K.g.Sym ⊤ (grow u b) t 1 (bud * w t) := by
  refine ⟨UCAt.of_ev (Ev.all (grow_smooth ..).contDiffAt), fun ws _ _ => ?_⟩
  cases ws using List.reverseRecOn with
  | nil =>
    obtain ⟨z, hz⟩ := Ev.exists_iff.mp (hr.mono (grow_max u b))
    exact (Dom.of_le (hz.mono fun e => e.2)).trans
      (((dot_sym h b z).val.trans (Dom.refl.mul (h.step.past (hz.mono fun e => e.1)))).mul
        len_sym)
  | append_singleton v i =>
    cases i
    simp only [pds_append, pds_grow, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.one_apply]
    exact (dot_sym h b t).bound _ le_top

lemma grow_linear [Cur] (s : Strokes) (b : Birth) (q : X 2) (t : ℝ) :
    grow (s.atQ q) b t = q 0 * grow (s 0) b t + q 1 * grow (s 1) b t := by
  unfold grow
  have hi (i : Fin 2) : IntervalIntegrable (fun r => q i * dotZ (s i) b r)
      MeasureTheory.volume (start b) t :=
    (continuous_const.mul (dotZ_smooth ..).continuous).intervalIntegrable ..
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi 0) (hi 1)]
  apply intervalIntegral.integral_congr
  intro r _
  rw [dotZ, show (s.atQ q).M = q 0 • (s 0).M + q 1 • (s 1).M from rfl,
    scaleZ_add, scaleZ_smul, scaleZ_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotZ]
  ring

lemma map_sub {E D F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ] [Fintype κ] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℋ E} {c : ℋ (ι → ℝ)} {σ : ℋ ℝ} {u v : ℋ (E → D)} {g : D → F} {S : Set D}
    (hu : K.g.Drift ⊤ u y c 1) (hv : K.g.Drift ⊤ v y c 1)
    (hd : K.g.Sym ⊤ (fun z => u z - v z) y c σ)
    (he : Ev (u y = v y)) (hs : K.g.Safe S (v y)) (hg : COn ⊤ g S) :
    K.g.Sym ⊤ (fun z => g (u z) - g (v z)) y c σ := by
  refine hd.comp_sub_one hu hv (fun w hw => ?_)
  have hw' : Ev (w = v y) := by
    evt [he, hw] with he hw
    simpa [he] using hw
  rw [top_add]
  evrw [hw']
  exact (hs.sym hg).drift

lemma amplitude_sym (h : Rigged m pc s) (hr : runs b t) :
    K.g.Sym ⊤ (uncurry fun q => (s.atQ q).amplitude b - 1) (0, t)
      (Sum.elim (pc t) (fun _ => m.cap)) bud := by
  let f : ℋ (X 2 × ℝ → ℝ) := uncurry fun q : X 2 =>
    q 0 • grow (s 0) b + q 1 • grow (s 1) b
  have hf : K.g.Sym ⊤ f (0, t) (Sum.elim (pc t) (fun _ => m.cap)) bud :=
    fromAxes h (f := fun i => grow (s i) b)
      (fun i => (grow_sym (h i) hr).cost fun _ => m.cap_big)
  let g := fun r => Real.exp (-r)
  refine (map_sub (hf.drift.mono (by dominance only)) (Drift.const 0)
    (σ := bud) (by simpa using hf) (Ev.all (by intro; simp [f]))
    (Safe.of_compact (s := {0}) isCompact_singleton (Ev.all rfl))
    (g := g) (fun _ _ => contDiff_id.neg.exp.contDiffAt)).congr ?_
  apply Ev.all
  intro
  refine Eventually.of_forall fun ⟨q, r⟩ => ?_
  change g (grow (s.atQ q) b r) - 1 = g _ - g 0
  rw [grow_linear, show g 0 = 1 from by simp [g]]
  rfl

/-! ## Data through the taper -/

lemma base_a [Cur] (h : station.Good) {y : X 4} (hy : y ∈ tube 1) :
    CAt 1 baseLoom.a y :=
  (ER.Ports.base_a (h.smooth .inner) hy).lower le_top

lemma inr_sub [Cur] {f : X 2 → AuxF} {q : X 2} {y : X 4}
    (hf : DifferentiableAt ℝ (uncurry fun q => f q - baseLoom.a) (q, y))
    (hg : DifferentiableAt ℝ baseLoom.a y) (i : Fin 4) :
    pd (.inr i) (uncurry fun q => f q - baseLoom.a) (q, y) =
      pd i (f q) y - pd i baseLoom.a y := by
  rw [pd_inr i hf]
  have h : DifferentiableAt ℝ (f q - baseLoom.a) y :=
    hf.comp (f := fun x => (q, x)) y (by fun_prop)
  exact pd_sub i (by simpa only [sub_add_cancel] using h.add hg) hg

lemma cap_hi (m : Mode) : K.Bd p m.cap := by
  cases m <;> simp only [Mode.cap, RI, RSolver, σI, σSolver] <;> dominance only

lemma data_sym (h : Rigged m pc s) (b : ℋ Birth) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    K.g.Sym ⊤ (uncurry fun q => ((s.atQ q).settings b).data -
      (station.law .inner).base.data) (0, x)
      (Sum.elim (pc (x 0)) (fun _ => m.cap)) (pay (-0.001)) := by
  have ha := settings_sym h b x
  refine Gauge.Sym.pi ?_
  intro j
  cases j with
  | a i => exact (ha.apply i).mono (by dominance only)
  | da i j =>
    refine (((ha.pd (.inr i) le_top).apply j).mono (by dsimp; dominance only [cap_hi m])).congr ?_
    evt [Desk.station, hx, ha.uc.ev_one le_top] with hs hx hd
    filter_upwards [hd.eventually (by simp), continuousAt_snd.eventually
      ((base_a hs hx).eventually (by simp))] with z hd ha
    exact congrFun (inr_sub (CAt.diff hd le_rfl) (CAt.diff ha le_rfl) i).symm j
  | lam | f _ =>
    exact Gauge.Sym.zero.congr (Ev.all (Eventually.of_forall fun _ => sub_self _))

lemma data_past [Cur] (u : Stroke) (b : Birth) (y : X 4)
    (hy : y 0 < start b + 1) : u.bumpAt b y = 0 ∧
    (u.settings b).data y = (station.law .inner).base.data y := by
  refine ⟨by rw [bumpAt, ramp_zero hy.le, zero_smul], ?_⟩
  have he : (u.settings b).a =ᶠ[𝓝 y] (station.law .inner).base.a := by
    filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually
      (gt_mem_nhds hy)] with z hz
    simp [settings, ramp_zero hz.le]
  unfold Frozen.data grad4 pd
  rw [he.self_of_nhds, he.fderiv_eq]
  rfl

lemma nudge (h : Rigged m pc s) (b : ℋ Birth) :
    m.spool.Nudge pc 0 (start b)
      (fun q => (s.atQ q).bumpAt b) (fun q => (s.atQ q).settings b) where
  center := Ev.all (by intro; rw [at_zero]; exact ⟨bump_zero rfl b, settings_zero rfl b⟩)
  past := Ev.all (fun _ _ hy => data_past _ _ _ hy)
  metric x := by
    have hr := ramp_at (E := X 2 × X 4) (z := (0, x))
      (c := Sum.elim (pc (x 0)) (fun _ => m.cap)) (.inr 0) m.cap_big b
    exact (hr.smul (bump_sym h x)).mono (by dominance only)
  setting := data_sym h b

/-! ## The virtual alignment solves from the start. -/

lemma at_center (s : ℋ Strokes) :
    Ev ((s.atQ 0).draft = uDraftOn tuned ∧ (s.atQ 0).rawB = uPartOn tuned) :=
  Ev.all (by intro; rw [at_zero]; exact ⟨draft_zero, raw_zero⟩)

lemma lit_virtual (h : Rigged m pc s) (hr : runs b t) :
    Lit (atB s.atQ b) 0 t m.cap (pc t) := by
  refine Desk.kiln.virtual (s := atB s.atQ b) (Buffer.roll_ok m) m.bounds
    (plot h) (nudge h b) hr (at_center s) (Ev.all fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_
  · exact Ev.all (by intro; unfold atB; rw [at_zero]; exact amplitude_zero rfl b)
  · exact Desk.station.mono fun hs => Eventually.of_forall fun _ => glow _ _ hs _
  · exact (amplitude_sym h hr).mono (by unfold faint; dominance only)

lemma virtual_ok (h : Rigged m pc s) (b : ℋ Birth) :
    m.spool.Virtual pc 0 (fun q => (s.atQ q).draft) (fun q => (s.atQ q).rawB)
      (start b) (fun q => (s.atQ q).bumpAt b) (fun q => (s.atQ q).settings b) :=
  Desk.virtual.virtual (Buffer.roll_ok m) (plot h) (nudge h b)

lemma glow_ref [Cur] (u : Stroke) (hs : station.Good) (t : ℝ) :
    u.reference.Glow t := by
  unfold Stage.Glow reference
  dsimp only
  rw [base_z hs]
  constructor
  · funext i
    simp [X.cons, X.tail]
  · change HasDerivAt (1 : ℝ → ℝ) ((-1 - -1) * _) t
    rw [sub_self, zero_mul]
    exact hasDerivAt_const t 1

lemma lit_ref (h : Rigged m pc s) (t : ℋ ℝ) :
    Lit (refP s.atQ) 0 t m.cap (pc t) := by
  have hn : m.spool.Nudge pc (n := 2) 0 t 0 (fun _ => (station.law .inner).base) := {
    center := Ev.all ⟨rfl, rfl⟩
    past := Ev.all fun _ _ _ => ⟨rfl, rfl⟩
    metric := fun _ => Gauge.Sym.zero
    setting := fun _ _ => Gauge.Sym.zero.congr (Ev.all
      (Eventually.of_forall fun _ => sub_self _)) }
  refine Desk.kiln.virtual (s := refP s.atQ) (Buffer.roll_ok m) m.bounds (plot h) hn
    (Ev.all (le_add_of_nonneg_right len_pos.le)) (at_center s) ?_ (Ev.all rfl) ?_ ?_
  · apply Ev.all
    intro _ q
    constructor
    · unfold Draft.virtualLab
      rw [Pi.zero_apply, add_zero]
      rfl
    · exact (Draft.virtual_zero ..).symm
  · exact Desk.station.mono fun hs => Eventually.of_forall fun _ => glow_ref _ hs _
  · exact Gauge.Sym.zero.congr (Ev.all (Eventually.of_forall fun _ => sub_self _))

lemma direct (h : Rigged m pc s) : m.spool.Direct pc 0
    (fun q => (s.atQ q).draft) (fun q => (s.atQ q).rawB) :=
  Desk.fw.direct (Buffer.roll_ok m) (plot h)

lemma pose_sym (h : Rigged m pc s) (t : ℋ ℝ) :
    K.g.Sym ⊤ (uncurry fun q => (s.atQ q).draft.conf.pose - baseLoom.pose)
      (0, t) (Sum.elim (pc t) (fun _ => m.cap)) salt := by
  refine (((direct h).frame_close t).fst.mono (by unfold trimOut salt; dominance only)).congr ?_
  apply Ev.all
  intro
  refine Eventually.of_forall fun ⟨q, r⟩ => ?_
  change (s.atQ q).draft.conf.pose r - baseLoom.pose r = _
  rw [← Cfg.pose_trim (s.atQ q).draft.conf rates]
  rfl

/-! ## Depth windows -/

lemma early_d (hd : K.Bd (-1.21 * p) (b.d t)) : Ev (t < start b + 1) :=
  Birth.d_before Desk.good.pos hd (Birth.d_mag Desk.good.pos b 1.2 1).2 (by price)

lemma turn_d (hd : K.Lo (-1.15 * p) (b.d t)) : Ev (start b + 2 < t) :=
  Birth.d_before Desk.good.pos (Birth.d_mag Desk.good.pos b 1.2 2).1 hd (by price)

lemma runs_of (hw : window b t) : runs b t := by
  have h := Birth.d_before Desk.good.pos hw (Birth.d_mag Desk.good.pos b (-2.8) 0).2 (by price)
  refine h.mono fun h => h.le.trans_eq ?_
  unfold start Birth.atDepth virtualLength
  ring

lemma early_slots (h : Rigged m pc s) (hw : window b t) (hd : K.Bd (-1.21 * p) (b.d t)) :
    Ev (∀ᶠ z in 𝓝 (0, t), (atB s.atQ b z.1).slots z.2 = (refP s.atQ z.1).slots z.2) := by
  evt [(virtual_ok h b).germ, runs_of hw, early_d hd] with hg hw he
  filter_upwards [hg t hw, continuousAt_snd.eventually (gt_mem_nhds he)]
    with z hz he using hz.2.2.2 he

lemma turn_eq [Cur] (b : Birth) (u : Stroke) (x : X 4) (hx : start b + 2 < x 0) :
    (u.stage b).g x = u.labB x ∧ (u.stage b).fr.a x = u.law.base.a x := by
  have he : ramp b (x 0) = 1 := Real.smoothTransition.one_of_one_le (by price only [hx])
  constructor
  · change _ + ramp b (x 0) • u.bump (u.draft.back x) = _ + _
    rw [he, one_smul]
  · change _ + ramp b (x 0) • scaleAux u.M x = _ + _
    rw [he, one_smul]

/-! ## Chart transitions -/

variable {v w : ℋ (X 2)} {src tgt : ℋ StagePlot}

lemma inflation (v : ℋ (X 2)) (i : Fin 2) : K.g.Dom (v i) (inflate v i) := by
  change K.g.Dom _ (pay (10*p) * v i)
  dominance only

/-- Stretch right cost R → r; stretch parameter costs by at least
the same ratio. Absorb in the first letter. -/
lemma stretch {r : ℋ ℝ} {f : ℋ (X 2 × X 4 → X 4)}
    (hd : K.g.Drift ⊤ f (0, x) (Sum.elim v (fun _ => m.cap)) m.cap⁻¹)
    (hr : fare m.cap r) :
    K.g.Fits ⊤ f (0, x) (Sum.elim (inflate v) (fun _ => r)) (fun _ => r) := by
  obtain ⟨hm, hb⟩ := hr
  refine Drift.fits_inv (hd.reprice ?_ ?_)
  · rintro (i | _)
    · exact inflation v i
    · exact hm
  · rintro (i | _)
    · change K.g.Dom (m.cap⁻¹ * v i) (r⁻¹ * (pay (10*p) * v i))
      dominance only [m.cap_big, hm, hb]
    · change K.g.Dom (m.cap⁻¹ * m.cap) (r⁻¹ * r)
      dominance only [m.cap_big, hm]

lemma present (h : Lit src 0 t m.cap v) : Present src t m.cap v where
  lit := h
  inv := h.aligned.mono fun hg => hg.mono fun _ ha x he => by
    constructor
    · unfold Stage.back Stage.chart
      exact Source.unchart_chart (by rw [he]; exact ha.1)
    · unfold Stage.back Stage.chart
      exact Source.chart_unchart (by rw [he]; exact ha.1)
  fits he hx hr := by
    obtain ⟨ha, hb⟩ := (Desk.kiln.hot h).shines he hx
    exact ⟨stretch ha.drift hr, stretch hb.drift hr⟩

/-- Two plots at one time. They are lit with a common price v;
their difference is tested with possibly larger price w. -/
structure Pairing (m : Mode) (src tgt : ℋ StagePlot) (t : ℋ ℝ) (v w : ℋ (X 2)) : Prop where
  left : Lit src 0 t m.cap v
  right : Lit tgt 0 t m.cap v
  cost (i : Fin 2) : K.g.Dom (v i) (w i)
  gap : K.g.Sym ⊤ (uncurry fun q => (tgt q).slots - (src q).slots)
    (0, t) (Sum.elim w (fun _ => m.cap)) (pay (-5*p))

lemma Pairing.symm (h : Pairing m src tgt t v w) :
    Pairing m tgt src t v w :=
  ⟨h.right, h.left, h.cost, h.gap.neg.congr (Ev.all (Eventually.of_forall
    fun _ => (neg_sub ..).symm))⟩

lemma slots_sym (h : Lit src 0 t m.cap v) :
    K.g.Sym ⊤ (uncurry fun q => (src q).slots) (0, t)
      (Sum.elim v (fun _ => m.cap)) 1 :=
  (Desk.kiln.hot h).slots.sym [] (Nat.zero_le _)

/-- Inflation buys pair closeness even between independent lit stages:
at plot center they agree exactly. -/
lemma pair_inflate (h₁ : Lit src 0 t m.cap v) (h₂ : Lit tgt 0 t m.cap v) :
    Pairing m src tgt t v (inflate v) := by
  refine ⟨h₁, h₂, inflation v, ?_⟩
  have hd : K.g.Sym ⊤ (uncurry fun q => (tgt q).slots - (src q).slots)
      (0, t) (Sum.elim v (fun _ => m.cap)) 1 (Mask.left ⊤) :=
    (slots_sym h₂).sub (slots_sym h₁)
  refine hd.trade_left (inflation v) ?_ ?_
  · intro i
    change K.g.Dom _ (_ * (pay (10*p) * v i))
    dominance only
  · refine Gauge.Sym.zero.congr ?_
    evt [h₁.anchor, h₂.anchor] with ha hb
    refine Eventually.of_forall fun r => ?_
    change (tgt 0).slots r - (src 0).slots r = 0
    rw [hb, ha, sub_self]

def undo (z : Source.Slots cfg × X 3) := z.1.pose.back z.2

lemma undo_smooth : COn ⊤ undo ({z | Source.Slots.Valid z} ×ˢ Set.univ) := by
  intro z hz
  exact (Source.Pose.Valid.smooth_back hz.1 z.2).comp z
    (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd)

lemma Pairing.raise (h : Pairing m src tgt t v w) {ι : Type}
    (i : Fin 2 ⊕ ι) : K.g.Dom (Sum.elim v (fun _ => m.cap) i)
      (Sum.elim w (fun _ => m.cap) i) := by
  cases i with
  | inl i => exact h.cost i
  | inr _ => exact Dom.refl

def snap (z : X 2 × X 4) := (z.1, z.2 0)

lemma snap_tendsto {x : X 4} {t : ℝ} (he : x 0 = t) :
    Tendsto snap (𝓝 (0, x)) (𝓝 (0, t)) := by
  rw [← he]
  exact (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)).continuousAt

/-- The spatial displacement in the swing is small. Write the identity
as going out on the source chart and coming back on the same chart; now
only the pose slot on the way back needs to change. -/
lemma Pairing.move (h : Pairing m src tgt t v w)
    (he : Ev (x 0 = t)) (hx : ordinary.Dom (X.tail x) 1) :
    K.g.Sym ⊤ (fun z => X.tail (swing src tgt z.1 z.2) - X.tail z.2)
      (0, x) (Sum.elim w (fun _ => m.cap)) (pay (-5*p)) := by
  let c : ℋ (Fin 2 ⊕ Fin 4 → ℝ) := Sum.elim w (fun _ => m.cap)
  have := m.cap_big
  have hr : K.g.Fits ⊤ snap (0, x) c
      (Sum.elim w (fun _ => m.cap)) := by
    refine Fits.prodMk Fits.id.fst (Drift.fits_inv ?_)
    refine Drift.coord_self (E := X 2 × X 4) (.inr 0) ?_
    change K.g.Dom _ (_ * m.cap)
    dominance only [this]
  have hh := Desk.kiln.hot h.left
  have hs := (hh.shines he hx).1
  let y : ℋ (X 2 × X 4 → X 3) := fun z => X.tail ((src z.1).chart z.2)
  have hy : K.g.Drift ⊤ y (0, x) c 1 :=
    Drift.pi (fun i => ((hs.drift.apply i.succ).cost h.raise).mono (by dominance only [this]))
  let pack : ℋ (StagePlot → X 2 × X 4 → Source.Slots cfg × X 3) :=
    fun a z => ((a z.1).slots (z.2 0), y z)
  have hp {a : ℋ StagePlot} (ha : Lit a 0 t m.cap v) :
      K.g.Drift ⊤ (pack a) (0, x) c 1 := by
    have hd := (slots_sym ha).cost h.raise
    evrw [← he] at hd
    exact (hd.comp (x := (0, x)) (f := snap) hr).drift.prodMk hy
  have hd : K.g.Sym ⊤ (fun z => pack tgt z - pack src z) (0, x) c (pay (-5*p)) := by
    have hg := h.gap
    evrw [← he] at hg
    refine ((hg.comp (x := (0, x)) (f := snap) hr).prodMk (Gauge.Sym.zero (F := X 3))).congr ?_
    exact Ev.all (Eventually.of_forall fun z => Prod.ext rfl (sub_self _))
  refine (map_sub (hp h.right) (hp h.left) hd ?_ ?_ undo_smooth).congr ?_
  · evt [h.right.anchor, h.left.anchor] with h₁ h₂
    simp only [pack, h₁, h₂]
  · have hv := hh.safe
    have hv' : ordinary.Safe {z | Source.Slots.Valid z} ((src 0).slots (x 0)) :=
      hv.congr (he.mono fun e => by rw [e])
    exact (hv'.prod hs.space.safe_univ_ord).liftFromOrdinary
  · evt [(present h.left).inv, he] with hi he
    filter_upwards [(snap_tendsto he).eventually hi] with z hz
    have h0 : undo (pack src z) = X.tail z.2 := by
      exact congrArg X.tail (hz z.2 rfl).1
    change _ = undo (pack tgt z) - undo (pack src z)
    rw [h0]
    rfl

variable {c : ℋ ℝ} {y cap : ℋ (X 4)}

lemma com_drift (c : ℋ ℝ) (hy : K.Bd 0 (X.tail y)) (hd : K.Bd 0 (depth rates c (y 0))) :
    K.g.Drift ⊤ (com focus rates c) y 1 1 := by
  refine Drift.pi ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    apply Drift.coord_self (E := X 4) 0
    simpa using Dom.refl
  | succ i =>
    have hz : K.g.Dom (y i.succ) 1 := by
      have : Ev (‖y i.succ‖ ≤ ‖X.tail y‖) := Ev.all (norm_le_pi_norm (X.tail y) i)
      dominance only [hy, this]
    have hw : K.g.Dom (depth rates c (y 0) ^ wt rates i) 1 := by
      have dp : Ev (0 < depth rates c (y 0)) := Ev.all (depth_pos ..)
      dominance only [dp, hd, (Desk.good.weights.wt_mem i).1]
    refine ((((sym_com rates c focus i (p := y) hz).mono hw).drift.cost
      (fun _ => Dom.const _)).add (Drift.const (focus i))).congr ?_
    exact Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

lemma com_fit (c : ℋ ℝ) (hy : K.Bd 0 (X.tail y)) (hd : K.Bd 0 (depth rates c (y 0)))
    (hf : ∀ i, fare m.cap (cap i)) :
    K.g.Fits ⊤ (com focus rates c) y cap (fun _ => m.cap) :=
  (((com_drift c hy hd).raise_unit m.cap_big).cost fun i => (hf i).1).fits_inv

lemma orbit_sub [Cur] (A B : StagePlot) (c : ℝ) (q : X 2) (z : X 4) (i : Fin 3) :
    orbit A B c q z i.succ - z i.succ =
      depth rates c (z 0) ^ (-wt rates i) *
      (X.tail (swing A B q (com focus rates c z)) - X.tail (com focus rates c z)) i := by
  conv_lhs =>
    rhs
    rw [← uncom_com focus rates c z]
  set d := depth rates c (z 0)
  set u := com focus rates c z
  change d⁻¹ ^ wt rates i * (X.tail (swing A B q u) i - focus i)
      - d⁻¹ ^ wt rates i * (X.tail u i - focus i) =
    _ * (X.tail (swing A B q u) i - X.tail u i)
  rw [Real.inv_rpow (depth_pos ..).le, Real.rpow_neg (depth_pos ..).le]
  ring

/-- Displacement much smaller than all inverse caps suffices to fit the test. -/
lemma fits_move {g : ℋ (X 2 × X 4 → X 4)}
    (hf : ∀ i, fare m.cap (cap i))
    (ht : Ev (∀ z, g z 0 = z.2 0))
    (hg : K.g.Sym ⊤ (fun z => X.tail (g z) - X.tail z.2) (0, x)
      (Sum.elim w cap) (pay (-3*p))) :
    K.g.Fits ⊤ g (0, x) (Sum.elim w cap) cap := by
  refine Fits.of_coord (fun i => ?_)
  have hi := m.cap_big.trans (hf i).1
  refine ⟨(cap i)⁻¹, ?_, by dominance only⟩
  have hz : K.g.Drift ⊤ (fun z : X 2 × X 4 => z.2 i) (0, x) (Sum.elim w cap) (cap i)⁻¹ := by
    apply Drift.coord_self (E := X 2 × X 4) (.inr i)
    dsimp
    dominance only [hi]
  cases i using Fin.cases with
  | zero => exact hz.congr (ht.mono fun h => Eventually.of_forall h)
  | succ i =>
    refine (((hg.apply i).drift.mono ?_).add hz).congr ?_
    · dominance only [hi, (hf i.succ).2]
    · exact Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

/-- Offset displacement pays inverse depth on the already tiny move (by `orbit_sub`). -/
lemma Pairing.transit (h : Pairing m src tgt t v w) :
    Transit src tgt t m.cap w where
  macroFits he hx :=
    fits_move (m := m) (fun _ => ⟨Dom.refl, by dominance only [cap_hi m]⟩)
      (Ev.all fun _ => rfl) ((h.move he hx).mono (by dominance only))
  offset c {y cap} he hy hx hd hlo hf := by
    refine fits_move hf (Ev.all fun _ => rfl) (Gauge.Sym.pi fun i => ?_)
    evrw [← he] at hd
    evrw [← he] at hlo
    let cost : ℋ (Fin 2 ⊕ Fin 4 → ℝ) := Sum.elim w cap
    let enter : ℋ (X 2 × X 4 → X 2 × X 4) := fun z => (z.1, com focus rates c z.2)
    have hen : K.g.Fits ⊤ enter (0, y) cost (Sum.elim w (fun _ => m.cap)) :=
      Fits.id.fst.prodMk ((com_fit c hy hd hf).comp (f := Prod.snd)
        (x := ((0 : X 2), y)) Fits.id.snd)
    have hg := ((h.move (x := com focus rates c y) he hx).comp
      (x := (0, y)) (f := enter) hen).apply i
    let d : ℋ ℝ := depth rates c (y 0)
    have dp : Ev (0 < d) := Ev.all (depth_pos ..)
    have hw : K.g.Dom (d ^ (-wt rates i)) (pay (2*p)) := by
      obtain ⟨hl, hu⟩ := Desk.good.weights.wt_mem i
      change K.Lo _ d at hlo
      dominance only [hl, hu, dp, hlo]
    let j : X 2 × X 4 → ℝ := fun z => z.2 0
    have hj : K.g.Drift ⊤ j (0, y) cost 1 := by
      apply Drift.coord_self (E := X 2 × X 4) (.inr 0)
      change K.g.Dom _ (1 * cap 0)
      simpa using m.cap_big.trans (hf 0).1
    have ha := ((sym_depth K.g rates c (y 0) (-wt rates i)).mono hw).comp
      (f := j) (x := (0, y)) hj.fits_one
    exact ((ha.mul hg).mono (by dominance only)).congr (Ev.all
      (Eventually.of_forall fun _ => orbit_sub ..))

/-! ## Collection -/

lemma virtual_result (h : Rigged m pc s) (b : ℋ Birth) :
    Virtual m pc s.atQ b where
  frozen := Desk.station.mono fun hs _ => fr_zero _ _ hs
  potential := Desk.station.mono fun hs _ x => potential _ _ hs x
  settings := settings_sym h b
  turn hd := (turn_d hd).mono fun ht => (lt_mem_nhds ht).mono
    (fun _ hr _ x he => turn_eq _ _ x (by rw [he]; exact hr))
  time {t} hw := by
    have hr := runs_of hw
    have hg := (virtual_ok h b).close t hr
    have hp : Pairing m (refP s.atQ) (atB s.atQ b) t (pc t) (pc t) :=
      ⟨lit_ref h t, lit_virtual h hr, fun _ => Dom.refl,
        hg.mono (by dominance only)⟩
    exact ⟨present hp.right, hg, (amplitude_sym h hr).mono (by dominance only),
      early_slots h hw, hp.transit, hp.symm.transit⟩

lemma healthy (h : Rigged m pc s) : Healthy m pc s.atQ := by
  have hp (t : ℋ ℝ) := pair_inflate
    (Desk.kiln.hearth_lit (n := 2) 0 t m.cap (pc t) m.bounds) (lit_ref h t)
  exact ⟨Ev.all (at_zero s), plot h, direct h, bump_sym h, aux_sym h, pose_sym h,
    fun t => present (lit_ref h t), fun t => (hp t).transit, fun t => (hp t).symm.transit,
    virtual_result h⟩

open Winding

/-! ## Application to winding -/

lemma wet_bound (hx : Wet x) : ordinary.Dom (X.tail x) 1 :=
  Dom.of_le (hx.mono fun h =>
    ((norm_le_len _).trans h.1.1).trans (le_abs_self _))

variable {l : ℋ Kit.Lens} {γ : ℋ ℝ} {vane : ℋ (X 2 → Shuttle)}

lemma window_reaches (h : reaches l t) : window (birth (bID l)) t := by
  unfold window
  unfold reaches at h
  have : Ev (0 < (birth (bID l)).d t) := Ev.all (Real.exp_pos _)
  dominance only [h, this]

structure Linkage (m : Mode) (u : ℋ StrokePath) (γ : ℋ ℝ)
    (vane : ℋ (X 2 → Shuttle)) (l : ℋ Kit.Lens) : Prop where
  health : Healthy m (cost γ) u
  stitch : Ev (∀ q, (vane q).center.pose = (u q).draft.conf.pose ∧
    (vane q).center.a = (u q).law.base.a ∧ (vane q).B = (u q).labB ∧
    (vane q).stage l = (u q).stage (birth (bID l)))

variable {u : ℋ StrokePath}
variable (h : Linkage m u γ vane l)
include h

lemma weave_eq : Ev (∀ q, (vane q).center.chart = (refP u q).chart ∧
    (vane q).stage l = atB u (birth (bID l)) q) :=
  h.stitch.mono fun hs q => ⟨by
    rw [refP, reference_chart]
    exact congrArg Source.chart (hs q).1,
    (hs q).2.2.2⟩

lemma Linkage.time (hr : reaches l t) :
    VirtualTime m (cost γ) u (birth (bID l)) t :=
  (h.health.virtual _).time (window_reaches hr)

lemma swing_eq (hr : reaches l t) :
    Ev (let T := swing (atB u (birth (bID l))) (refP u)
        (∀ x : X 4, x 0 = t → T 0 x = x) ∧
        ∀ᶠ z in 𝓝 (0, t), ∀ x : X 4, x 0 = z.2 →
          (vane z.1).center.chart (T z.1 x) = ((vane z.1).stage l).chart x) := by
  have hs := (h.time hr).present
  have ht := h.health.reference t
  evt [hs.lit.anchor, ht.lit.anchor, ht.inv, weave_eq h] with hs ht hi he
  constructor
  · intro x hx
    rw [swing, hs, ← ht]
    exact (hi.self_of_nhds x hx).1
  · filter_upwards [hi] with z hi
    intro x hx
    rw [(he z.1).1, (he z.1).2]
    exact (hi ((atB u (birth (bID l)) z.1).chart x) hx).2

lemma broad_change (hr : reaches l (x 0)) (hx : Macro x) :
    Change vane γ l (x 0) id x (fun _ => m.cap) := by
  have hb := (h.time hr).backward
  refine ⟨_, ?_, (hb.macroFits (Ev.all rfl) (wet_bound hx.1)).mask le_top⟩
  evt [swing_eq h hr] with he
  exact ⟨he.1 x rfl, ((snap_tendsto rfl).eventually he.2).mono fun z hz => hz z.2 rfl⟩

lemma offset_change (hr : reaches l (y 0)) (hy : K.Bd 0 (X.tail y))
    (hx : ordinary.Dom (X.tail (com focus rates c y)) 1)
    (hd : K.Bd 0 (depth rates c (y 0))) (hlo : K.Lo (-1.3 * p) (depth rates c (y 0)))
    (hf : ∀ i, fare m.cap (cap i)) :
    Change vane γ l (y 0) (com focus rates c) y cap := by
  have hb := (h.time hr).backward
  refine ⟨_, ?_, (hb.offset c (Ev.all rfl) hy hx hd hlo hf).mask le_top⟩
  evt [swing_eq h hr] with he
  constructor
  · rw [orbit, comp_apply, comp_apply, he.1 (com focus rates c y) rfl, uncom_com]
  · filter_upwards [(snap_tendsto rfl).eventually he.2] with z hz
    rw [orbit, comp_apply, comp_apply, com_uncom]
    exact hz (com focus rates c z.2) rfl

lemma early_change (hr : reaches l (y 0))
    (hd : K.Bd (-1.21 * p) ((birth (bID l)).d (y 0)))
    (c : ℋ ℝ) (cap : ℋ (X 4)) :
    Change vane γ l (y 0) (com focus rates c) y cap := by
  have hb := (h.time hr).early hd
  refine ⟨fun _ => id, ?_, Fits.id.snd⟩
  evt [weave_eq h, hb] with he hb
  refine ⟨rfl, ?_⟩
  filter_upwards [(snap_tendsto rfl).eventually hb] with z hz
  rw [(he z.1).1, (he z.1).2]
  exact congrArg (fun slot : Source.Slots cfg =>
    X.cons (z.2 0) (slot.pose.fwd (X.tail (com focus rates c z.2)))) hz.symm

lemma deep_change (hr : reaches l (x 0)) (hx : Polar x)
    (hm : K.g.Dom ((birth (bID l)).d (x 0)) (m.slow.ρ x)) :
    Change vane γ l (x 0) (m.slow.boxMap x) (m.slow.boxPt x) (m.slow.cap x) := by
  let y : ℋ (X 4) := m.slow.boxPt x
  let c : ℋ ℝ := m.slow.offset x
  by_cases hd : K.Bd (-1.21 * p) ((birth (bID l)).d (x 0))
  · exact early_change h (y := y) hr hd c _
  have hlo : K.Lo (-1.3 * p) (m.slow.ρ x) := by dominance only [hm, hd]
  have hg := m.good
  have he : Ev (depth rates c (y 0) = m.slow.ρ x) := hg.offset hx
  have hp : Ev (m.slow.ρ x ∈ Set.Ioc (0 : ℝ) 1) := by
    evt [hg.active_pos, hx] with ha hx
    exact ha x hx
  apply offset_change h (y := y) (c := c) hr
  · dominance only [show K.g.Dom (X.tail y) 1 from hg.box hx]
  · have hc : Ev (com focus rates c y = x) := Ev.all (com_uncom ..)
    evrw [hc]
    exact wet_bound hx.wet
  · evrw [he]
    dominance only [hp.mono fun e => e.1, hp.mono fun e => e.2]
  · evrw [he]
    exact hlo
  · intro i
    refine ⟨hg.cap_lo hx i, ?_⟩
    have : K.g.Dom (m.slow.cap x i) (m.cap / Real.sqrt (m.slow.ρ x)) := hg.cap_hi hx i
    dominance only [this, cap_hi m, hlo, hp.mono fun e => e.1]

lemma scene_lit (hr : reaches l t) :
    Lit (fun q => (vane q).stage l) 0 t m.cap (cost γ t) := by
  have e : Ev ((fun q => (vane q).stage l) = atB u (birth (bID l))) :=
    (weave_eq h).mono fun he => funext fun q => (he q).2
  evrw [e]
  exact (h.time hr).present.lit

lemma scene_fixed (hr : reaches l (x 0)) :
    (Reed.mk (fun q => (vane q).loom l) 0 m.cap (cost γ)).Fixed x where
  small := by
    refine ((((h.health.virtual (birth (bID l))).settings x).mono
      (by unfold salt; dominance only)).mask le_top).congr ?_
    evt [weave_eq h] with he
    exact Eventually.of_forall fun z => by
      change ((vane z.1).stage l).fr.a z.2 - baseLoom.a z.2 = _
      rw [(he z.1).2]
      rfl
  base := (scene_lit h hr).anchor.mono fun he => Eventually.of_forall fun y => by
    change ((vane 0).stage l).fr.a y = _
    rw [he]
    rfl
  pot := by
    unfold Reed.LocalPotential
    evt [(h.health.virtual (birth (bID l))).potential, weave_eq h] with hp he
    exact Eventually.of_forall fun z => by
      change Reed.PotentialAt ((vane z.1).stage l).fr.a z.2
      rw [(he z.1).2]
      exact hp _ _

lemma weave
    (hf : Stitch.Funded (ticket l) (escrow γ l (Wharf.start l)) (fun q => (vane q).msg l)) :
    Scene vane m.cap γ l where
  frozen := by
    evt [(h.health.virtual (birth (bID l))).frozen, weave_eq h] with hz he
    intro q
    change Frozen.mk ((vane q).stage l).fr.a 0 0 = _
    rw [(he q).2, ← (hz q).1, ← (hz q).2]
  fixed _ := scene_fixed h
  lit _ := scene_lit h
  funded := hf
  turn x _ hd := by
    have hl : K.Lo (-1.15*p) ((birth (bID l)).d (x 0)) := by dominance only [hd]
    evt [(h.health.virtual _).turn hl, h.stitch] with ht he
    have hc : ContinuousAt (fun z : X 2 × X 4 => z.2 0) (0, x) := by fun_prop
    filter_upwards [hc.eventually ht] with z hz
    rw [(he z.1).2.2.2, (he z.1).2.2.1, (he z.1).2.1]
    exact hz z.1 z.2 rfl
  broad _ := broad_change h
  deep _ hr hx hm _ := deep_change h hr hx.1 hm

omit h

lemma finish : Tack where
  base := base
  healthy := healthy
  scene h he := weave ⟨h, he⟩

end

end Harness

-- end internal

/-- Estimates for virtual stages (and reference stage) under paired strokes. -/
public theorem tack : Usually Tack := /-impl-/ by
  generic e =>
    have := demand% desk
    have := demand% buffer
    have := demand% ladder
    exact finish

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
