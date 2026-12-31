module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid.Estimate
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Perturb
import OAI.MathematicalPhysics.NewtonianGravity.Three.Split
import OAI.MathematicalPhysics.NewtonianGravity.Estimate

/-! ## Realization and calibration -/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid

open scoped FastCore
open Filter Asymptotics Topology

open Set in
/-- Verify a flow endpoint by exhibiting an ODE trajectory. If it meets
the genuine trajectory, we automatically have domain membership and hence
local uniqueness; we needn't first independently control the trajectory. -/
theorem endpoint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v : VF F} {x : F} (ht : 1 ∈ v.times x)
    {f : ℝ → F} (h₀ : f 0 = x)
    (hf : ∀ a ∈ Icc (0 : ℝ) 1, HasDerivAt f (v.vec (f a)) a) :
    v.flow 1 x = f 1 := by
  have h := (v.solvesOn_flow x).mono (Icc_subset_uIcc.trans (v.uIcc_subset_times ht))
  have hc : IsClosed ({a | v.flow a x = f a} ∩ Icc (0 : ℝ) 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq h.continuousOn
      (fun _ ha => (hf _ ha).continuousAt.continuousWithinAt)
  refine hc.Icc_subset_of_forall_mem_nhdsWithin ((v.flow_zero x).trans h₀.symm)
    ?_ (right_mem_Icc.mpr zero_le_one)
  rintro a ⟨ea, ha, ha'⟩
  change v.flow a x = f a at ea
  have hm := (hf a ⟨ha, ha'.le⟩).continuousAt.preimage_mem_nhds
    (v.isOpen.mem_nhds (ea ▸ h.mem ⟨ha, ha'.le⟩))
  obtain ⟨b, hab, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem (mem_nhdsWithin_of_mem_nhds hm) (Icc_mem_nhdsGE ha'))
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ha.trans ht.1, (hb ht).2.2⟩
  have hg : v.SolvesOn f (Icc a b) :=
    ⟨fun _ ht => (hb ht).1, fun _ ht => (hf _ (hs ht)).hasDerivWithinAt⟩
  exact mem_of_superset (Icc_mem_nhdsGT hab)
    ((h.mono hs).unique hg ordConnected_Icc (left_mem_Icc.mpr hab.le) ea)

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}
  (I : Rig E k)

/-! ### Estimates on full phase coordinates -/

theorem each_sc : LocEst I.calls D.nbDom 1 (fun i => (I.nb i.1).sc) :=
  I.Mc.valid.sc_rep.gest_iff.mp I.Mc.valid.gest_sc

theorem each_yaw : LocEst I.calls D.nbDom 1 (fun _ x => x.yawField) :=
  NB.yaw_rep.gest_iff.mp NB.gest_yaw

theorem each_prop : LocEst I.calls D.nbDom 1 (fun i => (I.nb i.1).propField) :=
  I.Mc.valid.propField_rep.gest_iff.mp I.Mc.valid.gest_propField

theorem each_lam :
    LocEst I.calls D.nbDom (I.Mc.w (-10)) (fun i => (I.nb i.1).lam) :=
  I.Mc.valid.lam_rep.gest_iff.mp (I.Mc.valid.gest_lam.mono I.Mc.dq_upper)

theorem tube_eq {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (l : Filter ι) (x : B) : tube l x = l ×ˢ 𝓝 x :=
  near_const x

theorem nb_good (x : D.NB) (hx : x ∈ D.nbDom) :
    ∀ᶠ p in tube I.calls x, (I.nb p.1.1).Good p.2 := by
  rw [tube_eq]
  exact ADom.eventually_local.mp I.Mc.valid.good x hx

theorem enlarge : LocEst I.calls (BCH.slow D.phaseDom) (I.Mc.w 1) ((drive I).enlarge I.Mc) := by
  intro x hx
  have h := bound_id I.calls x
  have t : Test I x 0.04 (fun i _ => digit I i)
      (fun i y => (y.1, y.2.1.alpha, zoom I.Mc i • y.2.2)) :=
    ⟨by norm_num, le_rfl, bound_digit I x, value_le I, h.fst,
      h.snd.fst.fst.snd.fst, ⟨_, tendsto_const_nhds⟩,
      ((est_index _).smul h.snd.snd).mono (by rates I.Mc.tends)⟩
  exact ((h.snd.fst.post (each_sc I _ hx.2.1)).mul t.energy).mono (by rates I.Mc.tends)

theorem each_h : LocEst I.calls (BCH.slow D.phaseDom) (I.Mc.w 1) (drive I).h :=
  Drive.each_h (enlarge I)

theorem extension : Extends I (drive I) := by
  refine ⟨fun j m => (reel I j m).ambient (I.nb j), rfl, ?_⟩
  rintro ⟨_, x⟩ ⟨rfl, hx⟩
  have h := bound_id I.calls ((0 : ℝ), x)
  have t : Test I (0, x) 0 (fun i y => digit I i + y.1)
      (fun _ y => (y.2.1, Tape.π y.2.2)) :=
    ⟨le_rfl, by norm_num, (bound_digit I _).add h.fst, by simpa using value_le I,
      h.snd.fst, h.snd.snd.fst.fst.snd.fst, ⟨_, tendsto_const_nhds⟩,
      h.snd.snd.snd.mono (by rates I.Mc.tends)⟩
  exact ((h.snd.snd.fst.post (each_sc I _ hx.2.1)).mul t.energy).mono (by rates I.Mc.tends)

theorem rawField (i : Call D) :
    (drive I).rawField I.Mc i = (tape I i).field (I.nb i.1) := by
  unfold Tape.field Drive.rawField
  rfl

theorem field : LocEst I.calls (BCH.slow D.phaseDom) (I.Mc.w (-0.0008))
    ((drive I).rawField I.Mc) := by
  intro x hx
  have h := bound_id I.calls x
  have hb := h.snd.fst
  have hq : Bound I.calls x 1 (fun _ z => (z.1, Tape.π z.2)) :=
    h.fst.prodMk (hb.fst.snd.fst.prodMk h.snd.snd)
  have hy := (hq.post (yaw_est I _)).smul (hb.post (each_yaw I _ hx.2.1))
  have hl := hb.post (each_lam I _ hx.2.1)
  have hp := (hl.mul (hq.post (clock_est I _))).smul (hb.post (each_prop I _ hx.2.1))
  have hs := hq.post (speed_est I _)
  refine (((hy.mono (by rates I.Mc.tends)).add (hp.mono (by rates I.Mc.tends))).prodMk
    (hs.mono (by rates I.Mc.tends))).congr ?_
  filter_upwards [(tube_post hb tendsto_const_nhds).eventually (nb_good I _ hx.2.1),
    (tube_post hq tendsto_const_nhds).eventually (good I _)] with p hb hg
  rw [rawField]
  exact Tape.field_eq hg hb (I.nb_pos _) (matches_tape I _) (gain I _)

/-! ### Verification of the flow -/

open scoped FastNormed FastBox FastBoxCLM FastCoord in
theorem advance {ι : Type} {l : Filter ι} {s : ι → NBScale D} (hs : NBScale.Valid s l)
    {p : D.NB} (hp : p ∈ D.nbDom) {x : ι → D.NB} (hx : Tendsto x l (𝓝 p))
    {T : ι → ℝ} (ht : Tendsto (fun i => (s i).lam (x i) * T i) l (𝓝 0)) :
    ∀ᶠ i in l, (s i).AdvanceOK (x i) (T i) := by
  obtain ⟨s₀, h⟩ := hs.limit
  have g := h.good p hp
  have hb := h.record.prodMk_nhds hx
  have he := ((g.reg_inputs.analyticAt.continuousAt.tendsto.comp hb).prodMk_nhds
    (g.reg_base.analyticAt.continuousAt.tendsto.comp hb))
  have ha := (Lands.of_tendsto (S := Dim.region s₀.idx) he g.inputs).advance (s := T) ht
  filter_upwards [ha.1, hs.pos, hb.eventually g.eventually_joint, h.idx] with i he hpos hg hi
  rw [← hi] at he hg
  exact ⟨hpos, hg, he⟩

def start (i : Call D) (y : ℝ × D.NPhase) :=
  (-τ I.Mc i * y.1, Tape.π y.2)

def finish (i : Call D) (y : ℝ × D.NPhase) :=
  (tape I i).pathClock (τ I.Mc i) (Tape.π y.2) y.1

theorem path_local :
    ∀ᶠ p in (ADom.local I.calls (Set.univ ×ˢ D.phaseDom)).filter,
      (tape I p.1).Good (start I p.1 p.2) ∧
      (I.nb p.1.1).AdvanceOK p.2.2.1 (finish I p.1 p.2) ∧
      ((I.ticks p.1.1).cmp p.1.2).Reg (I.prim p.1.1) (I.prim p.1.1)
        (Tape.toLoc (I.nb p.1.1) (Tape.π p.2.2)) := by
  refine ADom.eventually_local.mpr fun y hy => ?_
  rw [← tube_eq]
  have h := bound_id I.calls y
  have hx := h.snd.fst
  have hs : Bound I.calls y 1 (start I) :=
    (((est_index _).neg.mul h.fst).mono (by rates I.Mc.tends)).prodMk
      (hx.fst.snd.fst.prodMk h.snd.snd)
  let q : Q D.d := (0, Tape.π y.2)
  have ht : Tendsto (start I · y) I.calls (𝓝 q) :=
    ((by simpa only [neg_zero, zero_mul] using (tendsto_τ I.Mc).neg.mul_const y.1 :
      Tendsto (fun i => -τ I.Mc i * y.1) I.calls (𝓝 0))).prodMk_nhds tendsto_const_nhds

  have hg := (tube_post hs ht).eventually (good I q)
  have hr := (tube_post hs ht).eventually (standard I q).regular
  refine hg.and (Eventually.and ?_ hr)
  have hl := hx.post (each_lam I _ hy.2.1)
  have hb := h.fst.mul (bound_post hs ht (standard I q).seed.clock)
  have hx' : Tendsto (fun p => p.2.2.1) (tube I.calls y) (𝓝 y.2.1) := by
    rw [tube_eq]
    exact continuous_snd.fst.continuousAt.tendsto.comp tendsto_snd
  exact (advance (I.Mc.valid.reindex tendsto_fst_near) hy.2.1 hx'
    (T := fun p => finish I p.1 p.2) (tube_small (hl.mul hb) (by rates I.Mc.tends) :) :)

theorem gives : Gives I (drive I) := by
  let b := fun (i : Call D) => I.nb i.1
  let v := fun i x => (τ I.Mc i, (tape I i).field (b i) x)
  let f := fun i => (tape I i).liftedPath (b i) (τ I.Mc i)
  have hc := (Drive.extended_small (field I)).complete
  have hv : ((drive I).extended I.Mc).Rep v := by
    simpa only [rawField] using Drive.extended_rep (field I)
  have ht : ∀ᶠ p in (ADom.local I.calls D.phaseDom).filter,
      1 ∈ (analyticField (v p.1)).times (0, p.2) :=
    ((ADom.tendsto_local_map (S := D.phaseDom) (T := Set.univ ×ˢ BCH.slow D.phaseDom)
      (g := fun y => (1, 0, y)) tendsto_id
      (fun _ _ => continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      (fun _ h => ⟨trivial, rfl, h⟩)).eventually (hc.isFlowPath.defined hv) :)
  have hr : ((drive I).flow I.Mc).Rep
      (fun i x => ((analyticField (v i)).flow 1 (0, x)).2) :=
    LMap.snd_rep.comp ((hc.exp_rep hv).comp Drive.start_rep)
  filter_upwards [ht, ADom.eventually_time (K := Set.Icc 0 1) isCompact_Icc (path_local I),
    hr.rep_eq] with p ht hp hr
  obtain ⟨hg, ha, hb⟩ := hp 1 ⟨zero_le_one, le_rfl⟩
  have hpath : (analyticField (v p.1)).flow 1 (0, p.2) = f p.1 p.2 1 := by
    refine endpoint ht (Tape.lifted_zero ha.good ha.pos) ?_
    intro a ha
    obtain ⟨hg, ha, _⟩ := hp a ha
    exact (Tape.path_hasDerivAt ha hg (matches_tape I _) (gain I _) :)
  rw [LMap.rep, hr, hpath]
  exact (Tape.lifted_one rfl ha hb hg.solved (gain I _) :)

/-! ### Calibration of samples -/

namespace Samples
open Cal

def N (i : Call D) : ℝ := I.N i.1

theorem N_big : N I =O[I.calls] I.Mc.w 0.00001 := by
  have := I.strong
  refine IsBigO.trans (g := fun i => scaleL i.1.1 ^ k.lo 31400 + 1)
    (big_of_le ?_) (by rates (large I))
  filter_upwards [(rows I).eventually I.sound] with i h
  constructor
  · exact Nat.cast_nonneg _
  · rw [N, Rig.N, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left h.book.short _

variable (r : ℚ)

/-- Restrict to the fixed time and offset (allowing also an offset path). -/
def query (i : Call D) (a : Alpha) (z : D.Z) : Q D.d := (r * τ I.Mc i, a, z)

def body (z : D.Z) (i : Call D) (a : Alpha) : ℝ :=
  N I i * (tape I i).energy (query I r i a z)

section Slice

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : F} {u : F → R D.d}

theorem time : Tendsto (fun i => (r : ℝ) * τ I.Mc i) I.calls (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_τ I.Mc).const_mul (r : ℝ)

theorem slice (h : AnalyticAt ℝ u p) :
    Bound I.calls p 1 (fun i y => query I r i (u y).1 (u y).2) :=
  (AEst.const pos_one ((time I r).isBigO_one ℝ)).prodMk
    (.fixed h tendsto_const_nhds)

theorem good_slice (h : AnalyticAt ℝ u p) :
    ∀ᶠ x in tube I.calls p, (tape I x.1).Good (query I r x.1 (u x.2).1 (u x.2).2) :=
  (tube_post (slice I r h)
    ((time I r).prodMk_nhds tendsto_const_nhds)).eventually (good I _)

theorem bound_slice (h : AnalyticAt ℝ u p)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Call D → Q D.d → G} {w}
    (hf : ∀ q, Bound I.calls q w f) :
    Bound I.calls p w (fun i y => f i (query I r i (u y).1 (u y).2)) :=
  bound_post (slice I r h) ((time I r).prodMk_nhds tendsto_const_nhds) (hf _)

end Slice

def page (z : D.Z) : AlphaGerm I.calls ℝ :=
  AGerm.safe (body I r z)

theorem at_offset (a : Alpha) (z : D.Z) :
    AnalyticAt ℝ (fun x => (x, z)) a :=
  analyticAt_id.prod analyticAt_const

theorem body_est (z : D.Z) :
    LocEst I.calls Set.univ (I.Mc.w 0.0001) (body I r z) :=
  fun a _ => ((AEst.const pos_one (N_big I)).mul
    (bound_slice I r (at_offset a z) (energy_est I))).mono (by rates I.Mc.tends)

theorem page_rep (z : D.Z) : (page I r z).Rep (body I r z) :=
  (body_est I r z).safe_rep

theorem sample_eq (z : D.Z) :
    AGerm.const (N I) * (drive I).sample I.Mc r z =
      I.Mc.valid.sc * NB.lift D (page I r z) :=
  ((AGerm.const_rep (N I)).mul (Drive.sample_rep _ (each_h I) r z)).eq
    (I.Mc.valid.sc_rep.mul ((page_rep I r z).lift D))
    (.of_forall fun _ => mul_left_comm ..)

theorem at_zero :
    ∀ᶠ p in (ADom.local I.calls (Set.univ : Set Alpha)).filter,
      (tape I p.1).Good (query I r p.1 p.2 0) := by
  refine ADom.eventually_local.mpr fun a _ => ?_
  rw [← tube_eq]
  exact good_slice I r (at_offset a 0)

/-- Calibration derivative and duration read off the yaw and clock velocities. -/
theorem delta_rep : (I.Mc.valid.delta (page I r 0)).Rep
    (fun i a => N I i * (tape I i).yaw (query I r i a 0)) := by
  refine (I.Mc.valid.delta_rep (page_rep I r 0)).congr ?_
  filter_upwards [at_zero I r] with ⟨i, a⟩ h
  let c := tape I i
  let t := (r : ℝ) * τ I.Mc i
  change c.Good (t, a, 0) at h
  change fderiv ℝ (fun u => N I i * c.energy (t, u, 0)) a (c.ell⁻¹, 0) =
    N I i * c.yaw (t, a, 0)
  fd lhs [h.solved.analytic]
  have hp : 0 < c.ell := (I.nb_pos _).ell
  rw [h.d_energy (gain I i) _ _ rfl]
  simp [hp.ne']

theorem duration_rep : (I.Mc.duration (page I r 0)).Rep
    (fun i a => N I i * (tape I i).clock (query I r i a 0)) := by
  refine ((I.Mc.valid.j_rep.mul (delta_rep I r)).sub (page_rep I r 0)).congr ?_
  filter_upwards [at_zero I r] with ⟨i, a⟩ h
  let c := tape I i
  let t := (r : ℝ) * τ I.Mc i
  change c.Good (t, a, 0) at h
  change c.j a * (N I i * c.yaw (t, a, 0)) - (N I i * c.energy (t, a, 0)) =
    N I i * c.clock (t, a, 0)
  rw [h.clock_eq (gain I i)]
  simp only [map_zero]
  ring

theorem discrepancy {f : Call D → Q D.d → ℝ} {a : AlphaGerm I.calls ℝ} {w}
    (ha : a.Rep (fun i x => N I i * f i (query I r i x 0)))
    (hf : ∀ p, Bound I.calls p (I.Mc.w (-0.999)) (fun i x => f i x - w i)) :
    GEst (I.Mc.w (-0.998)) (a - AGerm.const (N I * w)) :=
  (ha.sub (AGerm.const_rep _)).gest fun x _ =>
    (((AEst.const pos_one (N_big I)).mul
      (bound_slice I r (at_offset x 0) hf)).mono (by rates I.Mc.tends)).congr
        (.of_forall fun _ => (mul_sub ..).symm)

theorem aligned :
    I.Mc.Aligned (N I) 0 (I.Mc.valid.sc * NB.lift D (page I r 0)) := by
  refine ⟨_, _, Model.BaseInfo.of_lift ?_ ?_, ?_, ?_, ?_⟩
  · exact (body_est I r 0).gest
  · exact (delta_rep I r).gest fun x _ =>
      ((AEst.const pos_one (N_big I)).mul
        (bound_slice I r (at_offset x 0) (yaw_est I))).mono (by rates I.Mc.tends)
  · exact Close.of_small (discrepancy I r (delta_rep I r) (yaw_error I)) (by rates I.Mc.tends)
  · have h : I.Mc.w (-0.998) =o[I.calls] (1 : Call D → ℝ) := by rates I.Mc.tends
    exact Close.of_small (discrepancy I r (duration_rep I r) (clock_error I))
      (h.trans_isBigO I.Mc.omega_lower)
  · intro m _
    rw [Pi.zero_apply, zero_smul, AGerm.const_zero, sub_zero]
    exact Close.zero

/-! #### Offset variation -/

variable (z : D.Z)

def slope (i : Call D) (y : Alpha × ℝ) :=
  N I i * omega ((tape I i).speed (query I r i y.1 (y.2 • z)) - I.Mc.V i y.1) z

def area (i : Call D) (x : Alpha) :=
  ∫ t in (0 : ℝ)..1, slope I r z i (x, t)

def residual : AlphaGerm I.calls ℝ :=
  AGerm.safe (area I r z)

theorem path (p : Alpha × ℝ) :
    AnalyticAt ℝ (fun y => (y.1, y.2 • z)) p :=
  analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)

theorem slope_est (p : Alpha × ℝ) :
    Bound I.calls p (I.Mc.w (-0.0013)) (slope I r z) :=
  ((AEst.const pos_one (N_big I)).mul
    (AEst.bilin omega (bound_slice I r (path z p) (speed_error I)) (bound_const z))).mono
    (by rates I.Mc.tends)

theorem area_est :
    LocEst I.calls Set.univ (I.Mc.w (-0.0013)) (area I r z) :=
  fun _ _ => aEst_intervalIntegral fun _ _ => slope_est I r z _

theorem residual_rep : (residual I r z).Rep (area I r z) :=
  (area_est I r z).safe_rep

def error (i : Call D) (x : Alpha) (s : ℝ) :=
  body I r (s • z) i x - s * (tape I i).act x * (N I i * omega (I.Mc.V i x) z)

theorem error_deriv (i : Call D) (x : Alpha) (s : ℝ)
    (h : (tape I i).Good (query I r i x (s • z))) :
    HasDerivAt (error I r z i x) ((tape I i).act x * slope I r z i (x, s)) s := by
  unfold error body query
  unfold query at h
  cd [h.solved.analytic]
  rw [one_smul, h.d_energy (gain I i) _ _ rfl]
  simp only [slope, query, Prod.fst_zero, mul_zero, map_zero, map_sub, sub_apply]
  ring

theorem area_identity :
    ∀ᶠ p in (ADom.local I.calls (Set.univ : Set Alpha)).filter,
      (tape I p.1).act p.2 * area I r z p.1 p.2 =
      error I r z p.1 p.2 1 - error I r z p.1 p.2 0 := by
  have h : ∀ᶠ p in (ADom.local I.calls (Set.univ ×ˢ Set.univ)).filter,
      (tape I p.1).Good (query I r p.1 p.2.2 ((p.2.1 : ℝ) • z)) ∧
      AnalyticAt ℝ (slope I r z p.1) (p.2.2, p.2.1) := by
    refine ADom.eventually_local.mpr fun y _ => ?_
    have ht : Tendsto (fun p => (p.1, p.2.2, p.2.1)) (I.calls ×ˢ 𝓝 y)
        (tube I.calls (y.2, y.1)) := by
      rw [tube_eq]
      exact tendsto_fst.prodMk ((continuous_snd.prodMk continuous_fst).continuousAt.tendsto.comp
        tendsto_snd)
    exact ht.eventually ((good_slice I r (path z _)).and (slope_est I r z _).analyticAt)
  filter_upwards [ADom.eventually_time (K := Set.uIcc 0 1) isCompact_uIcc h] with p hp
  rw [area, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => error_deriv I r z _ _ _ (hp t ht).1)
    (ContinuousOn.intervalIntegrable fun t ht => ?_)
  exact (continuousAt_const.mul ((hp t ht).2.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

theorem page_sub :
    NB.lift D (page I r z) - NB.lift D (page I r 0) =
      NB.lift D I.Mc.actionGerm.val *
        (NB.lift D (residual I r z) + AGerm.const (N I) * Model.marker I.Mc z) := by
  refine (((page_rep I r z).lift D).sub ((page_rep I r 0).lift D)).eq
    ((I.Mc.action_rep.lift D).mul (((residual_rep I r z).lift D).add
      ((AGerm.const_rep _).mul (Model.marker_rep _ z)))) ?_
  have ht := ADom.tendsto_local_map (l := I.calls) (g := ⇑(NB.projAlpha D))
    (S := D.nbDom) (T := Set.univ) tendsto_id
    (fun _ _ => (NB.projAlpha D).continuous.continuousAt) (Set.mapsTo_univ ..)
  filter_upwards [ht.eventually (area_identity I r z)] with ⟨i, p⟩ hp
  let x := p.alpha
  change body I r z i x - body I r 0 i x = (tape I i).act x *
    (area I r z i x + N I i * omega (I.Mc.V i x) z)
  change (tape I i).act x * area I r z i x =
    error I r z i x 1 - error I r z i x 0 at hp
  rw [mul_add, hp]
  simp only [error, one_smul, zero_smul]
  ring

theorem quality : Model.Quality I.Mc (N I) 0
    (fun z => AGerm.const (N I) * (drive I).sample I.Mc r z) := by
  simp_rw [sample_eq]
  refine ⟨aligned I r, fun z => ?_⟩
  rw [← mul_sub, page_sub, ← mul_assoc I.Mc.valid.sc, ← I.Mc.s_sq,
    ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, add_sub_cancel_right]
  exact .of_lift (area_est I r z).gest

end Samples

theorem drive_good :
    let N : Call D → ℝ := fun i => I.N i.1
    (drive I).Good I.Mc N N 0 :=
  ⟨enlarge I, field I, Samples.quality I⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid

/-!
## Prediction

We need prediction of the generating Hamiltonian, not of all velocity
readouts. Given prediction of the comparison on the specified tube,
this is just cheap fixed point solution and substitution in a formula.
For rates we organize it as follows:

* Split knob choices between requested and supplied prediction rates.
* At a fixed knob choice, collect all data of the prediction test
  in a `Trial`. We have bounded NC vectors and small analytic bounds
  over the test context.
* On families of trials, use the cheap calculus. The small analytic
  bounds use power savings fixed in the early knobs, so we can use
  fixed-point prediction even without uniform constants.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid
open Filter Asymptotics Topology NC CE Two Final
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore

/-! ### Cheap fixed point from fiberwise smallness -/

variable {κ : Type}

section
variable {B F ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cheap_fix {S : Late κ ι} [CompleteSpace F] [Coord F]
    {x : ι → B} {f : ι → B × F → F} {d : ℝ} (hd : d < 0)
    (he : ∀ k, AEst (S.fiber k) (fun i => (x i, 0)) 1 f (fun i => S.L i ^ d))
    (hs : ∀ z, Cheap S z → (∀ᶠ i in S.l, ‖z i‖ ≤ 1) → Cheap S (fun i => f i (x i, z i))) :
    let y := fun i => rootNear (fun a => a - f i (x i, a)) 0
    Cheap S y ∧ ∀ᶠ i in S.l, ‖y i‖ ≤ 1 := by
  intro y
  let r := fun i => S.L i ^ (d / 4)
  let v := fun i => S.L i ^ (d / 2)
  have ht : d / 4 < 0 := by linarith
  have h : AEst S.l (fun i => (x i, 0)) r f v := by
    refine Late.aEst_of_fiber_pow (m := d) ?_ ht (by linarith)
    simpa only [Real.rpow_zero] using! (Eventually.of_forall (f := S.outer) he)
  have hvr : v =o[S.l] r := by rates S.tendsto_L [hd]
  have unit (z : ι → F) (hz : (fun i => z i - 0) =o[S.l] r) :
      ∀ᶠ i in S.l, ‖z i‖ ≤ 1 := by
    simp only [sub_zero] at hz
    have h' : z =o[S.l] (1 : ι → ℝ) := hz.trans (by rates S.tendsto_L [hd])
    simpa only [Pi.one_apply, norm_one, mul_one] using h'.bound zero_lt_one
  obtain ⟨ha, hb, _⟩ := h.fix_small hvr
  have hy : (fun i => y i - 0) =o[S.l] r := by
    simp only [sub_zero]
    exact ha.isBigO.trans_isLittleO hvr
  have hf : AMov S.l (fun _ => 0) r (fun i a => f i (x i, a)) v :=
    (h.comp_mov ((AMov.const h.pos x).prodMk (.id h.pos))).mov
  refine ⟨Cheap.fixed hf (.rpow _) ht (by rates S.tendsto_L) hy ?_ .zero
    (fun z hz hz' => hs z hz (unit z hz')), unit _ hy⟩
  exact ((tendsto_center_near h.pos).eventually hb).mono fun _ e => e.symm

def BoundedNC [Coord F] (C : Ctx ι) (x : ι → F) :=
  RunsR .nc C x ∧ x =O[C.l] (1 : ι → ℝ)

end

/-! ### Single prediction tests -/

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

structure Trial (E : CB.Engine A) (k : Knobs) where
  I : Rig E k
  e : GermTrial I.ctx (BCH.slow D.phaseDom)

namespace Trial

variable (t : Trial E k)

def result (b : t.e.β) := (drive t.I).h (t.e.i b) (t.e.x b)

def Pass : Prop :=
  Approx (.rate (k.lo 27000)) t.e.T (k.hi 27000) t.result

def row (b : t.e.β) := (t.e.i b).1
def word (b : t.e.β) := ((t.e.i b).1.2, (t.e.i b).2)
def base (b : t.e.β) := (t.e.x b).2.1

theorem row_ext : Ext t.I.C t.e.T t.row :=
  (Mask.callCtx_ext ..).trans t.e.ext

theorem big : Tendsto t.e.T.n t.e.l atTop := t.I.n_top.comp t.row_ext.tendsto

theorem runs_word : Runs .nc t.e.T t.word :=
  t.I.runs_call.lift t.e.ext

def q (b : t.e.β) : Q D.d := ((t.e.x b).1, Tape.π (t.e.x b).2)
def alpha (b : t.e.β) := (t.q b).2.1
def raw (b : t.e.β) := (t.I.nb (t.row b)).raw (t.alpha b)
def sc (b : t.e.β) := (t.I.nb (t.row b)).sc (t.base b)
def c (b : t.e.β) := tape t.I (t.e.i b)

theorem lands_base : Lands t.base t.e.l D.nbDom :=
  t.e.lands.map (f := fun x => x.2.1) (fun _ _ => continuousAt_snd.fst) (fun _ h => h.2.1)

theorem lands_q : Lands t.q t.e.l Set.univ :=
  t.e.lands.map (f := fun x => (x.1, Tape.π x.2))
    (fun _ _ => continuousAt_fst.prodMk
      (continuousAt_snd.fst.fst.snd.fst.prodMk continuousAt_snd.snd)) (Set.mapsTo_univ ..)

theorem lands_alpha : Lands t.alpha t.e.l Set.univ :=
  t.lands_q.map (f := fun y => y.2.1) (fun _ _ => continuousAt_snd.fst) (Set.mapsTo_univ ..)

theorem bounded_q : BoundedNC t.e.T t.q :=
  ⟨t.e.arg.fst.pair (t.e.arg.snd.fst.fst.snd.fst.pair t.e.arg.snd.snd),
    t.lands_q.isBigO_one⟩

theorem precise : NBScale.Precise t.e.T (fun b => t.I.nb (t.row b)) :=
  t.I.precise.reindex t.row_ext

theorem bounded_raw : BoundedNC t.e.T t.raw :=
  ⟨t.precise.runs_raw t.bounded_q.1.snd.fst,
    (LocEst.move (fun a _ => t.I.raw_est a) t.row_ext.tendsto t.lands_alpha).isBigO⟩

theorem bounded_sc : BoundedNC t.e.T t.sc :=
  ⟨t.precise.runs_sc (t.I.nb_valid.reindex t.row_ext.tendsto) t.lands_base t.e.arg.snd.fst,
    (LocEst.move (each_sc t.I) t.e.tends t.lands_base).isBigO⟩

theorem bounded_act : BoundedNC t.e.T (fun b => (t.c b).act (t.alpha b)) :=
  ⟨t.I.runs_action t.row_ext t.lands_alpha t.bounded_q.1.snd.fst,
    (LocEst.move (w := 1) (fun q _ => (standard t.I q).action.mono (by rates t.I.Mc.tends))
      t.e.tends t.lands_q).isBigO⟩

theorem runs_gain : RunsR .nc t.e.T (fun b => (t.c b).gain) :=
  t.I.runs_time.lift t.e.ext

theorem weight (u : ℝ) :
    t.I.Mc.w u ∘ t.e.i = fun b => scaleL (t.e.T.n b) ^ (k.A * u) := by
  funext b
  rw [Real.rpow_mul (scaleL.pos _).le]
  rfl

theorem gain_bound (b) :
    ‖(t.c b).gain‖ ≤ scaleL (t.e.T.n b) ^ (k.A * 0.0005) := by
  have e := congrFun (t.weight 0.0005) b
  dsimp only at e
  rw [← e]
  change ‖(t.I.Mc.X (t.e.i b) ^ (-0.0005 : ℝ))⁻¹‖ ≤ _
  have hp := t.I.Mc.pos (t.e.i b)
  rw [Real.rpow_neg hp.le, inv_inv,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
  exact le_rfl

theorem step : AEst t.e.l (fun b => (t.q b, 0)) 1 (fun b z => (t.c b).step z.1 z.2)
    (fun b => scaleL (t.e.T.n b) ^ (k.A * -0.0005)) := by
  have e : LocEst t.I.calls (Set.univ ×ˢ {0}) (t.I.Mc.w (-0.0005))
      (fun i z => (tape t.I i).step z.1 z.2) := by
    rintro ⟨q, _⟩ ⟨-, rfl⟩
    exact (standard t.I q).step
  rw [← t.weight]
  exact e.move t.e.tends (t.lands_q.prodMk
    (Lands.of_tendsto tendsto_const_nhds (Set.mem_singleton 0)))

def loc (b : t.e.β) (z : D.Z) : Loc D.d :=
  (t.raw b, pairsPC _ ((t.q b).2.2 + z))

def read (b : t.e.β) (z : D.Z) :=
  readout (t.I.prim (t.row b)) ((t.I.ticks (t.row b)).cmp (t.e.i b).2) (t.loc b z)

theorem valid :
    ∀ᶠ b in t.e.l, Tick.Valid k t.I.setup t.I.code (t.row b).1 (t.word b) :=
  (t.row_ext.tendsto.eventually t.I.settings).and (t.e.tends.eventually Mask.calls_valid)

theorem domain {z : t.e.β → D.Z} (hz : ∀ᶠ b in t.e.l, ‖z b‖ ≤ 1) :
    ∀ᶠ b in t.e.l, t.loc b (z b) ∈ Tick.cmpDom k (t.row b).1 (t.I.nb (t.row b)).center := by
  have h : ∀ᶠ p in (ADom.local t.I.calls (Set.univ : Set (Q D.d))).filter,
      Tape.toLoc (t.I.nb p.1.1) p.2.2 ∈ Tick.cmpDom k p.1.1.1 (t.I.nb p.1.1).center := by
    refine ADom.eventually_local.mpr fun q _ => ?_
    rw [← tube_eq]
    exact (standard t.I q).domain
  have hl := t.lands_q.prodMk (Lands.of_mem (x := z) (isCompact_closedBall 0 1)
    (by simpa using hz))
  have hg := hl.map (f := fun p => (p.1.1, p.1.2.1, p.1.2.2 + p.2))
    (fun _ _ => continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk
      (continuousAt_fst.snd.snd.add continuousAt_snd))) (Set.mapsTo_univ ..)
  exact (hg.tendsto_local t.e.tends).eventually h

end Trial

/-! ### Families -/

section
variable {ι : Type} {S : Late κ ι}

theorem cheap_half {x : ι → ℝ} (h : Cheap S x) : Cheap S (fun i => x i / 2) :=
  h.div (by nc) (.const (by norm_num))

theorem cheap_omega {d : ℕ} {x y : ι → Pairs d ℝ} (hx : Cheap S x) (hy : Cheap S y) :
    Cheap S (fun i => omega (x i) (y i)) := by
  change Cheap S (fun i => Pairs.bracket (x i) (y i))
  simp only [Pairs.bracket_apply, Pairs.pq_apply]
  exact Cheap.sub (Cheap.sum fun i _ => (hy.apply (.inr i)).mul (hx.apply (.inl i)))
    (Cheap.sum fun i _ => (hx.apply (.inr i)).mul (hy.apply (.inl i)))

end

abbrev Batch (E : CB.Engine A) := SplitBatch 27001 (Trial E)

namespace Batch

variable (B : Batch E κ)

def J : Late.Family κ where
  α i := (B.t i).e.β
  C i := (B.t i).e.T
  big i := (B.t i).big
  outer := B.o.l
  diag := B.o.diag

abbrev ι := Sigma B.J.α
abbrev S := B.J.late

def q (i : B.ι) := (B.t i.1).q i.2
def c (i : B.ι) := (B.t i.1).c i.2

theorem cheap_q : Cheap B.S B.q := Late.Family.cheap_bounded fun i => (B.t i).bounded_q

theorem cheap_raw : Cheap B.S (fun i => (B.t i.1).raw i.2) :=
  Late.Family.cheap_bounded fun i => (B.t i).bounded_raw

theorem cheap_gain : Cheap B.S (fun i => (B.c i).gain) := by
  refine .of_nc ?_ (.of_forall fun i => B.J.runsR_iff.mpr (B.t i).runs_gain)
  exact ⟨B.early.A * 0.0005, .of_forall fun i => (B.t i.1).gain_bound i.2⟩

theorem free_word : Free B.S (fun i => (B.t i.1).word i.2) :=
  .of_nc (.of_forall fun i => B.J.runs_iff.mpr (B.t i).runs_word)

theorem cheap_read {z : B.ι → D.Z} (hz : Cheap B.S z) (hu : ∀ᶠ i in B.S.l, ‖z i‖ ≤ 1) :
    Cheap B.S (fun i => (B.t i.1).read i.2 (z i)) := by
  have hl : Cheap B.S (fun i => (B.t i.1).loc i.2 (z i)) :=
    B.cheap_raw.pair (B.cheap_q.snd.snd.add hz).pairsPC
  refine cheap_of_predict (.of_forall fun i => (B.t i).I.family.predict.cmp)
    (fun ε h => (B.low (by decide)).eventually (ge_mem_nhds (mul_pos h one_pos)))
    (B.high (by decide)) B.free_word hl ?_
  refine B.J.eventually_l.mpr ((B.J.eventually_l.mp hu).mono fun i hi => ?_)
  filter_upwards [(B.t i).valid, (B.t i).domain (z := fun b => z ⟨i, b⟩) hi] with b hv hd
  exact ⟨hv, hd, rfl⟩

theorem cheap_D {z : B.ι → D.Z} (hz : Cheap B.S z) (hu : ∀ᶠ i in B.S.l, ‖z i‖ ≤ 1) :
    Cheap B.S (fun i => (B.c i).D ((B.q i).2.1, (B.q i).2.2 + z i)) :=
  (B.cheap_read hz hu).fst.pairsPC_symm.sub (B.cheap_q.snd.snd.add hz)

theorem cheap_correction :
    let y := fun i => (B.c i).correction (B.q i)
    Cheap B.S y ∧ ∀ᶠ i in B.S.l, ‖y i‖ ≤ 1 := by
  have hd : B.early.A * -0.0005 < 0 := mul_neg_of_pos_of_neg (B.early.lo_pos _) (by norm_num)
  refine cheap_fix (S := B.S) (f := fun i w => (B.c i).step w.1 w.2) (x := B.q) hd ?_ ?_
  · intro i
    obtain ⟨hp, hb⟩ := (B.t i).step
    exact ⟨hp, hb⟩
  · intro z hz hu
    exact (cheap_half (Cheap.one.add (B.cheap_gain.mul B.cheap_q.fst))).neg.smul (B.cheap_D hz hu)

theorem cheap_result : Cheap B.S (fun i => (B.t i.1).result i.2) := by
  have sc : Cheap B.S (fun i => (B.t i.1).sc i.2) := Late.Family.cheap_bounded fun i => (B.t i).bounded_sc
  have act : Cheap B.S (fun i => (B.c i).act (B.q i).2.1) :=
    Late.Family.cheap_bounded fun i => (B.t i).bounded_act
  obtain ⟨hy, hu⟩ := B.cheap_correction
  have h := (B.cheap_read hy hu).snd
  have hyaw := B.cheap_raw.fst.mul h.snd
  have hw := cheap_omega (B.cheap_D hy hu) B.cheap_q.snd.snd
  exact sc.mul ((hyaw.sub (h.fst.add hyaw)).add (act.mul (cheap_half hw)))

theorem passes : ∀ᶠ i in B.o.l, (B.t i).Pass :=
  (B.cheap_result.approx _ (B.early.lo_pos 27000) (B.early.hi 27000)).mono fun _ h =>
    (B.J.approx_iff.mp h).rate_mono (mul_one _).le

end Batch

/-! ### Conclusion -/

theorem eventually_pass (E : CB.Engine A) :
    ∀ᶠ k in hierarchy, ∀ t : Trial E k, t.Pass := by
  exact hierarchy_test 27001 fun _ B => Batch.passes B

public theorem spec : Spec := by
  intro D A E
  filter_upwards [eventually_pass E] with k hk I
  refine ⟨drive I, drive_good I, gives I, extension I, ?_⟩
  intro t
  refine Approx.congr (hk ⟨I, t⟩) ?_
  have h := (Drive.germ_rep (each_h I)).rep_eq
  exact ((t.lands.tendsto_local t.tends).eventually h).mono fun _ => Eq.symm

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid
