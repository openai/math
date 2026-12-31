module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Image
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Forecast
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.ODE.CompleteFlow.Definition
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.BiotTransfer.SmoothTransfer
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Flow.Representation


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer.Press

open Analysis.AsymptoticField Set Function Filter
open Transfer Event Slot
open scoped FastCol FastVector Topology ContDiff

open Slab Tape Weather
open Metric

/-- First chart and the printed vorticities. -/
class Lead where
  stencil : ℕ → ℝ → R3 → R3
  vort : ℕ → ℝ → R3 → R3
  varied : ℕ → ℝ → R3 → R3

export Lead (stencil vort varied)

/-- Second chart and the printed weight and tangent. -/
class Foil where
  path : ℕ → ℝ → R3 → R3
  weight : ℕ → ℝ → R3 → ℝ
  tangent : ℕ → ℝ → R3 → R3

export Foil (path weight tangent)

section

wvariable Lead Foil VelSeq Weather Nominal Event Slab Tape PreludeSeq

abbrev spanR (i : ℕ) := Icc (plans i).launch (tempos i).last
abbrev pages (i : ℕ) : Body := ⟨vort i, varied i, weight i, tangent i, path i⟩
abbrev velocity (i : ℕ) := field (vels i) (v i)

abbrev belt := spanC ×ˢ (univ : Set AsymptoticVector3)
abbrev band := tube Nominal.launch last sheet

structure Induced (f b : ℝ → R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry b)
  formula : ∀ s, b s = biotSavart 0 (f s)
  div : ∀ s x, coordDivergence (b s) x = 0
  curl_eq : ∀ s, curl (b s) = f s
  bounded : ∀ a u, ∃ M, ∀ s ∈ Icc a u, ∀ x, ‖b s x‖ ≤ M

structure First (i : ℕ) : Prop where
  base : VecPrint (stencil i) 2.25 (baseRep i) (vort i)
  variation : VecPrint (stencil i) 6.25 (varRep i) (varied i)
  induced : Induced (vort i) (vels i).b
  induced1 : Induced (varied i) (vels i).b1
  flow : CompleteVelocity ∞ (velocity i) univ ∧ ContDiff ℝ ∞ (uncurry (velocity i))

class Primed : Prop where
  stencil : ImageRep Nominal.launch last sheet Lead.stencil
  base : SV vort (fun t => (body t).ω) belt
  variation : SV varied omega1 belt
  first : Ev i, First i

def needle (d : R3 → ℝ) (q : R3) := d q • (unitVec 1 : R3)

structure Second (i : ℕ) : Prop where
  profile : ScalPrint (path i) 6.25 (fun _ => pieceRep i) (weight i)
  tension : VecPrint (path i) 9 (fun _ => needle (clockRep i)) (tangent i)
  motion (s q) : HasDerivAt (path i · q) (velocity i s (path i s q)) s

class Printed : Prop where
  envelope : ImageRep Nominal.launch last sheet path
  profile : SS weight (fun t => (body t).a) belt
  tension : SV tangent (fun t => (body t).W) band
  second : Ev i, Second i

end

/-! ## Geometry -/

lemma slab_le {r d : ℝ} (h : r ≤ d) : slab r ⊆ slab d :=
  fun _ hq => lt_of_lt_of_le hq h

section
variable [Scale]

variable [Params] [Capacity] [Nominal]

lemma gap [Proper] : Nominal.launch < last :=
  launch_lt_one.trans one_lt_last

variable [Slab]

omit [Params] in
lemma band_sub : band ⊆ belt :=
  fun _ h => ⟨h.1, trivial⟩

variable [Event] [ChartNote] {t : 𝓡} {q : AsymptoticVector3}

lemma tangent_ne (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    (body t).W (sheet t q) ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr (Real.exp_pos _)).trans_le (ChartNote.lower _ ht _ hq))

wvariable Foundation

lemma clearance (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    Slot.clearance t (sheet t q) :=
  Foundation.support t ht _ <| Or.inl fun h => tangent_ne ht hq
    (congrArg (fun z : AsymptoticVector3 × AsymptoticVector3 × 𝓡 => z.2.1) h)

wvariable WeatherLaw

lemma incident_eq (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    vc t (sheet t q) = ambient t (sheet t q) :=
  WeatherLaw.agree _ ht _ (clearance ht hq)

lemma band_incident : SV v ambient band := by
  refine (WeatherLaw.sm.mono band_sub).congr ?_
  rintro ⟨s, x⟩ ⟨hs, q, hq, he⟩
  change sheet s q = x at he
  subst x
  exact (incident_eq hs (cslab_mono (by norm_num) hq)).symm

end

/-! ## Print the vorticities -/

private lemma complete [Params] [Capacity] {u : Regime} {m : Prelude} {p : Ports} {inc f b}
    (hv : Prescribed u m p inc) (hb : Induced f b) :
    CompleteVelocity ∞ (inc + b) univ ∧ ContDiff ℝ ∞ (uncurry (inc + b)) := by
  have h := hv.smooth.add hb.smooth
  refine ⟨CompleteVelocity.of_bound (by simp) le_rfl ordConnected_univ (cxOn_of_contDiff h) ?_, h⟩
  obtain ⟨r, hr⟩ := hv.support
  intro s t _ _
  obtain ⟨M, hM⟩ := hb.bounded (s ⊓ t) (s ⊔ t)
  have K : IsCompact (uIcc s t ×ˢ closedBall (0 : R3) r) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨N, hN⟩ := K.exists_bound_of_continuousOn hv.smooth.continuous.continuousOn
  refine ⟨max 0 N + M, fun t ht x =>
    (norm_add_le _ _).trans (add_le_add ?_ (hM _ ht x))⟩
  by_cases hz : inc t x = 0
  · exact le_max_of_le_left (by rw [hz, norm_zero])
  exact le_max_of_le_right (hN (t, x) ⟨ht, mem_closedBall_zero_iff.mpr (hr _ _ hz)⟩)

section
wvariable ChartNote

lemma board_subset : spanC ×ˢ cslab 9.5 ⊆ Slab.span ×ˢ cslab 10 :=
  prod_mono ChartNote.inside (cslab_mono (by norm_num))

lemma can_print {s : 𝓡} (hs : s ∈ spanC) {x}
    (hx : (body s).ω x ≠ 0 ∨ (body s).a x ≠ 0 ∨ omega1 s x ≠ 0) :
    x ∈ sheet s '' cslab 9.5 :=
  image_mono (cslab_mono (by norm_num)) (ChartNote.support _ hs _ hx)

variable [KernelTheory] [NearlyInternal.ColKernelTheory]

private lemma vortex
    {Z} (hZ : ImageRep Nominal.launch last sheet Z)
    {d : ℝ} (hpoly : Ev i, ∀ s, ∀ q ∈ slab 9.5, ‖Z i s q‖ ≤ scalePower d i)
    {r : ℝ} (hr : r ≤ 9)
    {F} (hf : Ev i, Ink r (F i) ∧ ∀ s q, coordDivergence (F i s) q = 0)
    {G} (hg : SV F G (Slab.span ×ˢ cslab 10))
    {W} (he : ∀ s ∈ spanC, ∀ q ∈ cslab 10, draw (sheet s) (W s) q = G s q)
    (hw : ∀ s ∈ spanC, ∀ x, W s x ≠ 0 → x ∈ sheet s '' cslab 9.5) :
    ∃ w b, SV w W belt ∧ SV b (fun s => NearlyInternal.cBs (W s)) belt ∧
      Ev i, VecPrint (Z i) r (F i) (w i) ∧ Induced (w i) (b i) := by

  obtain ⟨w, h⟩ := holds_exists.mp <| (hZ.image.and hf).mono fun _ ⟨a, b, c⟩ =>
    a.vector hr b c
  have rep : SV w W belt := hZ.vec_rep hr h
    ((hg.mono board_subset).congr (fun _ hp => he _ hp.1 _ (board_subset hp).2)) hw
  have hc : Ev i, NearlyInternal.BiotTransfer.Data (w i) (scalePower d i) := by
    filter_upwards [h, hpoly] with i h hpoly
    refine ⟨h.smooth, fun s x hx => ?_⟩
    obtain ⟨q, hq, _, rfl⟩ := h.support s x (subset_tsupport _ hx)
    exact mem_closedBall_zero_iff.mpr (hpoly _ _ ((hq.trans hr).trans_lt (by norm_num)))
  refine ⟨w, _, rep, NearlyInternal.BiotTransfer.smooth rep hc, ?_⟩
  filter_upwards [h, hc] with i hi c
  have h1 s := (c.slice s).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  exact ⟨hi, c.smooth_biotSavart, fun _ => rfl,
    fun s x => congrFun (coordDivergence_biotSavart (h1 s) (.inr (c.compact s))) x,
    fun s => curl_biotSavart_solenoidal (h1 s) (c.compact s)
      (funext (hi.div s)), c.bounded_biotSavart⟩

wvariable Proper SlabLaw TapeLaw WeatherLaw Foundation

theorem prime :
    ∃ (_ : Lead) (_ : VelSeq), Primed ∧ VelRep := by
  obtain ⟨Z, hZ, d, hp⟩ := SlabLaw.chart.globalize gap ChartNote.inside TapeLaw.sheetR
    (TapeLaw.ready.mono fun _ h => h.sheetR)
  obtain ⟨w, b, hw, hb, h⟩ := vortex hZ hp (by norm_num)
    (TapeLaw.ready.mono fun _ h => ⟨h.base, h.base_div⟩)
    TapeLaw.base ChartNote.base (fun _ hs _ hn => can_print hs (.inl hn))
  obtain ⟨w', b', hw', hb', h'⟩ := vortex hZ hp (by norm_num)
    (TapeLaw.ready.mono fun _ h => ⟨h.variation, h.variation_div⟩)
    TapeLaw.variation ChartNote.variation (fun _ hs _ hn => can_print hs (.inr (.inr hn)))
  let lead : Lead := ⟨Z, w, w'⟩
  let vs : VelSeq := ⟨fun i => ⟨b i, b' i⟩⟩
  refine ⟨lead, vs, ⟨hZ, hw, hw', ?_⟩, hb, ?_,
    h.mono (fun _ hi => hi.2.smooth), h'.mono (fun _ hi => hi.2.smooth)⟩
  · filter_upwards [h, h', WeatherLaw.real] with i hi hi' hv
    exact ⟨hi.1, hi'.1, hi.2, hi'.2, complete hv hi.2⟩
  · exact hb'.congr fun _ ht => congrFun
      (Foundation.equations.induced _ (Foundation.interval ht.1)) _

end

/-! ## The second chart -/

section

private lemma flow_chart {u : ℝ → R3 → R3}
    (hf : CompleteVelocity ∞ u univ ∧ ContDiff ℝ ∞ (uncurry u)) {Z} (h : Image Z) (a : ℝ) :
    Image (fun t q => flow u a t (Z a q)) := by
  have hz : ContDiff ℝ ∞ (Z a) := h.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨⟨(hf.1.flow_joint_univ hf.2).comp
    (contDiff_const.prodMk (contDiff_fst.prodMk (hz.comp contDiff_snd))),
    fun t _ _ d => congrArg _ (h.per a _ _ d)⟩, ?_, ?_⟩
  · intro t q hq p hp
    exact (hf.1.bijective (mem_univ a) (mem_univ t)).injective.eq_iff.trans (h.deck _ _ hq _ hp)
  · intro t q hq
    change (fderiv ℝ (flow u a t ∘ Z a) q).det ≠ 0
    rw [det_fderiv_comp (hf.1.flow_diff trivial trivial _) (hz.differentiable (by simp) q),
      CompleteVelocity.flow_det hf.1 trivial trivial]
    exact mul_ne_zero (Real.exp_pos _).ne' (h.det a q hq)

wvariable SlabLaw ChartNote
variable {t : 𝓡} {q : AsymptoticVector3}

lemma sheet_bij (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    Bijective (fderiv 𝓡 (sheet t) q) :=
  bijective_fderiv_of_det (SlabLaw.chart.det _ (ChartNote.inside ht) _ hq)

lemma sheet_diff (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    DifferentiableAt 𝓡 (uncurry sheet) (t, q) :=
  SlabLaw.chart.regular.diff.differentiableAt ((isOpen_Ioo.prod isOpen_cslab).mem_nhds
    ⟨ChartNote.inside ht, hq⟩)

lemma sheet_deriv (ht : t ∈ spanC) (hq : q ∈ cslab 10) :
    HasDerivAt (sheet · q) (ambient t (sheet t q) + (body t).b (sheet t q)) t := by
  rw [add_comm, ← ChartNote.motion _ ht _ hq, dirDerivWithin_univ]
  have h : DifferentiableAt 𝓡 (sheet · q) t :=
    (sheet_diff ht hq).comp t (f := fun t => (t, q))
      (differentiableAt_id.prodMk (differentiableAt_const q))
  exact h.hasDerivAt

wvariable Foundation WeatherLaw PreludeRep Primed VelRep

private def secondChart (i : ℕ) (s : ℝ) (p : R3) :=
  flow (velocity i) (plans i).launch s (stencil i (plans i).launch p)

/-- The exact flow along the stencil still represents the original chart.
Use stable descent of the flow: in Col we have a stable ODE, since the
given chart itself integrates the motion. -/
private theorem second_image :
    ImageRep Nominal.launch last sheet secondChart := by
  let a := Nominal.launch
  have hZ := Primed.stencil
  refine ⟨hZ.gap, hZ.portal, ?_, ?_⟩
  case refine_2 =>
    filter_upwards [hZ.image, Primed.first] with i h hf
    exact flow_chart hf.flow h _

  let G (t : 𝓡) (q : CEu 3) := CEu.ofVc (vc t q.toVc + (body t).b q.toVc)
  let Y (t : 𝓡) (q : CEu 3) := CEu.ofVc (sheet t q.toVc)
  let U : Set (CEu 3) := cslab 9.5
  have up {z : CEu 3} (hz : z ∈ U) : z.toVc ∈ cslab 10 := cslab_mono (by norm_num) hz
  have ha : a ∈ spanC := left_mem_Icc.mpr hZ.gap.le
  have hv : SMRepOn (fun i => uncurry (velocity i)) (uncurry G) (spanC ×ˢ univ) :=
    WeatherLaw.sm.add VelRep.b
  have hy : SMRepOn (fun i => uncurry (stencil i)) (uncurry Y) (spanC ×ˢ U) := hZ.rep

  have stable {s : 𝓡} {z : CEu 3} (hs : s ∈ spanC) (hz : z ∈ U) :
      StableFlow G a s (Y a z) ∧ cflow G a s (Y a z) = Y s z := by
    have sub : uIcc a s ⊆ spanC := ordConnected_Icc.uIcc_subset ha hs

    have : ModelVectorSpace (CEu 3) (fun _ => R3) := ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩
    refine StableFlow.of_chart (hv.regOn.mono (prod_mono sub Subset.rfl))
      (show IsOpen U from isOpen_cslab) (hy.regOn.mono (prod_mono sub Subset.rfl))
      ?_ hz (fun _ ht => sheet_bij (sub ht) (up hz))
    intro w hw t ht
    simp only [G, Y, CEu.toVc_ofVc, incident_eq (sub ht) (up hw)]
    exact (sheet_deriv (sub ht) (up hw)).hasDerivWithinAt

  have hf := SMRepOn.cflow hv ordConnected_Icc (Primed.first.mono fun _ hi => hi.flow)
  have hp : SMRepOn (fun _ => id) id (spanC ×ˢ U) := .id
  have hl := SMRepOn.const (S := spanC ×ˢ U) PreludeRep.launch
  have init := hy.comp (hl.prodMk hp.snd) (fun _ h => ⟨ha, h.2⟩)
  exact (hf.comp (hl.prodMk (hp.fst.prodMk init))
    (fun _ h => ⟨ha, h.1, (stable h.1 h.2).1⟩)).congr (fun _ h => (stable h.1 h.2).2.symm)

end

/-! ## Print along the new trajectories -/

section

lemma motif_zero {r d} (h : Motif r d) (q : R3) :
    fderiv ℝ d q (unitVec 1) = 0 := by
  rw [← (h.smooth.differentiable (by simp) q).lineDeriv_eq_fderiv, lineDeriv]
  have e (s : ℝ) : d (q + s • unitVec 1) = d q :=
    h.axis _ _ (by simp [unitVec]) (by simp [unitVec])
  simp only [e, deriv_const']

private lemma solenoidal {r d} (h : Motif r d) (q : R3) :
    coordDivergence (needle d) q = 0 := by
  unfold needle
  rw [coordDivergence_smul (h.smooth.differentiable (by simp) q) (differentiableAt_const _),
    advect_eq_fderiv, coordDivergence_op.const, mul_zero, add_zero, motif_zero h]

private lemma clock_ink {r d} (h : Motif r d) :
    Ink r (fun _ => needle d) where
  smooth := (h.smooth.comp contDiff_snd).smul contDiff_const
  per _ q q' D := congrArg (fun c => c • unitVec 1) (h.per q q' D)
  support _ q hn := h.support q (fun hz => hn (by unfold needle; rw [hz, zero_smul]))

wvariable SlabLaw ChartNote Foundation WeatherLaw PreludeRep Primed VelRep
  TapeLaw

theorem finish_printing : ∃ _ : Foil, Printed := by
  obtain ⟨a, ha⟩ := holds_exists.mp <| (second_image.image.and TapeLaw.ready).mono
    fun i ⟨h, r⟩ => Image.scalar (f := fun _ => pieceRep i) h
      (show (6.25 : ℝ) ≤ 9 by norm_num)
      ⟨⟨r.profile.smooth.comp contDiff_snd, fun _ => r.profile.per⟩, fun _ => r.profile.support⟩
  obtain ⟨w, hw⟩ := holds_exists.mp <| (second_image.image.and TapeLaw.ready).mono
    fun _ ⟨h, r⟩ => h.vector le_rfl (clock_ink r.clock)
      (fun _ => solenoidal r.clock)
  let foil : Foil := ⟨secondChart, a, w⟩
  refine ⟨foil, second_image,
    second_image.scal_rep (by norm_num) ha ?_
      (fun _ hs _ hn => can_print hs (.inr (.inl hn))),
    second_image.vec_rep_tube hw ?_, ?_⟩

  · exact (TapeLaw.profile.comp SMRepOn.id.snd
      (fun _ h => (board_subset h).2)).congr
      (fun _ h => ChartNote.weight _ h.1 _ (board_subset h).2)
  · exact ((TapeLaw.clock.comp SMRepOn.id.snd (fun _ h => h.2)).smul
      (.const (SMRepOn.represents_unitVec 1))).congr
      (fun _ h => ChartNote.tangent _ h.1 _ (cslab_mono (by norm_num) h.2))
  · filter_upwards [ha, hw, Primed.first] with i ha hw h
    exact ⟨ha, hw, fun s q => (h.flow.1.flow_deriv (mem_univ (plans i).launch) (mem_univ s)
      (stencil i (plans i).launch q)).hasDerivAt univ_mem⟩

end

end HarmonicTransfer.PhysicalTransfer.Layer.Press

end

end OAI.MathematicalPhysics.NavierStokes
