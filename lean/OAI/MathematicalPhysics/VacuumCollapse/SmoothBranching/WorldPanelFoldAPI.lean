module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Region
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Panel metric and data at the rounded fold

We use **one** global chart (chamber I coordinates) even in the second
chamber, switching by the radial involution. This file contains the
geometry of the overlap and the rounding in Za5.1; also, the definition
of the Cauchy data on the fold and the convergence statement we use for
comparison with the deck (cf. Am1).

* The switch is a diffeomorphism. The overlap preserves the future cones.
* The roof clock is temporal, as a rounded min of two temporal functions
  where both active (cf. rounding of the fold in the construction).
* The marking of the rounded fold is spacelike.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

section
namespace World.Panel

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## The switch chart -/

abbrev Metric := V 4 → Mat 4 4
variable {gi ge : Metric} {g g' : Lor (flat 4)} {p q : V 4} {z : V 3} {k : ℕ∞ω}

def switched (g : Lor (flat 4)) : Lor (flat 4) :=
  g.pullback (flat 4) switch

theorem switched_mat (g : Lor (flat 4)) :
    (switched g).mat = Coord.pullback switch g.mat :=
  rfl

theorem cd_switch : Cd (flat 4) (flat 4) ∞ switch :=
  (cd_iff_contDiff (flat 4) (flat 4)).mpr contDiff_switch

theorem isChart_switch :
    IsChart (flat 4) ∞ switchHomeomorph.toOpenPartialHomeomorph :=
  ⟨cd_switch.cdOn, cd_switch.cdOn⟩

theorem isoEmb_switch (g : Lor (flat 4)) :
    g.IsoEmb (switched g) ∞ univ univ switch :=
  g.isoEmb_chart (e := switchHomeomorph.toOpenPartialHomeomorph) (k := ∞)
    (by simpa using isChart_switch)

theorem isoEmb_switch_symm (g : Lor (flat 4)) :
    (switched g).IsoEmb g ∞ univ univ switch :=
  g.isoEmb_chart_symm (e := switchHomeomorph.toOpenPartialHomeomorph) (k := ∞)
    (by simpa using isChart_switch)

theorem switched_switched_cone (g : Lor (flat 4)) (q : V 4) :
    (switched (switched g)).cone q = g.cone q :=
  (isoEmb_switch g).cone q (mem_univ _)

theorem switched_congr (hgh : g.cone (switch q) = g'.cone (switch q)) :
    (switched g).cone q = (switched g').cone q :=
  congrArg (fun c : Cone 4 => c.pull (jac (flat 4) (flat 4) switch q)) hgh

theorem switched_congr_nhds (hgh : g.cone =ᶠ[𝓝 (switch q)] g'.cone) :
    (switched g).cone =ᶠ[𝓝 q] (switched g').cone :=
  (continuous_switch.continuousAt.eventually hgh).mono fun _ => switched_congr

/-! ## Differential facts -/

theorem temporalAt_iff {f : V 4 → ℝ} :
    g.TemporalAt f q ↔ ContDiffAt ℝ 1 f q ∧
      ∀ v, g.causal q v → v ≠ 0 → 0 < fderiv ℝ f q v := by
  have he (v) : (jac (flat 4) line f q *ᵥ v) 0 = fderiv ℝ f q v := by
    rw [jac_mulVec]
    rfl
  rw [← cdAt_iff_contDiffAt (flat 4) line]
  simp_rw [← he]
  exact ⟨fun ht => ⟨ht.cdAt, ht.pos⟩, fun ⟨hc, hp⟩ => ⟨hc, hp⟩⟩

theorem temporalAt_congr {f : V 4 → ℝ} (ht : g.TemporalAt f q)
    (e : g'.cone q = g.cone q) : g'.TemporalAt f q :=
  ⟨ht.cdAt, fun v => by rw [Lor.causal, e]; exact ht.pos v⟩

theorem temporalAt_tau_iff :
    g.TemporalAt tau q ↔ (g.cone q).temporal (Pi.single 0 1) := by
  rw [temporalAt_iff, and_iff_right (contDiff_tau.contDiffAt.of_le (by decide))]
  have he (v) : fderiv ℝ tau q v = v 0 := by
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    change fderiv ℝ L q v = v 0
    rw [L.hasFDerivAt.fderiv]
    rfl
  simp_rw [he, Cone.temporal, single_one_dotProduct]

theorem temporal_tau_of_slice (hs : Sliced (gi q)) :
    (Lor.ofSlice gi).TemporalAt tau q :=
  temporalAt_tau_iff.mpr hs.temporal

theorem temporal_radius (hτ : g.TemporalAt tau q) (ht : g.TemporalAt time q) :
    g.TemporalAt radius q := by
  rw [temporalAt_iff] at *
  refine ⟨contDiff_radius.contDiffAt.of_le (by decide), fun v hv he => ?_⟩
  rw [show radius = tau + time from funext radius_eq, fderiv_add (hτ.1.differentiableAt one_ne_zero)
    (ht.1.differentiableAt one_ne_zero)]
  exact add_pos (hτ.2 _ hv he) (ht.2 _ hv he)

theorem temporal_roof (hτ : g.TemporalAt tau q) (ht : g.TemporalAt time q) :
    g.TemporalAt roof q := by
  rw [temporalAt_iff] at *
  refine ⟨contDiff_roof.contDiffAt.of_le (by decide), fun v hv he => ?_⟩
  have eτ := (hτ.1.differentiableAt one_ne_zero).hasFDerivAt
  have et := (ht.1.differentiableAt one_ne_zero).hasFDerivAt
  let w := tau q - time q
  have eb := (contDiff_bend.differentiable (by decide) w).hasDerivAt
  have eh := eτ.sub (eb.comp_hasFDerivAt q (eτ.sub et))
  change HasFDerivAt roof _ _ at eh
  rw [eh.fderiv]
  change 0 < fderiv ℝ tau q v - deriv bend w * (fderiv ℝ tau q v - fderiv ℝ time q v)
  rcases (deriv_bend w).1.eq_or_lt with e | h
  · rw [← e, zero_mul, sub_zero]
    exact hτ.2 _ hv he
  · rarith [(deriv_bend w).2 * hτ.2 v hv he, h * ht.2 v hv he]

theorem cd_mark : Cd (flat 3) (flat 4) ∞ mark :=
  (cd_iff_contDiff (flat 3) (flat 4)).mpr contDiff_mark

theorem cd_invert : Cd (flat 3) (flat 3) ∞ invert :=
  (cd_iff_contDiff (flat 3) (flat 3)).mpr contDiff_invert

theorem spacelike_mark (hz : -75 < radClock z) (hg : (g.cone (mark z)).Good)
    (ht : g.TemporalAt roof (mark z)) :
    (g.first (flat 3) mark z).PosDef := by
  have hl : Cd (flat 4) (flat 3) ∞ label :=
    (cd_iff_contDiff (flat 4) (flat 3)).mpr contDiff_label
  have h₁ : 1 ≤ (∞ : ℕ∞ω) := by decide
  let A := jac (flat 3) (flat 4) mark z
  let B := jac (flat 4) (flat 3) label (mark z)
  let D := jac (flat 4) line roof (mark z)
  have e₁ : B * A = 1 := by
    unfold B A
    rw [← jac_comp _ (hl.of_le h₁ _) (cd_mark.of_le h₁ _),
      show label ∘ mark = id from funext label_mark, jac_id]
  have e₂ : D * A = 0 := by
    have he : roof ∘ mark =ᶠ[𝓝 z] fun _ => 0 := eventually_roof_mark hz
    unfold D A
    rw [← jac_comp _ ht.cdAt (cd_mark.of_le h₁ _), jac_congr he, jac_const]
  change (pull (g.cone _).g A).PosDef
  refine posDef_iff_bil.mpr ⟨hg.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull]
  refine hg.temporal_spacelikeKer (p := D 0) ht.pos ?_ ?_
  · change (D *ᵥ (A *ᵥ v)) 0 = 0
    rw [Matrix.mulVec_mulVec, e₂, Matrix.zero_mulVec]
    rfl
  · intro hz
    apply hv
    rw [← Matrix.one_mulVec v, ← e₁, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem det_invert (hz : radClock z ∈ Ioo (-75) 75) :
    (jac (flat 3) (flat 3) invert z).det ≠ 0 := by
  have hd := cd_invert.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))
  exact Matrix.det_ne_zero_of_left_inverse
    (jac_left_inv (hd _) (hd _) (eventually_invert hz))

/-! ## Chamber I geometry -/

/-- Chamber signs needed to round the fold. We distinguish these hypotheses
from regularity and equation hypotheses so as to also use them in taking
limits. -/
structure Round (gi : Metric) : Prop where
  sliced : ∀ q, 0 ≤ tau q → radius q ≤ 1 → Sliced (gi q)
  temporal : ∀ q, 0 ≤ tau q → radius q ∈ Icc 0 1 →
    (Lor.ofSlice gi).TemporalAt time q

namespace Round

theorem roof (hi : Round gi) (ht : 0 ≤ tau q) (hr : radius q ∈ Icc 0 1) :
    (Lor.ofSlice gi).TemporalAt roof q :=
  temporal_roof (temporal_tau_of_slice (hi.sliced _ ht hr.2)) (hi.temporal _ ht hr)

end Round

theorem mark_bounds (hz : radClock z ∈ Icc (-1) 1) :
    0 ≤ tau (mark z) ∧ radius (mark z) ∈ Icc 0 1 := by
  have hw : -75 ≤ radClock z := by rarith [hz.1]
  have e := roof_mark hw
  have h₁ := e.ge.trans (roof_le_tau _)
  have h₂ := e.ge.trans (roof_le_time _)
  refine ⟨h₁, ?_, radius_mark_le hw (by rarith) hz.1 hz.2⟩
  rw [radius_eq]
  exact add_nonneg h₁ h₂

theorem Round.spacelike (hi : Round gi) (hz : radClock z ∈ Icc (-1) 1) :
    ((Lor.ofSlice gi).first (flat 3) mark z).PosDef := by
  obtain ⟨ht, hr⟩ := mark_bounds hz
  exact spacelike_mark (by rarith [hz.1]) (hi.sliced _ ht hr.2).good (hi.roof ht hr)

/-- Smooth chamber I geometry. -/
structure Warm (gi : Metric) : Prop extends Round gi where
  smooth : ∀ q, 0 ≤ tau q → radius q ≤ 1 →
    ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ gi y ∧ Sliced (gi y)

/-- Matching in the chamber overlap. Matrix matching automatically
gives cone matching even with margins. -/
structure Overlap (gi ge : Metric) : Prop extends Warm gi where
  agrees : ∀ p, tau p ≤ 0 → radius p ∈ Ico 0 1 →
    ge =ᶠ[𝓝 p] Coord.pullback switch gi

theorem regular_near (hh : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ k gi y ∧ Sliced (gi y)) :
    ∃ U, q ∈ U ∧ (Lor.ofSlice gi).Regular k U := by
  obtain ⟨U, hU, ho, hq⟩ := mem_nhds_iff.mp hh
  have hc : ContDiffOn ℝ k gi U := fun _ hy => (hU hy).1.contDiffWithinAt
  exact ⟨U, hq, Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun _ hy => (hU hy).2.good,
    hc.continuousOn.cone_ofSlice (fun _ hy => (hU hy).2)⟩, ho, hc⟩⟩

namespace Overlap

variable (h : Overlap gi ge)
include h

/-- Local cone agreement. -/
theorem cones [Lor.PathTheory] (ht : tau p ≤ 0) (hr : radius p ∈ Ico 0 1) :
    (Lor.ofSlice ge).cone =ᶠ[𝓝 p] (switched (Lor.ofSlice gi)).cone := by
  have ht' : 0 ≤ tau (switch p) := sub_nonneg.mpr (ht.trans hr.1)
  have hr' : radius (switch p) ∈ Icc 0 1 := by
    rw [radius, sp_switch]
    exact ⟨hr.1, hr.2.le⟩
  -- the switched zeroth coordinate is a time function nearby
  obtain ⟨U, hp, hg⟩ := regular_near (h.smooth _ ht' hr'.2)
  have hh := (h.temporal _ ht' hr').eventually hg.toGoodOn hp
  rw [hg.isOpen.nhdsWithin_eq hp] at hh
  filter_upwards [continuous_switch.continuousAt.eventually hh,
    continuous_switch.continuousAt (hg.isOpen.mem_nhds hp), h.agrees _ ht hr] with y hty hy he
  have m := isoEmb_switch_symm (Lor.ofSlice gi)
  have hh := m.pull_temporalAt (mem_univ y) hty
  have good := m.good (mem_univ y) (hg.good _ hy)
  rw [show time ∘ switch = tau from funext (fun z => by simp [time, tau])] at hh
  rw [← good.slice_eq (temporalAt_tau_iff.mp hh)]
  change Cone.ofSlice (ge y) = _
  rw [he]
  rfl

end Overlap

/-! ## Metric on the panel -/

/-- Changing the switch radius slightly would give the same metric
germs on the panel. -/
def fabric (gi ge : Metric) : Lor (flat 4) where
  cone q :=
    if radius q ≤ 3 / 4 then (Lor.ofSlice gi).cone q
    else (switched (Lor.ofSlice ge)).cone q

theorem fabric_i (hq : radius q ≤ 1 / 2) :
    (fabric gi ge).cone =ᶠ[𝓝 q] (Lor.ofSlice gi).cone := by
  have hu : radius q < 3 / 4 := by rarith [hq]
  filter_upwards [contDiff_radius.continuous.continuousAt (gt_mem_nhds hu)] with y hy
  exact ite_eq_left hy.le

theorem Overlap.fabric_e [Lor.PathTheory] (h : Overlap gi ge)
    (ht : time q ≤ 0) (hr : 0 ≤ radius q) :
    (fabric gi ge).cone =ᶠ[𝓝 q] (switched (Lor.ofSlice ge)).cone := by
  rcases lt_or_ge (3 / 4) (radius q) with hu | hu
  · filter_upwards [contDiff_radius.continuous.continuousAt (lt_mem_nhds hu)] with y hy
    exact ite_eq_right hy.not_ge
  have hc := switched_congr_nhds (h.cones (p := switch q) ht (by
    rw [radius, sp_switch]
    exact ⟨hr, hu.trans_lt (by rarith)⟩))
  filter_upwards [hc] with y he
  by_cases hy : radius y ≤ 3 / 4
  · rw [he, switched_switched_cone]
    exact ite_eq_left hy
  exact ite_eq_right hy

/-- Panel metric compatibility (apart from vacuum and data). -/
structure Wear (gi ge : Metric) (s : Trim) : Prop extends Overlap gi ge where
  trim : s.Good
  sliced_e : ∀ p ∈ s.ann, Sliced (ge p)

namespace Wear

variable {s : Trim} (h : Wear gi ge s)
include h

theorem inner (hq : q ∈ core s.ann) (hr : radius q ≤ 1 / 2) :
    (fabric gi ge).TemporalAt tau q := by
  have hg := h.sliced _ (h.trim.extent.tau_core hq) (hr.trans (by rarith))
  exact temporalAt_congr (temporal_tau_of_slice hg) (fabric_i hr).eq_of_nhds

theorem i (hq : q ∈ iCoords) :
    (fabric gi ge).TemporalAt tau q :=
  h.inner (i_core _ hq) ((i_iff.mp hq).2.trans (by rarith))

theorem overlap (hq : q ∈ core s.ann) (hr : radius q ∈ Icc 0 (1 / 2)) :
    (fabric gi ge).TemporalAt time q :=
  temporalAt_congr
    (h.temporal _ (h.trim.extent.tau_core hq) ⟨hr.1, hr.2.trans (by rarith)⟩)
    (fabric_i hr.2).eq_of_nhds

theorem rim (hq : q ∈ core s.ann) (hr : radius q = 0) :
    (fabric gi ge).TemporalAt radius q :=
  temporal_radius (h.inner hq (by rarith [hr])) (h.overlap hq ⟨hr.ge, by rarith [hr]⟩)

theorem tau_bump (hq : q ∈ bump) : (fabric gi ge).TemporalAt tau q :=
  h.inner (bump_core _ hq) hq.2.2.2

theorem time_bump (hq : q ∈ bump) : (fabric gi ge).TemporalAt time q :=
  h.overlap (bump_core _ hq)
    ⟨(radius_eq q).symm ▸ add_nonneg hq.1 hq.2.1, hq.2.2.2⟩

theorem roof_bump (hq : q ∈ bump) : (fabric gi ge).TemporalAt roof q :=
  temporal_roof (h.tau_bump hq) (h.time_bump hq)

variable [Lor.PathTheory]

theorem agree_e (he : switch q ∈ s.ann) :
    (fabric gi ge).cone =ᶠ[𝓝 q] (switched (Lor.ofSlice ge)).cone :=
  h.fabric_e (h.trim.extent.switch_bounds he).1 (h.trim.extent.switch_bounds he).2

theorem agree_switch (hp : p ∈ s.ann) :
    (switched (fabric gi ge)).cone =ᶠ[𝓝 p] (Lor.ofSlice ge).cone :=
  (switched_congr_nhds (h.agree_e (q := switch p) (by rwa [switch_switch]))).trans
    (Eventually.of_forall (switched_switched_cone _))

theorem e (he : switch q ∈ s.ann) :
    (fabric gi ge).TemporalAt time q :=
  temporalAt_congr
    ((isoEmb_switch_symm _).pull_temporalAt (mem_univ q)
      (temporal_tau_of_slice (h.sliced_e _ he)))
    (h.agree_e he).eq_of_nhds

theorem good (hq : q ∈ core s.ann) :
    ((fabric gi ge).cone q).Good := by
  rcases hq with hi | he | hb
  · have hr := (i_iff.mp hi).2
    rw [(fabric_i (hr.trans (by rarith))).eq_of_nhds]
    exact (h.sliced _ hi.1 (hr.trans zero_le_one)).good
  · rw [(h.agree_e he).eq_of_nhds]
    exact (isoEmb_switch_symm _).good (mem_univ q) (h.sliced_e _ he).good
  · have hr := hb.2.2.2
    rw [(fabric_i hr).eq_of_nhds]
    exact (h.sliced _ hb.1 (hr.trans (by rarith))).good

theorem roof_zero (hq : q ∈ core s.ann) (hz : roof q = 0) :
    (fabric gi ge).TemporalAt roof q := by
  rcases le_or_gt (radius q) (1 / 2) with hr | hr
  · exact h.roof_bump ⟨hz.ge.trans (roof_le_tau _), hz.ge.trans (roof_le_time _), hz.le, hr⟩
  have he : switch q ∈ s.ann := by
    rcases hq with hi | he | hb
    · exfalso
      rarith [hr, (i_iff.mp hi).2]
    · exact he
    · exact False.elim (hr.not_ge hb.2.2.2)
  have hf : 1 / 20 < tau q - time q := by
    rarith [radius_eq q, hr, (h.trim.extent.switch_bounds he).1]
  have eq : roof =ᶠ[𝓝 q] time := by
    filter_upwards [(contDiff_tau.continuous.sub contDiff_time.continuous).continuousAt
      (lt_mem_nhds hf)] with p hp
    exact roof_eq_time hp.le
  rw [temporalAt_iff, and_iff_right (contDiff_roof.contDiffAt.of_le (by decide)), eq.fderiv_eq]
  exact (temporalAt_iff.mp (h.e he)).2

end Wear

/-! ## Fold data

Given:

* the data `d` on the central slice;
* the chamber I metric `gi`;
* terminal data `top` in chamber E coordinates,

we define data on the rounded fold pointwise by switching between the
leg, the rounded part and the top of E. One mark `z` is used across the
fold. On the leg this extends just by the mark of the central slice;
where the fold coincides with the E top one has `z = invert x` with
`x` the spatial coordinate on the top.

At switches the formulas agree on collars, under compatibility
hypotheses supplied in actual applications. Top data need only be
given on appropriate annuli, leg data only on appropriate subsets
of the leg. Only use the formula where `-75 < radClock z`.
-/

def bentData (gi : Metric) : Data :=
  fun z => ((Lor.ofSlice gi).first (flat 3) mark z, (Lor.ofSlice gi).dataK (flat 3) mark z)

def foldData (d : Data) (gi : Metric) (top : Data) : Data :=
  fun z =>
    if -(1 / 4) ≤ radClock z then
      if radClock z ≤ 1 / 4 then bentData gi z
      else d z
    else top.pullback invert z

variable {d top : Data}

theorem foldData_leg (hz : 1 / 4 < radClock z) :
    foldData d gi top z = d z := by
  rw [foldData, ite_eq_left (by rarith [hz]), ite_eq_right hz.not_ge]

theorem foldData_bent (hz : radClock z ∈ Icc (-(1 / 4)) (1 / 4)) :
    foldData d gi top z = bentData gi z := by
  rw [foldData, ite_eq_left hz.1, ite_eq_left hz.2]

theorem foldData_top (hz : radClock z < -(1 / 4)) :
    foldData d gi top z = top.pullback invert z := by
  rw [foldData, ite_eq_right hz.not_ge]

/-- Hypotheses on both chambers through the retained region
(the trim may be considerably narrower than the region up to
which we have convergent fold data). -/
structure Fills (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) (d top : Data) :
    Prop extends Overlap gi ge where
  ric : ∀ q, 0 ≤ tau q → radius q ≤ 1 →
    ∀ᶠ y in 𝓝 q, Coord.ricci gi y = Λ • gi y
  bottom : ∀ z : V 3, radClock z ≤ 1 → Coord.sliceData gi 0 z = d z
  trim : s.Good
  region : ∀ p ∈ s.ann, ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ k ge q ∧ Sliced (ge q) ∧ Coord.ricci ge q = Λ • ge q
  top_through : ∀ x : V 3, tx 0 x ∈ s.ann → 0 < radClock x →
    Coord.sliceData ge 0 =ᶠ[𝓝 x] top

theorem Fills.wear {Λ : ℝ} {s : Trim} (h : Fills Λ k gi ge s d top) :
    Wear gi ge s :=
  ⟨h.toOverlap, h.trim, fun _ hp => (h.region _ hp).self_of_nhds.2.1⟩

end
end World.Panel
end

noncomputable section

open Set Filter World World.Panel
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

/-! ## Fold reference and sequences -/

/-- Label set on which we prepare vacuum fold data for the upper
evolution. In both closed and creased cases, a margin is included
in the post direction on the annulus. -/
def foldDomain [ECore] : Set (V 3) :=
  exterior {x | rim ≤ rad x ∧
    rad x ≤ min stop (ECore.Γ.r (0, angle x)) + ECore.clearance / 2}

def foldRef [BaseStation] [LaunchBase] : Data :=
  foldData LaunchBase.ref BaseStation.gi (Coord.sliceData BaseStation.ge 0)

/-- Vacuum fold data, through `foldDomain`; for each launch to be
actually used up to the trim. -/
class Folds where
  data : ℕ → Data

def Run.foldOrder [Run] : ℕ := Run.r + 9900

/-- Comparison control. In addition to the local convergence, far
out on the leg the data are exactly the launch data. This is for
actual launch sequences in A/B/C. -/
class FoldsOK [BaseStation] [LaunchBase] [ECore] [Run] [Folds] : Prop where
  tends : ∀ z ∈ foldDomain, TendsCAt Run.foldOrder atTop Folds.data foldRef z
  vac : ∀ᶠ n in atTop, ∀ z ∈ foldDomain,
    ContDiffAt ℝ Run.foldOrder (Folds.data n) z ∧
    (Folds.data n).VacAt z
  leg : ∀ᶠ n in atTop, ∀ z, 1 / 4 < radClock z → Folds.data n z = Run.d n z

/-! ## Width information -/

/-- Room guaranteed behind the horizon by through-extension of the
geometry and data. This may be further trimmed later (in particular
for alignment with cuts made in the upper evolution).

In C (creased horizon) `wide` will be identically `Trim.full`. -/
class WideTrims where
  wide : ℕ → Trim

class WideTrimsOK [WideTrims] : Prop where
  good : ∀ᶠ n in atTop, (WideTrims.wide n).Good

namespace Closed

/-- Trim actually goes behind the horizon. -/
class WideTrimsOK [Passage] [WideTrims] : Prop where
  wider : ∀ᶠ n in atTop, ∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 →
    (Passage.h n).r (t, x) ∈ Ioo (radiusAt 1) ((WideTrims.wide n).r (t, x))

/-- Convergence of the graphs at the fold. -/
class FoldOpt [Run] [ECore] [Passage] : Prop where
  bound (θ : V 3) : rad θ = 1 → ECore.Γ.r (0, θ) ∈ Ioo rim stop
  tends (θ : V 3) : rad θ = 1 → TendsCAt (Run.r + 4000 : ℕ) atTop
    (fun n x => (Passage.h n).r (0, angle x)) (fun x => ECore.Γ.r (0, angle x)) θ

end Closed

/-! ## Fields used downstream -/

/-- The actual field in chamber E, through a trim (possibly wider
than finally used). In the creased case this is just the chamber
solution; in the closed case it includes the repair. -/
class Rear where
  g : ℕ → Panel.Metric

@[instance_reducible] def Closed.rear [Closed.Passage] : Rear :=
  ⟨Closed.Passage.repaired⟩

@[instance_reducible] def Crease.rear [Chambers] : Rear :=
  ⟨Chambers.ge⟩

@[instance_reducible] def Crease.wideTrims : WideTrims :=
  ⟨fun _ => Trim.full⟩

theorem Crease.wideTrimsOK : @WideTrimsOK Crease.wideTrims :=
  letI := Crease.wideTrims
  ⟨Eventually.of_forall fun _ => Trim.good_full⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Closed.rear

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.rear SmoothBranching.Crease.wideTrims SmoothBranching.Crease.wideTrimsOK

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
