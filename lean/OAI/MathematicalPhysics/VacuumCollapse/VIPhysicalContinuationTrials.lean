module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Continue.ContinuationWindow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Experiment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Transversality.RSeparation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Flight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal

/-!
# Local continuation via crossing experiments

Use the local theorem: vacuum trials with independent
tidal readings. Select one by avoidance, even excluding local occurrences of
the resulting metric. We ask five spare derivatives so we're entirely in
classical regularity in the output.

The compatibility calculations are quite short since both developments use
the same coordinate spaces, curvature convention and (up to currying)
matrix operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
noncomputable section

namespace StableAttractors.Global.Control

open scoped Accelerate FastAdditive
open Set Filter Topology

/-- A fixed competitor chart. -/
structure Patch where
  W : Set (X 4)
  g : X 4 → Mat 4
  openW : IsOpen W
  reg : ∀ x ∈ W, MetricAt 3 g x

/-- A metric-preserving map from a neighborhood of the exit into the competitor. -/
def Touches (g : X 4 → Mat 4) (x : X 4) (c : Patch) : Prop :=
  ∃ φ : X 4 → X 4, ∀ᶠ y in 𝓝 x,
    φ y ∈ c.W ∧ CAt 3 φ y ∧ (jac φ y).det ≠ 0 ∧ g y = pullMetric φ c.g y

def Patch.family (c : Patch) : Family where
  P := ℝ
  U := univ
  W := c.W
  g _ := c.g
  openU := isOpen_univ
  openW := c.openW
  nonempty := univ_nonempty
  regΓ x hx :=
    (christ_reg (k := 1) ((c.reg _ hx.2).lower (by decide)).reg (c.reg _ hx.2).det).comp _
      contDiffAt_snd
  regR x hx :=
    (riem_reg (k := 1) (c.reg _ hx.2).reg (c.reg _ hx.2).det).comp _ contDiffAt_snd

abbrev seed (c : Patch) : c.family.P := (0 : ℝ)

/-- A metric-preserving map matches all the small-time tidal readouts. -/
lemma compare {B : Family} {x : X 4} (hx : x ∈ B.W) (F : Mat 4)
    {p : B.P} (hp : p ∈ B.U) {c : Patch} (h : Touches (B.g p) x c) :
    ∃ y G, ∀ᶠ t in 𝓝 0, B.Goes p x F t ∧ c.family.Goes (seed c) y G t ∧
      B.readout p x F t = c.family.readout (seed c) y G t := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨V, hsub, ho, hx⟩ := mem_nhds_iff.mp (inter_mem (B.openW.mem_nhds hx) hφ)
  let A := B.restrict ho (fun _ hz => (hsub hz).1)
  refine ⟨φ x, (jac φ x).mm F, ?_⟩
  have cont : ContinuousAt (fun t => ((p, x, F, t) : A.P × X 4 × Mat 4 × ℝ)) 0 := by fun_prop
  filter_upwards [cont.eventually (A.isOpen_domain.mem_nhds ⟨hp, travels_zero hx⟩)] with t ht
  obtain ⟨γ, E, fly⟩ : Travels (B.g p) V x F t := ht.2
  have flyB := fly.mono (show V ⊆ B.W from fun _ hz => (hsub hz).1)
  have pull (z) (hz : z ∈ V) : B.g p =ᶠ[𝓝 z] pullMetric φ c.g :=
    Eventually.mono (ho.mem_nhds hz) fun _ hw => (hsub hw).2.2.2.2
  let E' := fun s => (jac φ (γ s)).mm (E s)
  have par (i) : Coord.Parallel c.g (φ ∘ γ) (fun s => (E' s).col 0)
      (fun s => (E' s).col i) (uIcc 0 t) := by
    intro s hs
    obtain ⟨hm, hr, hd, _⟩ := (hsub (fly.mem hs)).2
    rw [← Mat.mv_zero (jac φ (γ s))]
    apply (Coord.covAt_pull (hr.of_le (by decide)) hd ((c.reg _ hm).lower (by decide))
      (fly.geodesic.deriv _ hs) (A := fun s => (E s).col i)).mp
    have e := pull _ (fly.mem hs)
    rw [Coord.CovAt, ← conn_congr e.eq_of_nhds e.fderiv_eq]
    exact fly.parallel _ _ hs
  have fly' : Carries c.g c.W (φ x) ((jac φ x).mm F) t (φ ∘ γ) E' := by
    refine ⟨congrArg _ fly.start, by simp [E', fly.start, fly.frame],
      fun _ hs => (hsub (fly.mem hs)).2.1, ⟨?_, par 0⟩, par⟩
    intro s hs
    change HasDerivWithinAt _ ((jac φ (γ s)).mv ((E s).col 0)) _ _
    rw [jac_mv]
    exact (((hsub (fly.mem hs)).2.2.1.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivWithinAt
      _ (fly.geodesic.deriv _ hs)
  refine ⟨flyB.travels, fly'.travels, (flyB.tidal_eq B.openW (B.regΓ_slice hp)).trans
    (Eq.trans ?_ (fly'.tidal_eq c.openW
      (c.family.regΓ_slice (p := seed c) trivial)).symm)⟩
  have hm := fly.mem right_mem_uIcc
  obtain ⟨hw, hr, hd, _⟩ := (hsub hm).2
  unfold reading E'
  rw [riem_congr (pull _ hm), riem_pull ((c.reg _ hw).lower (by decide)) hr hd, Arr4.pull_mm]
  rfl

open Continuation Transversality
/-- Avoid countably many patches, via V's tidal separation theorem. -/
lemma Trial.fresh {Λ J} (B : Trial Λ J) {x : X 4}
    (hx : x ∈ B.W) (he : B.d x = 0)
    {C : Set Patch} (hc : C.Countable) :
    ∃ p ∈ B.U, ∀ c ∈ C, ¬ Touches (B.g p) x c := by
  have := hc.to_subtype
  obtain ⟨q, hq⟩ := separate (fun _ : Unit => B) (fun c : C => c.val.family)
    (fun c => seed c.val) (fun _ => trivial)
  let z : Label := ⟨0, le_rfl, zero_le_one⟩
  let p : B.P := q () z
  have hp : p ∈ B.U := hq.mem () z
  refine ⟨p, hp, fun c hc ht => ?_⟩
  have h := B.temporal _ hp _ hx
  obtain ⟨F, ho, hn⟩ := h.lorentz.exists_frame_at h.normal_unit
  obtain ⟨y, G, eq⟩ := compare hx F hp ht
  have near (i) : Tendsto (fun δ => tick δ i) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun δ => tick δ i) := continuous_id.mul continuous_const
    simpa [tick] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi _) (c.continuousAt (x := 0)))
  obtain ⟨δ, pos, ok⟩ := ((eventually_mem_nhdsWithin).and
    (eventually_all.mpr fun i => (near i).eventually eq)).exists
  have test : Tested B p δ (fun i => B.readout p x F (tick δ i)) :=
    ⟨x, F, ⟨fun i => (ok i).1, fun _ => rfl⟩, hx, he, ho, hn.symm ▸ h.normal_timelike⟩
  exact hq.background () ⟨c, hc⟩ z pos test ⟨y, G, fun i => (ok i).2.1, fun i => (ok i).2.2.symm⟩

end StableAttractors.Global.Control

section
namespace BlackHoleFormation.Physical.Continue
open SmoothBranching
open Set Filter Topology
open StableAttractors.Global.Control
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Compatibility -/

-- Matrix = curried matrix here by definitional equality.

lemma christ (g : Metric) : StableAttractors.christ g = Coord.christ g := by
  funext x i j k
  erw [StableAttractors.christ, Coord.christ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [div_eq_inv_mul]
  rfl

lemma ric (g : Metric) : StableAttractors.ric g = Coord.ricci g := by
  funext x i j
  erw [StableAttractors.ric, christ]
  rfl

lemma pairing (g : Mat 4 4) (x y : V 4) : StableAttractors.Mat.bil g x y = bil g x y :=
  StableAttractors.Mat.bil_eq_dot ..

lemma pull_metric (φ : V 4 → V 4) (g : Metric) (x : V 4) :
    StableAttractors.pullMetric φ g x = pull (g (φ x)) (jac (flat 4) (flat 4) φ x) := by
  rw [pull, Matrix.mul_assoc]
  rfl

lemma lorentz (g : Mat 4 4) : StableAttractors.IsLorentz g ↔ Lorentz g := by
  constructor
  · rintro ⟨hs, h⟩
    simp only [pairing] at h
    obtain ⟨v, hv, hw⟩ := h
    exact .of_perp_pos (.ext fun i j => hs j i) hv fun w e n => hw w n e
  · intro h
    refine ⟨fun i j => h.isSymm.apply j i, ?_⟩
    simp only [pairing]
    obtain ⟨v, hv⟩ := h.exists_neg
    exact ⟨v, hv, fun _ n e => h.perp_pos hv e n⟩

lemma temporal (g : Mat 4 4) : StableAttractors.Temporal g ↔ Sliced g := by
  have e : StableAttractors.Mat.bil (StableAttractors.Mat.inv g) StableAttractors.dtCov StableAttractors.dtCov = g⁻¹ 0 0 :=
    (pairing g⁻¹ _ _).trans (by simp [bil, StableAttractors.dtCov])
  exact ⟨fun h => ⟨(lorentz _).mp h.lorentz, e.symm.trans_lt h.neg⟩,
    fun h => ⟨(lorentz _).mpr h.toLorentz, e.trans_lt h.inv_neg⟩⟩

lemma future {g : Mat 4 4} (h : Sliced g) (v : V 4) :
    StableAttractors.Future g StableAttractors.dtCov v ↔ (Cone.ofSlice g).causal v := by
  simp [StableAttractors.Future, pairing, StableAttractors.dtCov, h.causal_iff]

lemma light (g : Mat 4 4) (v : V 4) :
    StableAttractors.Lightlike g StableAttractors.dtCov v ↔ bil g v v = 0 ∧ 0 < v 0 := by
  simp [StableAttractors.Lightlike, pairing, StableAttractors.dtCov]

/-! ### Using a trial as a family of fills -/

section

variable {j : ℕ} (B : Trial 0 (j + 5))

def window : Window := ⟨B.W, B.d⟩

lemma filled {p} (hp : p ∈ B.U) : (window B).Filled j (B.g p) where
  openW := B.openW
  regD := B.regD
  reg x hx := by
    have high : StableAttractors.CAt j (B.g p) x := (B.high p hp x hx).cAt (by omega)
    simpa only [StableAttractors.CAt, WithTop.coe_natCast] using! high
  sliced x hx := (temporal _).mp (B.temporal p hp x hx)
  ric x hx := by
    erw [← ric]
    exact (B.vacuum p hp x hx).trans (zero_smul ℝ _)
  null x hx := (light _ _).mp (B.null p hp x hx.1 hx.2)

lemma over {v : Window} {g} (h : v.Filled (j + 5) g)
    {φ} (s : B.Sits v.W g v.d φ) {p} (hp : p ∈ B.U) :
    (window B).Over (B.g p) v g φ where
  cont x hx := (s.reg x hx).continuousAt.continuousWithinAt
  exits x hx := ⟨s.maps hx.1, (s.depth x hx.1).symm.trans hx.2⟩
  iso := {
    isOpen := (filled B hp).open_pre
    mapsTo := fun x hx => ⟨s.maps hx.1, (s.depth x hx.1).symm.trans_lt hx.2⟩
    cd := fun x hx =>
      (cdAt_flat_iff.mpr ((s.reg x hx.1).of_le (by decide))).cdWithinAt
    det := fun x hx => s.jac_det x hx.1
    injOn := fun _ hx _ hy => s.inj hx.1 hy.1
    cone := by
      intro x hx
      have hs := (filled B hp).sliced x hx.1
      have ht := h.sliced _ (s.maps hx.1)
      obtain ⟨u, hu⟩ := hs.good.exists_time
      have hc := hs.good.causal_of_time hu
      have hc' := (future ht _).mp (s.future p hp x hx.1 hx.2.le _ ((future hs _).mpr hc))
      exact (Cone.pull_good_iff.mpr ⟨ht.good, s.jac_det x hx.1⟩).eq_of_causal hs.good
        ((pull_metric ..).symm.trans (s.pull p hp x hx.1 hx.2.le))
        (Cone.causal_pull_of hc') hc (hs.good.ne_zero hu)
  }

end

/-! ### Forbidding charts -/

lemma forbidden {N : Mfd 4} {h : Lor N} {U} (reg : h.Regular 3 U) :
    ∃ C : Set Patch, C.Countable ∧
      ∀ g x, Occurs g x h U → ∃ c ∈ C, Touches g x c := by
  choose e he hs _ hc _ using fun y : U => reg.exists_flatChart y.2
  let patch (y : U) : Patch := {
    W := (e y).target
    g := (h.inChart (e y)).mat
    openW := (e y).open_target
    reg := by
      intro z hz
      have m := (reg.inChart (hc y) (hs y)).isMetricAt_flat hz
      exact ⟨m.contDiffAt, m.eventually_isSymm.mono fun _ h i j => h.apply j i, m.det_ne⟩
  }
  obtain ⟨I, count, cov⟩ := TopologicalSpace.isOpen_iUnion_countable _
    (fun y => (e y).open_source)
  refine ⟨_, count.image patch, ?_⟩
  rintro g x ⟨V, hx, f, hf⟩
  have hm : f x ∈ ⋃ y ∈ I, (e y).source := cov.symm ▸ mem_iUnion.mpr
    ⟨⟨_, hf.mapsTo hx⟩, he ⟨_, hf.mapsTo hx⟩⟩
  obtain ⟨y, hy, hx'⟩ := mem_iUnion₂.mp hm
  refine ⟨patch y, mem_image_of_mem _ hy, e y ∘ f, ?_⟩
  obtain ⟨T, hsub, ho, hx⟩ := mem_nhds_iff.mp (inter_mem (hf.isOpen.mem_nhds hx)
    ((hf.continuousAt hx) ((e y).open_source.mem_nhds hx')))
  have hi := ((h.isoEmb_chart (hc y)).of_le (show 2 ≤ _ by decide)).toLocalIso.comp
    (hf.mono ho (hsub.trans inter_subset_left) (fun _ ht => (hsub ht).2))
  filter_upwards [ho.mem_nhds hx] with z hz
  exact ⟨hi.mapsTo hz, cdAt_flat_iff.mp (hi.cdAt hz), hi.det z hz,
    ((pull_metric ..).trans (hi.mat hz)).symm⟩

open MeasureTheory

lemma many {v : Window} {k g} (h : v.Filled k g) (hne : v.edge.Nonempty) :
    ∃ᵐ x ∂(μH[3]), x ∈ v.edge := by
  obtain ⟨x, hx⟩ := hne
  let L := (fderiv ℝ v.d x).toLinearMap
  have sur : Function.Surjective L := LinearMap.surjective_of_ne_zero (fun e =>
    h.deriv_ne hx (ContinuousLinearMap.ext (LinearMap.congr_fun e)))
  have dim : Module.finrank ℝ L.ker = 3 := by
    have rk := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur] at rk
    simp [V] at rk
    have rr : 1 + Module.finrank ℝ L.ker = 4 := rk
    omega
  obtain ⟨p, hp⟩ := L.ker.subtype.exists_leftInverse_of_injective (by simp)
  let P := p.toContinuousLinearMap
  have hn := (((h.regD x hx.1).hasStrictFDerivAt (by decide)).prodMk
    P.hasStrictFDerivAt).map_nhds_eq_of_surj (by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨a, b⟩
      obtain ⟨u, hu⟩ := sur a
      let z := b - P u
      refine ⟨u + z.val, Prod.ext ?_ ?_⟩
      · exact show L (u + z.val) = a by rw [map_add, hu, show L z.val = 0 from z.2, add_zero]
      · change P (u + z.val) = b
        rw [map_add, show P z.val = z from LinearMap.congr_fun hp z, add_sub_cancel])
  have hm : (fun y => (v.d y, P y)) '' v.W ∈ 𝓝 (v.d x, P x) :=
    hn ▸ image_mem_map (h.openW.mem_nhds hx.1)
  have him : P '' v.edge ∈ 𝓝 (P x) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id) hm]
    rintro z ⟨y, hy, e⟩
    exact ⟨y, ⟨hy, (congrArg Prod.fst e).trans hx.2⟩, congrArg Prod.snd e⟩
  have pos : 0 < μH[3] (P '' v.edge) := by
    simpa [dim] using (μH[Module.finrank ℝ L.ker]).measure_pos_of_mem_nhds him
  apply frequently_ae_iff.mpr
  change μH[3] v.edge ≠ 0
  intro e
  have lt := pos.trans_le (P.lipschitzWith.hausdorffMeasure_image_le (by norm_num) v.edge)
  rw [e, mul_zero] at lt
  exact lt.false

public theorem trials : WindowAPI where
  pair := by
    intro j v g N h hj hv hne reg
    have ae := experiments (Λ := 0) (J := j + 5) (by omega) hv.openW
      (G := g) (d := v.d)
      (fun x hx => (temporal _).mpr (hv.sliced x hx))
      (fun x hx => StableAttractors.CAt.hAt (by
        erw [StableAttractors.CAt, WithTop.coe_natCast]
        exact hv.reg x hx))
      (fun x hx _ => by erw [zero_smul, ric]; exact hv.ric x hx)
      hv.regD
      (fun x hx he => (light _ _).mpr (hv.null x ⟨hx, he⟩))
    obtain ⟨y, hy, f⟩ := ((many hv hne).and_eventually ae).exists
    obtain ⟨B, φ, s, x, hx, rfl⟩ := f hy.1 hy.2
    have he := (s.depth x hx).trans hy.2

    obtain ⟨q, hq⟩ := B.nonempty
    obtain ⟨C, hC, here⟩ := forbidden reg
    have a := filled B hq
    have good := Lor.regular_ofSlice a.sliced a.openW (k := 3)
      (fun z hz => ((a.reg z hz).of_le (by exact_mod_cast (show 3 ≤ j by omega))).contDiffWithinAt)
    obtain ⟨D, hD, there⟩ := forbidden good
    obtain ⟨p, hp, avoid⟩ := B.fresh hx he (hC.union hD)

    refine ⟨window B, φ, B.g p, B.g q, x, ⟨hx, he⟩, filled B hp, a,
      over B hv s hp, over B hv s hq, fun o => ?_, fun o => ?_⟩
    · obtain ⟨c, hc, t⟩ := here _ _ o
      exact avoid c (.inl hc) t
    · obtain ⟨c, hc, t⟩ := there _ _ o
      exact avoid c (.inr hc) t

end BlackHoleFormation.Physical.Continue
end

namespace BlackHoleFormation.Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Continue.trials
end BlackHoleFormation.Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse
