module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Harbor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Harvest
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Material.Beacon

open Analysis.AsymptoticField Set Filter Topology ChamberSolution JoinedLayer
open scoped FastCol Matrix Matrix.Norms.Elementwise
open IsUltrametricDist

section
variable [Scale]

variable {y : 𝓡 → AsymptoticVector3} {a b : 𝓡} {S : Set 𝓡}

/-- Integrate with no loss despite possible logarithmic cost in the reals. -/
lemma budget (h : RegularOn y S) (o : IsOpen S) (sub : uIcc a b ⊆ S) {K}
    (d : ∀ t ∈ uIcc a b, ‖t - 1‖ * ‖dirDerivWithin univ 1 y t‖ ≤ K) :
    ‖y b - y a‖ ≤ K := by
  have dy : RegularOn (dirDerivWithin univ 1 y) S := h.cds_univ o [1]
  rw [← intervalIntegral_eq_sub (f := dirDerivWithin univ 1 y) (h.ni.mono sub) fun t ht =>
    (hasDerivAt_dirDerivWithin (h.regAt (o.mem_nhds (sub ht))).diff).hasDerivWithinAt]
  exact norm_intervalIntegral_le_of_center (dy.ni.mono sub) 1 d

/-- Absorb a tiny multiple of the supremum on this interval. -/
lemma absorb (h : RegularOn y S) (o : IsOpen S) (sub : uIcc a b ⊆ S)
    (d : ∀ t ∈ uIcc a b, ‖t - 1‖ * ‖dirDerivWithin univ 1 y t‖ ≤ calmCost * ‖y t‖) :
    ‖y b - y a‖ ≤ calmCost * ‖y a‖ := by
  obtain ⟨u, hu, top⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc (h.ni.mono sub)
  have inc t (ht : t ∈ uIcc a b) : ‖y t - y a‖ ≤ calmCost * ‖y u‖ :=
    have s := uIcc_subset_uIcc left_mem_uIcc ht
    budget h o (s.trans sub) fun _ hr => (d _ (s hr)).trans (mul_le_mul_of_nonneg_left
      (top _ (s hr)) (by tfast))
  refine (inc _ right_mem_uIcc).trans (mul_le_mul_of_nonneg_left ?_ (by tfast))
  by_contra! lt
  have small : calmCost * ‖y u‖ < ‖y u‖ :=
    mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt lt) (by tfast)
  exact (show ‖y u‖ < ‖y u‖ from calc
    _ = ‖(y u - y a) + y a‖ := by rw [sub_add_cancel]
    _ < _ := (norm_add_le_max ..).trans_lt (max_lt ((inc u hu).trans_lt small) lt)).false

end

section
variable [Scale]

/-- Test cylinder radius. -/
def roundness (y : AsymptoticVector3) := y 0 ^ 2 + y 1 ^ 2 - 1

lemma ball {y : AsymptoticVector3} (hy : ‖roundness y‖ ≤ 1) : ‖hor y‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← norm_dotProduct_self, one_pow, dotProduct, Fin.sum_univ_two, ← sq, ← sq]
  rw [← sub_add_cancel ((hor y 0) ^ 2 + _) 1]
  exact (norm_add_le_max ..).trans (max_le hy norm_one.le)

lemma roundness_move {x y : AsymptoticVector3} {r} (hr : r ≤ 1)
    (hy : ‖roundness y‖ ≤ r) (h : ‖x - y‖ ≤ r) : ‖roundness x‖ ≤ r := by
  have sqd i (b : ‖y i‖ ≤ 1) : ‖x i ^ 2 - y i ^ 2‖ ≤ r := by
    have d : ‖x i - y i‖ ≤ r := (norm_le_pi_norm (x - y) i).trans h
    have a : ‖x i‖ ≤ 1 := by
      rw [← sub_add_cancel (x i) (y i)]
      exact (norm_add_le_max ..).trans (max_le (d.trans hr) b)
    rw [sq_sub_sq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_add_le_max ..).trans (max_le a b))).trans d
  have b := ball (hy.trans hr)
  rw [norm_asymptoticVector2, max_le_iff] at b
  rw [← sub_add_cancel (roundness x) (roundness y)]
  refine (norm_add_le_max ..).trans (max_le ?_ hy)
  rw [roundness, roundness, sub_sub_sub_cancel_right, add_sub_add_comm]
  exact (norm_add_le_max ..).trans (max_le (sqd _ b.1) (sqd _ b.2))

/-- Lab target. -/
abbrev aim (θ z : 𝓡) : AsymptoticVector3 := ![ccos θ, csin θ, z]
abbrev blur := Real.exp (-0.195)

lemma aim_zero (θ z) : roundness (aim θ z) = 0 := by
  change ccos θ ^ 2 + csin θ ^ 2 - 1 = 0
  rw [add_comm, csin_sq_add_ccos_sq, sub_self]

wvariable EmissionCurve.Props

/-- The chart is close to the cylinder on the heights of interest. -/
lemma neck_chart (q : AsymptoticVector3) (hq : ‖q 0‖ ≤ scalePowerNorm 0.1) {k} (hk : ‖k‖ ≤ blur) :
    ‖EmissionCurve.chart (level k q) - aim (q 1) (q 0)‖ ≤ blur := by
  have n : ‖q 0‖ ≤ EmissionCurve.neck := hq.trans (by tfast)
  let m := EmissionCurve.meridian (q 0) k
  have z : m.2 = EmissionCurve.z (q 0) := by
    change EmissionCurve.z (q 0) + k * EmissionCurve.nz (q 0) = _
    rw [EmissionCurve.neck_nz n, mul_zero, add_zero]
  have r : ‖m.1 - 1‖ ≤ blur := by
    change ‖EmissionCurve.r (q 0) + k * EmissionCurve.nr (q 0) - 1‖ ≤ blur
    rw [EmissionCurve.neck_nr n, mul_one, add_sub_right_comm]
    exact (norm_add_le_max ..).trans (max_le ((EmissionCurve.neck_r n).norm.trans (by tfast)) hk)
  have xy {u} (hu : ‖u‖ ≤ 1) : ‖m.1 * u - u‖ ≤ blur := by
    rw [← sub_one_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans r
  refine (pi_norm_le_iff_of_nonneg (by tfast)).mpr fun i => ?_
  fin_cases i
  · exact xy (norm_ccos_le_one (q 1))
  · exact xy (norm_csin_le_one (q 1))
  · change ‖m.2 - q 0‖ ≤ _
    rw [z]
    exact (EmissionCurve.neck_z n).norm.trans (by tfast)

end

/-! ## Particles at edge -/

section Particles
wvariable Farm
variable {x q : AsymptoticVector3} {s t : 𝓡}

/-- A seed for quiet travel. -/
structure SpotAt (x q : AsymptoticVector3) : Prop where
  below : q ∈ Farm.thread.below 9
  chart : Farm.chart q = x
  edge : q 2 ∈ Launch.edge

section
wvariable FarmLaw

lemma open_band : IsOpen (Farm.garden.band 9) :=
  (FarmLaw.bands.open_band _).isOpen

lemma SpotAt.band (h : SpotAt x q) : x ∈ Farm.garden.band 9 := by
  rw [← h.chart]
  exact (FarmLaw.layout.level q h.below.1).trans_lt h.below.2

end

namespace SpotAt
wvariable Graft

lemma initial_chart (h : SpotAt x q) :
    Farm.Y (seam, x) = Launch.chart Final.prompt q := by
  rw [← h.chart, Graft.seamChart q h.below]

wvariable Launch.Collar

lemma initial (h : SpotAt x q) :
    Farm.Y (seam, x) = film.Y ((seam, 0), q) := by
  rw [h.initial_chart, Launch.Collar.origin]

end SpotAt

wvariable Tock FarApart

omit [Farm] in
lemma second_day : second ⊆ Page.day := second_hours.trans Tock.archive

wvariable FarmLaw

/-- Motion in the material labels. -/
lemma y_reg : RegularOn Farm.Y (second ×ˢ Farm.garden.band 9) :=
  FarmLaw.motion.reg.mono (prod_mono second_day Subset.rfl)

lemma y_at (hs : s ∈ second) (hx : x ∈ Farm.garden.band 9) :
    RegularAt Farm.Y (s, x) :=
  y_reg.regAt ((open_second.isOpen.prod open_band).mem_nhds ⟨hs, hx⟩)

lemma path_reg (hx : x ∈ Farm.garden.band 9) : RegularOn (fun t => Farm.Y (t, x)) second :=
  y_reg.comp (f := fun t => (t, x)) (RegularOn.id.prod (RegularOn.const _)) fun _ ht => ⟨ht, hx⟩

lemma path_speed (hs : s ∈ second) (hx : x ∈ Farm.garden.band 9) :
    dirDerivWithin univ 1 (fun t => Farm.Y (t, x)) s = current s (Farm.Y (s, x)) :=
  ((y_at hs hx).dirDerivWithin_left 1).trans (FarmLaw.motion.speed s (second_day hs) x hx)

/-- Frame applied to a constant vector. -/
def variation (x v : AsymptoticVector3) (s : 𝓡) :=
  dirDerivWithin univ (0, v) Farm.Y (s, x)

lemma variation_eq (hs : s ∈ second) (hx : x ∈ Farm.garden.band 9) (v) :
    variation x v s = frame s x *ᵥ v := by
  rw [frame, jacobianWithin_mulVec]
  exact ((y_at hs hx).dirDerivWithin_right v).symm

lemma variation_reg (hx : x ∈ Farm.garden.band 9) (v) :
    RegularOn (variation x v) second :=
  (y_reg.cds_univ (open_second.isOpen.prod open_band) [(0, v)]).comp
    (f := fun s => (s, x)) (RegularOn.id.prod (RegularOn.const _)) fun _ hs => ⟨hs, hx⟩

section
wvariable PromptSet FromArchive ReportLaw
variable [NearlyInternal.ColKernelTheory]

/-- Evolution by velocity gradient. -/
lemma variation_speed (hs : s ∈ second) (hx : x ∈ Farm.garden.band 9) (v) :
    dirDerivWithin univ 1 (variation x v) s =
      jacobianWithin univ (current s) (Farm.Y (s, x)) *ᵥ variation x v s := by
  have r := y_at hs hx
  unfold variation
  rw [(r.cd _).dirDerivWithin_left,
    r.dirDerivWithin_comm, ← (r.cd _).dirDerivWithin_right, jacobianWithin_mulVec]
  have e : (fun u => dirDerivWithin univ (1, 0) Farm.Y (s, u)) =ᶠ[𝓝 x]
    (fun u => current s (Farm.Y (s, u))) :=
    (eventually_mem_set.mpr (open_band.mem_nhds hx)).mono fun u hu =>
      FarmLaw.motion.speed s (second_day hs) u hu
  have ry := r.comp (f := fun u => (s, u)) ((RegularAt.const _).prod .id)
  rw [dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ,
    ((current_regular hs).regAt univ_mem).cdr.dirDerivWithin_after
      (f := fun u => Farm.Y (s, u)) ry.cdr,
    r.dirDerivWithin_right]

end

namespace SpotAt

wvariable PromptSet FromArchive Graft Launch.Collar

lemma tangent_at_seam (h : SpotAt x q) :
    frame seam x *ᵥ O2.spin x = O2.spin (Farm.Y (seam, x)) := by
  have sm := second_hours seam_second
  have hv := (FarmLaw.motion.slice seam (second_day seam_second)).tangent x h.band
  have slab := h.below.1
  rw [Graft.palette] at slab
  rw [frame, jacobianWithin_mulVec, ← hv, (FromArchive.shows.agrees sm).base, h.initial_chart,
    Launch.Collar.azimuth PromptSet.ok q slab]
  ext i; fin_cases i <;> rfl

wvariable Story

/-- By uniqueness at seed, shadow the trajectory staying in the collar. -/
lemma stays (h : SpotAt x q) (hs : s ∈ second) :
    ∃ u : AsymptoticVector3, u 2 ∈ Launch.edge ∧ Farm.Y (s, x) = film.Y ((s, 0), u) := by
  obtain ⟨y, hy, e, u, hu, e'⟩ := Launch.Collar.path PromptSet.ok s hs q h.edge
  have hm := second_day seam_second
  have good : GoodFlow current seam s (Farm.Y (seam, x)) :=
    Story.passage.good hm (second_day hs) (Vortex.seed_of_W (FarmLaw.painted seam hm x h.band))
  have sub := ord_second.uIcc_subset seam_second hs
  refine ⟨u, hu, Eq.trans ?_ e'⟩
  rw [← h.initial] at e
  refine (good.unique s right_mem_uIcc (fun t => Farm.Y (t, x)) ?_ rfl).trans
    (good.unique s right_mem_uIcc y ?_ e).symm
  · refine ⟨(path_reg h.band).ni.mono sub, fun t ht => ?_⟩
    rw [← path_speed (sub ht) h.band]
    exact (hasDerivAt_dirDerivWithin ((path_reg h.band).regAt
      (open_second.isOpen.mem_nhds (sub ht))).diff).hasDerivWithinAt
  · exact hy.congr_field fun t ht => congrFun (FromArchive.shows.flow (second_hours (sub ht))) _

wvariable ReportLaw FinaleLaw EmissionCurve.Props Guard.Late.Speeds
variable [NearlyInternal.ColKernelTheory] [VJet.ColPotential]

lemma quiet (h : SpotAt x q) (hs : s ∈ second) :
    ‖s - 1‖ * ‖Slot.rStar⁻¹ • current s (Farm.Y (s, x))‖ ≤ calmCost ∧
    ‖s - 1‖ * ‖jacobianWithin univ (current s) (Farm.Y (s, x))‖ ≤ calmCost := by
  obtain ⟨_, hu, e⟩ := h.stays hs
  rw [e]
  exact quiet_edge hs hu

lemma travel (h : SpotAt x q) (hs : s ∈ second) (ht : t ∈ second) :
    ‖lab s x - lab t x‖ ≤ calmCost := by
  have p := path_reg h.band
  have sub := ord_second.uIcc_subset ht hs
  refine budget ((RegularOn.const Slot.rStar⁻¹).smul p) open_second.isOpen sub ?_
  intro u hu
  rw [(p.regAt (open_second.isOpen.mem_nhds (sub hu))).cdr.dirDerivWithin_const_smul,
    path_speed (sub hu) h.band]
  exact (h.quiet (sub hu)).1

/-- Absorb change by smallness even with time weight. -/
lemma variation_change (h : SpotAt x q) (hs : s ∈ second) (ht : t ∈ second) (v) :
    ‖frame s x *ᵥ v - frame t x *ᵥ v‖ ≤ calmCost * ‖frame t x *ᵥ v‖ := by
  rw [← variation_eq hs h.band, ← variation_eq ht h.band]
  have sub := ord_second.uIcc_subset ht hs
  refine absorb (variation_reg h.band v) open_second.isOpen sub fun u hu => ?_
  rw [variation_speed (sub hu) h.band]
  refine (mul_le_mul_of_nonneg_left (norm_mulVec_le ..) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.quiet (sub hu)).2 (norm_nonneg _)

lemma rigid (h : SpotAt x q) (hs : s ∈ second) (ht : t ∈ second) :
    ‖frame s x * (frame t x)⁻¹ - 1‖ ≤ calmCost := by
  have det : (frame t x).det = 1 :=
    (FarmLaw.motion.slice t (second_day ht)).det x h.band
  refine (Matrix.norm_le_iff (by tfast)).mpr fun i j => ?_
  have e := variation_change h hs ht ((frame t x)⁻¹ *ᵥ Pi.single j 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (det.symm ▸ isUnit_one),
    ← Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one,
    Pi.norm_single, norm_one, mul_one] at e
  exact (norm_le_pi_norm _ i).trans e

lemma direction (h : SpotAt x q) (h0 : ‖roundness (lab seam x)‖ ≤ precision)
    (hs : s ∈ second) :
    ‖Slot.rStar⁻¹ • (frame s x *ᵥ O2.spin x) - O2.spin (lab s x)‖ ≤ precision := by
  have hz : ‖O2.spin (lab seam x)‖ ≤ 1 :=
    (O2.norm_spin _).trans_le (ball (h0.trans (by tfast)))
  have e : frame seam x *ᵥ (Slot.rStar⁻¹ • O2.spin x) = O2.spin (lab seam x) := by
    rw [Matrix.mulVec_smul, h.tangent_at_seam, lab, map_smul]
  rw [← Matrix.mulVec_smul, ← sub_add_sub_cancel _ (O2.spin (lab seam x))]
  refine ((norm_add_le_max ..).trans (max_le (c := calmCost) ?_ ?_)).trans (by tfast)
  · have g := variation_change h hs seam_second (Slot.rStar⁻¹ • O2.spin x)
    rw [e] at g
    exact g.trans (mul_le_of_le_one_right (by tfast) hz)
  · rw [← map_sub, O2.norm_spin]
    exact (norm_hor_le _).trans (h.travel seam_second hs)

/-- Quietness at any edge seed near the right radius at the seam. -/
theorem quiet_of (h : SpotAt x q) (h0 : ‖roundness (lab seam x)‖ ≤ precision) :
    Quiet x where
  travel _ hs _ ht := (h.travel hs ht).trans (by tfast)
  rigid _ hs _ ht := (h.rigid hs ht).trans (by tfast)
  radius _ hs := roundness_move (by tfast) h0 ((h.travel hs seam_second).trans (by tfast))
  direction _ := h.direction h0

end SpotAt
end Particles

/-! ## Sampling cutoff -/

open BufferedCylinder

section

wvariable Farm

abbrev band := Farm.garden.band 9

/-- Test mark, (extended) height label, and proximity to cylinder. -/
def score (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![Farm.garden.mark x, eta⁻¹ * f x, roundness (lab seam x)]

def target (r h : 𝓡) : AsymptoticVector3 :=
  ![r, eta⁻¹ * h, 0]

abbrev dirs := Metric.closedBall (0 : AsymptoticVector3) fieldCost⁻¹

abbrev cap := Metric.closedBall (0 : AsymptoticVector3) patchCost⁻¹

variable {r h : 𝓡} {f : AsymptoticVector3 → 𝓡}

lemma near {x : AsymptoticVector3} (hx : score f x ∈ Metric.closedBall (target r h) calmCost) :
    ‖Farm.garden.mark x - r‖ ≤ calmCost ∧
      ‖eta⁻¹ * (f x - h)‖ ≤ calmCost ∧
      ‖roundness (lab seam x)‖ ≤ calmCost := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have b i := (norm_le_pi_norm _ i).trans hx
  rw [mul_sub, ← sub_zero (roundness _)]
  exact ⟨b 0, b 1, b 2⟩

omit [Params] in
lemma marked (hr : r ≤ 8) {x : AsymptoticVector3} (hx : ‖Farm.garden.mark x - r‖ ≤ calmCost) :
    Farm.garden.mark x < 8.5 := by
  have l : Farm.garden.mark x - r < 1 / 2 := col_lt (by tfast) (hx.trans_lt (by tfast))
  exact (sub_lt_iff_lt_add.mp l).trans_le ((add_le_add le_rfl hr).trans (by norm_num))

/-- One material cutoff, selected via three tests. -/
structure Cut (f : AsymptoticVector3 → 𝓡) (r h : 𝓡) (χ : AsymptoticVector3 → 𝓡) : Prop where
  range (x) : χ x ∈ Icc 0 1
  on {x} : score f x ∈ Metric.ball (target r h) calmCost → χ x = 1
  support {x} : χ x ≠ 0 → score f x ∈ Metric.closedBall (target r h) calmCost
  reg : Regular χ
  jet (x) : JetBound cap χ x patchCost

section
wvariable FarApart FarmLaw Tock

lemma score_reg (hf : Radial fieldCost f) : RegularOn (score f) band := by
  refine RegularOn.pi (f := score f) fun i => ?_
  fin_cases i
  · exact FarmLaw.bands.marker.reg.mono (subset_univ _)
  · exact (RegularOn.const eta⁻¹).mul (hf.reg.mono (subset_univ _))
  · have j : RegularOn (lab seam) band :=
      (RegularOn.const Slot.rStar⁻¹).smul (y_reg.comp (f := fun y => (seam, y))
        ((RegularOn.const _).prod .id) (fun _ hy => ⟨seam_second, hy⟩))
    exact (((j.apply 0).pow 2).add ((j.apply 1).pow 2)).sub (RegularOn.const 1)

wvariable BufferedCylinder.Dates

lemma seam_cost : Settled fieldCost seam := by
  have e : BufferedCylinder.tEnd ≤
    ChargingGeometry.calm := by norm_num [BufferedCylinder.tEnd, ChargingGeometry.calm]
  have gc := Dates.park_lt.le.trans (e.trans calm_seam.le)
  exact FarmLaw.late seam ⟨second_day seam_second, .inl gc⟩

lemma seam_jet {x} (hx : x ∈ band) :
    JetBound dirs (lab seam) x (fieldCost ^ 2) := by
  have j := (seam_cost.motion x hx).freeze (by tfast) (spanWidth_pos seam).le
  exact ((JetBound.const Slot.rStar⁻¹).smul j).mono (by tfast)

lemma score_jet (hf : Radial fieldCost f) {x} (hx : x ∈ band) :
    JetBound dirs (score f) x (fieldCost ^ 4) := by
  refine JetBound.pi (f := score f) (by tfast) fun i => ?_
  fin_cases i
  · exact (FarmLaw.bands.marker.jet x).mono (by tfast)
  · exact ((JetBound.const eta⁻¹).mul (hf.jet x)).mono (by tfast)
  · have j := seam_jet hx
    exact ((((j.apply 0).pow 2).add ((j.apply 1).pow 2)).sub (JetBound.const 1)).mono (by tfast)

lemma score_offset (hf : Radial fieldCost f) {x} (hx : x ∈ band) :
    CJetOffset cap (score f) x calmCost :=
  (score_jet hf hx).toOffset.narrow_ball (by tfast) (by tfast) (by tfast)

/-- Work on band 9 and glue by zero (support within band 8.5 by marker). -/
lemma exists_cut (hf : Radial fieldCost f) (hr : r ≤ 8) (h : 𝓡) :
    ∃ χ, Cut f r h χ := by
  obtain ⟨g, rg, jg, supp, on⟩ := exists_ballCut (target r h) (by tfast : 0 < calmCost)
  let χ := fun x => cstep (g (score f x))
  have support x (hx : χ x ≠ 0) : score f x ∈ Metric.closedBall (target r h) calmCost :=
    supp (show g (score f x) ≠ 0 from fun eq => hx ((congrArg cstep eq).trans cstep_zero))
  let U := Farm.garden.mark ⁻¹' Ioi 8.5
  have opU : OpenRep U := (OpenRep.Ioi _).preimage FarmLaw.bands.marker.reg.ni
  have op : OpenRep band := FarmLaw.bands.open_band 9
  have zero : EqOn χ (fun _ => 0) U := by
    intro x hx
    by_contra e
    exact (marked hr (near (support x e)).1).not_gt hx
  have all x : x ∈ band ∪ U := (le_or_gt (Farm.garden.mark x) 8.5).imp
    (fun b => b.trans_lt (by norm_num : (8.5 : 𝓡) < 9)) id
  refine ⟨χ, (fun _ => ⟨cstep_nonneg _, cstep_le_one _⟩),
    (fun hx => (congrArg cstep (on _ hx)).trans cstep_one), support _, ?_, ?_⟩
  · have b : RegularOn χ band := (rg.after (score_reg hf)).cstep
    exact (b.union ((RegularOn.const _).congr zero) op opU).mono (fun _ _ => all _)
  · intro x
    rcases all x with hx | hx
    · have j := (jg _).comp_offset (score_offset hf hx)
      have k : JetBound cap χ x 1 :=
        (cjet_cstep _).comp_ball (f := fun y => g (score f y)) j
      exact k.mono (by tfast)
    · have z : JetBound cap (fun _ => (0 : 𝓡)) x patchCost :=
        (JetBound.const _).mono (norm_zero.trans_le (by tfast))
      exact z.congr ((eventually_mem_set.mpr (opU.isOpen.mem_nhds hx)).mono
        fun _ hy => zero hy)

end

/-! ## Certification -/

wvariable Graft Launch.Collar

lemma close_edge (low : wide.hi - 0.08 * eta ≤ h)
    {z} (hz : z < Farm.thread.hi) (e : ‖eta⁻¹ * (z - h)‖ ≤ calmCost) :
    z ∈ Launch.edge := by
  have pos : 0 < eta := by tfast
  have b : eta⁻¹ * (h - z) ≤ 1 / 100 := by
    refine (col_lt (by tfast) ?_).le
    rw [← neg_sub z h, mul_neg, norm_neg]
    exact e.trans_lt (by tfast)
  rw [inv_mul_le_iff₀ pos] at b
  have eq : wide.hi - 0.09 * eta =
      (wide.hi - 0.08 * eta) - eta * (1 / 100) := by ring
  rw [Graft.palette, Launch.Collar.hi] at hz
  constructor
  · rw [eq]
    exact (sub_le_sub_right low _).trans (sub_le_comm.mp b)
  · exact hz.le.trans (sub_le_self _ (mul_nonneg (by norm_num) pos.le))

/-- Reads ignition chart height label on band 8.5. -/
def Elevation (f : AsymptoticVector3 → 𝓡) : Prop :=
  ∀ q ∈ Farm.thread.below 8.5, f (Farm.chart q) = q 2

wvariable FarApart ChamberSolution.ReportLaw FinaleLaw PromptSet FromArchive
  EmissionCurve.Props Guard.Late.Speeds FarmLaw Story Tock
variable [NearlyInternal.ColKernelTheory] [VJet.ColPotential]

/-- Near target implies in edge material and near cylinder, hence quiet. -/
lemma quality (hr : r ≤ 8) (hf : Elevation f) (low : wide.hi - 0.08 * eta ≤ h)
    {x} (hx : score f x ∈ Metric.closedBall (target r h) calmCost) :
    (x ∈ band ∧ ‖Farm.garden.mark x - r‖ ≤ precision) ∧ Quiet x := by
  obtain ⟨m, e, a⟩ := near hx
  have g := marked hr m
  have b : x ∈ band := g.trans (by norm_num)
  refine ⟨⟨b, m.trans (by tfast)⟩, ?_⟩
  obtain ⟨q, hq, rfl⟩ := FarmLaw.layout.covers b
  rw [FarmLaw.layout.level q hq] at g
  rw [hf q ⟨hq, g⟩] at e
  have spot : SpotAt (Farm.chart q) q :=
    ⟨⟨hq, g.trans (by norm_num)⟩, rfl, close_edge low hq.2 e⟩
  exact spot.quiet_of (a.trans (by tfast))

wvariable Dates

/-- Select height label, certify cutoff, and show cylinder sampling using seam chart. -/
lemma reserve (r : 𝓡) (hr : r ∈ Icc 1 8) : ∃ χ, Station r χ := by
  obtain ⟨f, hf, elev⟩ := FarmLaw.layout.elevation
  obtain ⟨h, ⟨edge, slab⟩, low, m⟩ := Launch.Collar.level hr
  rw [← Graft.palette] at slab m
  obtain ⟨χ, c⟩ := exists_cut hf hr.2 h
  refine ⟨χ, c.range, c.reg, c.jet,
    (fun hx => (quality hr.2 elev low (c.support hx)).1),
    (fun hx => (quality hr.2 elev low (c.support hx)).2), ?_⟩
  intro θ z hz
  let q : AsymptoticVector3 := ![z, θ, h]
  let x := Farm.chart q
  have qs : q ∈ Farm.thread.slab := slab
  have val : Farm.thread.ρ (q 2) < 8.5 := m.trans_lt (hr.2.trans_lt (by norm_num))
  have spot : SpotAt x q := ⟨⟨qs, val.trans (by norm_num)⟩, rfl, edge⟩
  have b : ‖lab seam x - aim θ z‖ ≤ blur := by
    obtain ⟨k, hk, eq⟩ := roof_point seam_second spot.edge
    rw [lab, spot.initial, eq]
    exact neck_chart q hz hk
  refine ⟨x, c.on ?_, fun s hs => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by tfast : 0 ≤ blur)).mpr ?_) (by tfast)
    intro i
    fin_cases i
    · have eq : Farm.garden.mark x = r := (FarmLaw.layout.level q qs).trans m
      change ‖Farm.garden.mark x - r‖ ≤ _
      rw [eq, sub_self, norm_zero]; tfast
    · have eq : f x = h := elev q ⟨qs, val⟩
      change ‖eta⁻¹ * f x - eta⁻¹ * h‖ ≤ _
      rw [eq, sub_self, norm_zero]; tfast
    · change ‖roundness (lab seam x) - 0‖ ≤ _
      rw [sub_zero]
      exact roundness_move (by tfast) (by rw [aim_zero, norm_zero]; tfast) b
  · rw [← sub_add_sub_cancel (lab s x) (lab seam x)]
    exact (norm_add_le_max ..).trans (max_le
      ((spot.travel hs seam_second).trans (by tfast)) (b.trans (by tfast)))

end

public theorem step [NearlyInternal.ColKernelTheory] [HarmColAlgebra] :
    WStep (FarApart ChamberSolution.ReportLaw FinaleLaw PromptSet FromArchive
      EmissionCurve.Props Guard.Late.Speeds Launch.Collar
      FarmLaw Graft Story Tock Dates)
    (: API) := by
  filter_upwards
  intros
  exact ⟨reserve⟩

end HarmonicTransfer.Material.Beacon

end

end OAI.MathematicalPhysics.NavierStokes
