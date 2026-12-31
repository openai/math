module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint.Site
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

/-!
# Template in pinned coordinates (EFill.2)

Internal implementation for `Third.Fill.Raw`.

* Construct the template (`pretop`): match the taper to the
  regular clipping exactly in a patch. In aligned variables, on
  the drum95 wedge, close to the shaft, they are both very close
  to station remainder. Thus their small difference (cut off
  in this patch, extended by CK) provides a correction
  which preserves the taper bounds through high orders.
  Then compose into Eulerian coordinates, adjusting derivative
  costs to allow for the new clipping components and coordinates.
* Then for the premetric (`preg`), paste the actual clip into
  this template, on the level 84 wedge. They already agree in
  a clear zone (within the patch, tiny ρ or large |v|).
  So on work 80 every point has a single-formula germ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Epoch Price VDom

open Wedge Cyl Set Filter Topology Gauge
open scoped Accelerate

epoch_bundle Edge where
  site := Site.usually
  clip := clipPatch
  nom := nomClip
  uncut := uncutBook
  wedges := Ep.wedges

attribute [local instance] Edge.site Site.regular

variable [Epoch] [Edge]

omit [Edge] in
lemma legal : Ev (‖tuned‖ ≤ 1) := .all tuned_norm

lemma book : UncutBook tuned := Edge.uncut _ legal

lemma maps : MapBook uframe chart chartInv := book.raw.maps

/-! ## Actual coordinate maps compared with the station -/

/-- Persistent K-exponent for power-small errors (through Nook and Seal). -/
@[price_unfold] abbrev accuracy : ℝ := -0.40*a
omit [Edge] in
lemma accuracy_neg : accuracy < 0 := by price only [a_pos]

section
omit [Epoch] [Edge]

/-- The tube for comparing metrics. Works equally in aligned and Eulerian coordinates. -/
abbrev Here (x : ℋ (X 4)) : Prop := Ev (x ∈ tube 0.6)

variable {x : ℋ (X 4)}

lemma Here.room (hx : Here x) : Ev (x ∈ tube 0.7) := grow hx (by norm_num)
lemma Here.unit (hx : Here x) : Ev (x ∈ tube 1) := grow hx (by norm_num)

lemma here {x : ℋ (X 4)} (h : Ev (x ∈ tube 0.4)) : Here x :=
  grow h (by norm_num)

end

variable {x : ℋ (X 4)}

lemma Here.phi (hx : Here x) : Here (φ x) := φ_tube hx (by norm_num)

lemma Here.inv (hx : Here x) : Here (chartInv x) := by
  evt [hx, maps.right, maps.valid] with hx right valid
  by_contra! far
  have hr : 0.33 ≤ rad (chartInv x) := le_trans (by norm_num) (le_of_not_ge far)
  have fixed : chart (chartInv x) = chartInv x := by
    rw [chart, chartOn, Source.chart,
      (valid _).fwd_support _ (Aug.Play.Charts.far hr), X.cons_tail]
  exact far ((right x).symm.trans fixed ▸ hx)

variable [Ladder]

omit [Edge] in
private lemma coord_cash {f : ℋ (X 4 → X 4)}
    (h : K.g.Sym ⊤ f x (fun _ => RI) (H.val ^ (-0.55 : ℝ))) :
    K.g.Sym coat f x 1 (K.val ^ accuracy) := by
  simp only [RI, H_pow] at h
  exact cash h le_top (by unfold σI; price only) (by unfold σI; vdom)

lemma chart_close (x : ℋ (X 4)) :
    K.g.Sym coat (chart - φ) x 1 (K.val ^ accuracy) :=
  coord_cash (maps.close_chart x)

lemma inv_close (x : ℋ (X 4)) :
    K.g.Sym coat (chartInv - ψ) x 1 (K.val ^ accuracy) :=
  coord_cash (maps.close_inv x)

lemma chart_dist (x : ℋ (X 4)) :
    K.Bd accuracy (dist (chart x) (φ x)) := by
  simp only [dist_eq_norm]
  exact .of_dom (chart_close x).val.norm

omit [Edge] [Ladder] in
private lemma drift_of_close {f g : ℋ (X 4 → X 4)}
    (diff : K.g.Sym coat (f - g) x 1 (K.val ^ accuracy))
    (dg : ζ.g.Drift ⊤ g x 1 1) :
    ζ.g.Drift coat f x 1 1 := by
  have h := symζ diff accuracy_neg 0
  simp only [Real.rpow_zero] at h
  simpa using h.drift.add (dg.lower le_top)

lemma chart_drift (hx : Here x) : ζ.g.Drift coat chart x 1 1 :=
  drift_of_close (chart_close x) (φ_drift hx.room)

lemma inv_drift (hx : Here x) : ζ.g.Drift coat chartInv x 1 1 :=
  drift_of_close (inv_close x) (ψ_drift hx.room)

omit [Edge] [Ladder] in
lemma driftK {f : ℋ (X 4 → X 4)} {k : ℕ∞}
    (h : ζ.g.Drift k f x 1 1) : K.g.Drift k f x 1 1 :=
  ⟨h.uc, fun _ a b _ => domK (h.bound _ a b)⟩

lemma inv_cost (x : ℋ (X 4)) :
    K.g.Fits ⊤ chartInv x (fun _ => K.val ^ (1.7*p)) (fun _ => K.val ^ (1.6*p)) := by
  have base : K.g.Drift ⊤ id x (fun _ => RI) 1 :=
    Drift.id.cost fun _ => by simp only [RI, H_pow, σI]; vdom
  have coarse : K.g.Drift ⊤ chartInv x (fun _ => RI) 1 := by
    simpa using! (maps.high_inv x).drift.add base
  apply Drift.fits (s := K.val ^ (-1.6*p)) _ (fun _ => by vdom)
  refine coarse.reprice ?_ ?_ <;> intro <;> simp only [RI, H_pow, σI] <;> vdom

/-! ## Wedge correction -/

section
open scoped Dominance
omit [Ladder]

omit [Epoch] [Edge] in
lemma level95 : (95 : ℝ) ∈ levels := by constructor <;> norm_num

lemma safe : K.Safe gate := by
  obtain ⟨C, geom⟩ := Edge.wedges.point
  apply Scale.safe_bestPast_of_geom C
  refine geom.mono fun h => ?_
  have d := (h.drum level95).sturdy
  exact ⟨h.one_le, d.toSound.isClosed_wedge, d.hCones .wedge⟩

omit [Edge]

lemma nap_pos : Ev (0 < nap) := ppos ..

lemma nap_sym (x : ℋ (X 4)) : K.g.Sym ⊤ (fog shaft nap) x 1 1 := by
  refine (fog_sym K.g nap_pos _ _).cost fun _ => ?_
  have : K.Mag 0 nap := zeta_powK _
  simp only [Pi.one_apply]
  dominance only [this]

end

omit [Edge] in
lemma nap_small : Ev (2 * nap < rimDelta ^ (0.1*α)) := by
  unfold nap
  simp_rw [delta_pow]; vdom

omit [Edge] in
lemma clip_fits [Cur] : rimDelta ^ (0.1*α) < ζ.val ^ (-haze) := by
  rw [delta_pow]
  exact Real.rpow_lt_rpow_of_exponent_lt ζ.one_lt (by price only)

omit [Ladder] in
lemma core_eq : Ev (still.rem = core) := by
  evt [Site.rates, Site.period] with hr hp
  unfold still
  rw [← hr, ← hp]
  rfl

lemma mismatch_est (hx : Ev (x ∈ gate.D)) :
    K.g.Sym coat mismatch x 1 (K.val ^ accuracy) ∧
    K.g.Sym ⊤ mismatch x (fun _ => K.val ^ (1.6*p)) 1 := by
  by_cases h : Ev (x ∈ trimPatch)
  · have hazy : Ev (gapX x ≤ ζ.val ^ (-haze)) :=
      h.mono fun i => i.2.trans clip_fits.le
    have tiny := in_haze hazy
    constructor
    · have base : UCAt coat still.rem x :=
        ((core_sym tiny).uc.lower (show (coat : ℕ∞) ≤ _ by norm_cast; price only)).congr
          (core_eq.mono fun e => by rw [e])
      have hc : K.g.Sym coat (gClipReg ∘ chart - core) x 1 (K.val ^ accuracy) :=
        ((Edge.clip.low h base).mono (by vdom)).congr
          (core_eq.mono fun e => by rw [e])
      have hd : K.g.Sym coat (gClipReg ∘ chart - silk) x 1 (K.val ^ accuracy) := by
        simpa using! hc.sub ((silk_core hazy).mono (by vdom))
      simpa only [one_mul] using! ((nap_sym x).lower le_top).smul hd
    · have hc := Edge.clip.reg.sym (by price only) x h
      simp only [View.of, Real.rpow_zero, mul_one] at hc
      have hs := silk_cost (grow tiny.small (show (0.33 : ℝ) ≤ 0.6 by norm_num))
      exact (((nap_sym x).cost (fun _ => by simp only [Pi.one_apply]; vdom)).smul
        (hc.sub (hs.cost (fun _ => by vdom)))).mono (by vdom)
  · have off : Ev (mismatch =ᶠ[𝓝 x] 0) := by
      evt [Ev.not_iff.mpr h, hx, nap_pos, nap_small] with far i p s
      have gap : 2 * nap ≤ gapX x :=
        le_of_not_gt fun g => far ⟨i, (g.trans s).le⟩
      filter_upwards [fog_far p gap] with y hy
      simp [mismatch, hy]
    exact ⟨Sym.zero.congr off, Sym.zero.congr off⟩

lemma correction_low (x : ℋ (X 4)) :
    K.g.Sym coat correction x 1 (K.val ^ accuracy) :=
  safe.extend_sym (r := 1) (by vdom) fun y hy => (mismatch_est (hy.mono fun i => i.1)).1

lemma correction_cost (x : ℋ (X 4)) :
    K.g.Sym ⊤ correction x (fun _ => K.val ^ (1.6*p)) 1 :=
  safe.extend_sym (by vdom) fun y hy => (mismatch_est (hy.mono fun i => i.1)).2

/-! ## Bounds and exactness in pinned coordinates -/

lemma pinned_cost (hx : Here x) :
    K.g.Sym ⊤ pinned x (fun _ => K.val ^ (1.6*p)) 1 :=
  ((silk_cost hx).cost (fun _ => by vdom)).add (correction_cost x)

lemma pinned_high (hx : Here x) :
    ζ.g.Sym coat pinned x 1 (ζ.val ^ (0.02*α)) :=
  (silk_high hx).add (symζ (correction_low x) accuracy_neg _)

lemma pinned_low (hx : Here x) :
    ζ.g.Sym quart (pinned - full) x 1 (ζ.val ^ (-5 : ℝ)) := by
  simp only [pinned, add_sub_right_comm]
  exact (silk_low hx).add ((symζ (correction_low x) accuracy_neg _).lower
    (by norm_cast; price only))

lemma pinned_core (hx : Ev (gapX x ≤ ζ.val ^ (-haze))) :
    K.g.Sym coat (pinned - core) x 1 (K.val ^ accuracy) := by
  simp only [pinned, add_sub_right_comm]
  exact ((silk_core hx).mono (by vdom)).add (correction_low x)

section
omit [Ladder]

/-- Exact agreement with regular clipping within the nap (on drum wedge). -/
lemma pinned_exact : Ev (∀ x ∈ (drum 95).wedge, gapX x ≤ nap →
    pinned x = gClipReg (chart x)) := by
  evt [safe.1, nap_pos] with valid pos
  intro x hx tiny
  rw [pinned, Pi.add_apply, correction, valid.extend_eq _ hx]
  simp [mismatch, (fog_near pos tiny).eq_of_nhds]

omit [Epoch] [Edge] in
lemma per_comp {t : ℝ} {f : ER.TenF} {a : X 4 → X 4}
    (hf : Periodic f t) (ha : Periodic (a-id) t) : Periodic (f ∘ a) t := by
  intro x
  have h : a (x+X.cons t 0) = a x + X.cons t 0 := by
    simpa [← add_assoc] using sub_eq_iff_eq_add.mp (ha x)
  exact (congrArg f h).trans (hf _)

lemma per_pinned : Ev (Periodic pinned Δ) := by
  obtain ⟨C, h⟩ := Edge.wedges.point
  evt [h, per_silk, Edge.clip.per_reg, maps.periodic_chart, safe.1, nap_pos]
    with geom s c m hv p
  have e : Periodic mismatch Δ := by
    intro x
    simp only [mismatch, Pi.sub_apply, per_fog p Δ x, per_comp c m x, s x]
  have a : Periodic correction Δ :=
    hv.extend_periodic (fun _ => Drum.wedge_echo _ _ (geom.echo 95)) e
  exact s.add a

end

/-! ## Composition: the Eulerian template -/

omit [Ladder] in
lemma per_template : Ev (Periodic template Δ) :=
  (per_pinned.and maps.periodic_inv).mono fun ⟨p, i⟩ => per_comp p i

lemma template_cost (hx : Here x) :
    K.g.Sym ⊤ template x (fun _ => K.val ^ (1.7*p)) 1 :=
  (pinned_cost hx.inv).comp (inv_cost x)

lemma template_high (hx : Here x) :
    ζ.g.Sym coat template x 1 (ζ.val ^ (0.02*α)) :=
  (pinned_high hx.inv).comp (inv_drift hx).fits_one

/-- Replacing either inverse map by the other, anywhere on the tube,
is cheap through high orders in the K calculus. We use this also to compare
an Eulerian quantity at the two *forward* images (`shift`). -/
lemma inv_replace {f : ℋ ER.TenF} {k : ℕ∞}
    (hk : k ≤ coat) (hx : Here x)
    (hf : ∀ y : ℋ (X 4), Here y → K.g.Sym (k+1) f y 1 1) :
    K.g.Sym k (f ∘ chartInv - f ∘ ψ) x 1 (K.val ^ accuracy) := by
  refine Sym.comp_sub_one ((inv_close x).lower hk)
    (driftK ((inv_drift hx).lower hk)) (driftK ((ψ_drift hx.room).lower le_top)) ?_
  intro y hy
  refine (hf y ?_).drift
  evt [hx.inv, ψ_tube hx (by norm_num), hy] with i p s
  exact (tube_convex _).segment_subset p i s

/-- Actual Eulerian to stationary Eulerian, holding aligned coordinates fixed. -/
abbrev origin : ℋ (X 4 → X 4) := φ ∘ chartInv

lemma shift {f : ℋ ER.TenF} {k : ℕ∞}
    (hk : k ≤ coat) (hx : Here x)
    (hf : ∀ y : ℋ (X 4), Here y → K.g.Sym (k+1) f y 1 1) :
    K.g.Sym k (f ∘ origin - f) x 1 (K.val ^ accuracy) := by
  have reg (y : ℋ (X 4)) (hy : Here y) : K.g.Sym (k+1) (f ∘ φ) y 1 1 :=
    (hf _ hy.phi).comp (driftK ((φ_drift hy.room).lower le_top)).fits_one
  apply (inv_replace hk hx reg).congr
  evt [Site.good] with good
  exact Eventually.of_forall (fun y => by simp [origin, good.solves.charts.phi_psi y])

lemma shift_home {k : ℕ∞} (hk : k+1 ≤ low) (hx : Here x) :
    K.g.Sym k (home ∘ origin - home) x 1 (K.val ^ accuracy) :=
  shift ((le_self_add.trans hk).trans (by norm_cast; price only)) hx
    (fun _ hy => symK ((home_sym hy.room).lower hk))

/-- Low jets close to station, much better than a rim thickness;
this helps preserve outflow. -/
lemma template_low (hx : Here x) :
    ζ.g.Sym quart (template - home) x 1 (ζ.val ^ (-5 : ℝ)) := by
  have aligned : ζ.g.Sym quart (template - home ∘ origin) x 1 (ζ.val ^ (-5 : ℝ)) :=
    (pinned_low hx.inv).comp ((inv_drift hx).lower (by norm_cast; price only)).fits_one
  simpa using! aligned.add (symζ (shift_home (by norm_cast; price only) hx) accuracy_neg _)

lemma pinned_K (hx : Here x) : K.g.Sym coat pinned x 1 1 :=
  (symK (pinned_high hx)).mono (by vdom [zeta_powK (0.02*α)])

lemma template_K (hx : Here x) : K.g.Sym coat template x 1 1 :=
  (pinned_K hx.inv).comp (driftK (inv_drift hx)).fits_one

section
omit [Ladder]

omit [Epoch] [Edge] in
lemma level80 : (80 : ℝ) ∈ levels := by constructor <;> norm_num

lemma work_small {r : ℋ ℝ} (hr : Ev (r ∈ levels)) (hx : Ev (x ∈ work r)) :
    Here x := by
  obtain ⟨C, h⟩ := Edge.wedges.point
  refine grow (r := 0.3) ?_ (by norm_num)
  evt [h, hr, hx]
  exact (h.work _ hr).small hx

lemma work80 (hx : Ev (x ∈ work 80)) : Here x :=
  work_small (.all level80) hx

end

lemma template_band : (View.of K (work 80)).Band (root+490) (1.7*p) 0 template := by
  refine View.Reg.renew (Edge.wedges.work_reg (.all level80)) ?_ ?_
  · refine ⟨0, View.Band.of_sym (fun x hx => ?_)⟩
    simpa [View.of] using template_cost (work80 hx)
  · intro x hx
    simpa [View.of, Pi.one_def] using! (template_K (work80 hx)).lower
      (show ((root+490 : ℕ) : ℕ∞) ≤ coat by norm_cast; price only)

/-! ## The premetric: pasting along the clip patch -/

abbrev stages := Icc (0.1 : ℝ) 80

/-- Pointwise data for the gluing proof (geometric constants,
exactness on the patch, clip clearance). -/
structure Cache [Cur] (C : ℝ) : Prop extends WedgesAt C where
  wide : 10000 ≤ rimWidth
  swell : nap < rimDelta ^ (0.1*α)
  quiet : rimDelta ^ (0.4*α) < nap
  small : rimDelta ^ (0.7*α) < nap
  tiny : K.val ^ (-1.8*p) < K.val ^ (-1.1*p)
  paint (y) : y ∈ (drum 95).wedge → gapX y ≤ nap →
    template (Ep.chart y) = gClipReg (Ep.chart y)
  clean (y) : y ∈ trimPatch →
    (0.0005 * rimWidth * (drum 95).ρ y ≤ |(drum 95).v y| ∨
      (drum 95).ρ y ≤ K.val ^ (-1.1*p)) →
    gClip (Ep.chart y) = gClipReg (Ep.chart y)

lemma cache : ∃ C : ℝ, Ev (Cache C) := by
  obtain ⟨C, h⟩ := Edge.wedges.geom
  refine ⟨C, ?_⟩
  evt [h, rimWidth_large 10000, pinned_exact, Edge.clip.clear] with geom w pin clean
  refine ⟨geom, w, ?swell, ?quiet, ?small, ?_, ?_, ?_⟩
  case swell | quiet | small =>
    rw [delta_pow]
    exact Real.rpow_lt_rpow_of_exponent_lt ζ.one_lt (by price only)
  · exact Real.rpow_lt_rpow_of_exponent_lt K.one_lt (by price only)
  · intro y hy hz; simpa [template, geom.left y] using pin y hy hz
  · exact fun y a b => (clean y a b).eq_of_nhds

section
omit [Edge] [Ladder] [Epoch]

lemma stage {r : ℝ} (h : r ∈ stages) : r ∈ levels :=
  ⟨h.1, h.2.trans (by norm_num)⟩

lemma level84 : (84 : ℝ) ∈ levels := by constructor <;> norm_num

end

namespace Cache

omit [Edge] [Ladder]
variable [Cur] {C r : ℝ} (h : Cache C)

include h

lemma edge (hr : r ∈ levels) (hle : r ≤ 84) :
    (play chart r).wedge ⊆ (drum 95).wedge :=
  (h.pair h.near h.station_near _ hr _ level95
    (by linarith only [hle]) (Or.inr (by linarith only [rimDelta_lt_one, hle]))).wedge

omit h in
lemma eq84 : EqOn pre gClip (wedge 84) := by
  intro x hx; simp [pre, hx]

lemma eq80 : EqOn pre gClip (wedge 80) :=
  eq84.mono (h.mono level80 level84 (by norm_num))

lemma punct {x : X 4} (hx : x ∈ Wpunct 80) : pre =ᶠ[𝓝 x] gClip := by
  have m := h.strict level80 level84 (by norm_num) hx
  filter_upwards [mem_interior_iff_mem_nhds.mp m] with x hx
  exact eq84 ((h.level _ level84).punct x |>.mp hx).1

/-- A region where the paste has no effect on the template. -/
def clearZone : Set (X 4) :=
  {y | gapX y < nap ∧
    (0.0005 * rimWidth * (drum 95).ρ y < |(drum 95).v y| ∨
    (drum 95).ρ y < K.val ^ (-1.1*p))}

lemma clear_open : IsOpen clearZone := by
  have c := (h.drum level95).sturdy.toSound.ρ_reg.continuous
  exact (isOpen_lt gapX_cts continuous_const).inter
    ((isOpen_lt (continuous_const.mul c)
      (drum 95).v_reg.continuous.abs).union (isOpen_lt c continuous_const))

lemma clear_germ {x : X 4} (hx : chartInv x ∈ clearZone) : pre =ᶠ[𝓝 x] template := by
  have c : Continuous chartInv :=
    (LipschitzWith.of_dist_le_mul (K := ⟨C, zero_le_one.trans h.one_le⟩)
      (h.fits h.near).inv_lip).continuous
  filter_upwards [(h.clear_open.preimage c).mem_nhds hx] with z hz
  by_cases e : z ∈ wedge 84
  · rw [eq84 e]
    have i := h.edge level84 le_rfl (((h.level _ level84).wedge_mem z).mp e)
    rw [← h.right z]
    exact (h.clean _ ⟨i, (hz.1.trans h.swell).le⟩
      (hz.2.imp le_of_lt le_of_lt)).trans (h.paint _ i hz.1.le).symm
  · simp [pre, e]

structure Gap (D : Drum) (y : X 4) : Prop where
  patch : gapX y < D.patch
  up : D.hi (D.θ y) < D.v y
  punct : y ∈ D.punct
  small : gapX y < nap

lemma cavity (hr : r ∈ levels) {x} (hx : x ∈ work r \ wedge r) :
    Gap (play chart r) (chartInv x) := by
  let D := play chart r
  let y := chartInv x
  have L := h.level r hr
  have w := h.play h.near r hr
  have in_ : y ∈ D.full := (L.full x).mp hx.1
  have out : y ∉ D.wedge := fun e => hx.2 ((L.wedge_mem x).mpr e)
  have ⟨patch, up⟩ : ‖D.rel y‖ < D.patch ∧ D.hi (D.θ y) < D.v y := by
    by_contra! h
    exact out ⟨in_, h⟩
  refine ⟨patch, up, ?_, ((w.cavity _ in_ patch.le up.le).2.trans_lt h.small)⟩
  intro E
  have : D.rel y = 0 := sub_eq_zero.mpr E
  simp [Drum.θ, Drum.v, this] at up

lemma cavity_germ (hr : r ∈ levels) {x} (hx : x ∈ work r \ wedge r) :
    pre =ᶠ[𝓝 x] template := by
  let D := play chart r
  let y := chartInv x
  have g := h.cavity hr hx
  refine h.clear_germ ⟨g.small, Or.inl ?_⟩
  change 0.0005 * rimWidth * D.ρ y < |D.v y|
  have s : D.Sound := (h.play h.near r hr).sturdy.toSound
  have p := s.ρ_nonneg y
  have patch : ‖D.θ y‖ ≤ D.patch :=
    (max_le_iff.mp ((D.norm_rel y).symm.trans_le g.patch.le)).2
  have exponent : 0 ≤ barrierExp D.b :=
    div_nonneg (s.weights 0).1.le (by norm_num)
  have cost : D.ρ y ^ barrierExp D.b ≤ 1 :=
    Real.rpow_le_one p (s.patch_ρ patch).le exponent
  have : 0.0005 * rimWidth ≤ D.upper - D.ρ y ^ barrierExp D.b := by
    change _ ≤ 0.01 * r * rimWidth - _
    price only [cost, h.wide, hr.1]
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_left this p).trans_lt g.up).trans_le (le_abs_self _)

lemma quiet_germ (r : ℝ) (y : X 4) :
    let D := play chart r
    ‖D.rel y‖ ≤ rimDelta ^ (0.4*α) →
    D.v y ≤ D.lo (D.θ y) ∨ D.ρ y ≤ K.val ^ (-1.8*p) →
    pre =ᶠ[𝓝 (chart y)] template := by
  intro D hy hz
  apply h.clear_germ
  rw [h.left y]
  refine ⟨hy.trans_lt h.quiet, ?_⟩
  have tiny : 0 < K.val ^ (-1.1*p) := Real.rpow_pos_of_pos K.pos _
  change 0.0005 * rimWidth * D.ρ y < |D.v y| ∨ _
  rcases hz with lo | small
  · by_cases hy : D.ρ y ≤ 0
    · exact Or.inr (hy.trans_lt tiny)
    left
    change _ ≤ D.ρ y * (-0.05 * rimWidth - D.ρ y ^ barrierExp D.b) at lo
    price only [hy, h.wide, lo, Real.rpow_nonneg (not_le.mp hy).le (barrierExp D.b)]
  · exact Or.inr (small.trans_lt h.tiny)

lemma split {x} (hx : x ∈ work 80) :
    pre =ᶠ[𝓝 x] template ∨
    (pre =ᶠ[𝓝 x] gClip ∧ chartInv x ∈ (drum 95).wedge) := by
  by_cases e : x ∈ wedge 80
  · have L := h.level _ level80
    by_cases he : x = poleAxis (x 0)
    · left; rw [he]
      let D := play chart 80
      exact h.quiet_germ 80 (D.axis _) (by
        rw [D.rel_axis, norm_zero]
        exact Real.rpow_nonneg h.delta.le _) (Or.inl (by rw [D.v_axis, D.θ_axis, D.lo_zero]))
    · right
      exact ⟨h.punct ((L.punct x).mpr ⟨e, he⟩),
        h.edge level80 (by norm_num) ((L.wedge_mem x).mp e)⟩
  · left; exact h.cavity_germ level80 ⟨hx, e⟩

end Cache

lemma per_pre : Ev (Periodic pre Δ) := by
  obtain ⟨C, h⟩ := cache
  evt [h, Edge.clip.per, per_template] with h c t
  intro x
  have ee : x + X.cons Δ 0 ∈ wedge 84 ↔ x ∈ wedge 84 := ((h.level _ level84).echo x).to_iff
  classical
  exact if_congr ee (c x) (t x)

lemma regular (hx : Ev (x ∈ work 80)) : UCAt ⊤ pre x := by
  obtain ⟨C, h⟩ := cache
  have cases := (h.and hx).mono fun p => p.1.split p.2
  rcases Ev.or_iff.mp cases with m | m
  · exact (template_cost (work80 hx)).uc.congr m
  · have f := Edge.nom.band.sym (by price only) x (m.mono fun p => p.2)
    exact f.uc.congr (m.mono fun p => p.1)

/-! ## Clip values on wedge -/

lemma clip_close (hx : Ev (x ∈ tube 1)) (e : Ev (chartInv x ∈ (drum 95).wedge)) :
    K.Bd accuracy ((gClip-home) x) := by
  have t := (book.raw.host.close_tube x hx).val
  have n := (book.raw.u.low_noise x).val
  have c := (View.low_of.mp Edge.nom.low x e).val
  simp only [H_pow] at t n
  simp only [Pi.sub_apply] at t n c ⊢
  unfold gU at c
  unfold home
  vdom [t, n, c]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint
