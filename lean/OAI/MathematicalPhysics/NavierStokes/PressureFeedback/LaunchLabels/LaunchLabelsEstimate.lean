module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.Episode
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Programme

import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField Asymptotic.Wind HarmonicTransfer BufferedCylinder Cadence
open WindingPlacement LaunchDepth Address Set Metric
open ReferenceMotion (fee)
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

@[expose] public section

open HarmonicTransfer.BufferedCylinder.Deep (Episode)

variable [Scale] [Params]
variable [Address] [Day] [Hall]

/-- Winding episode, in the common labels. -/
def showpiece (e : Deep.Episode) : View where
  L := e.layer
  H := e.play.prog
  Y z := (e.shot z.1.2).motion (e.phase z.1.1) false (U₁ e.i z.2)
  N z := (jacobianWithin univ (U₁ e.i) z.2)ᵀ *ᵥ (e.shot z.1.2).n (e.phase z.1.1) false (U₁ e.i z.2)

/-- The episode is in use on the time interval. -/
structure Live (e : Deep.Episode) (I : Set 𝓡) : Prop where
  law : e.Law
  depth : e.i ≤ t1.m
  open' : IsOpen I
  clock : MapsTo e.phase I e.showtime

end

namespace Live

variable [Scale]

/-!
## The depth price and the label map

In label jets the natural width is `box` (horizontal: depth,
vertical: 1/depth²). Thus the label-coordinate prices are `fee`.
This holds through the whole disk, by Nest's `Print`. We use
slimmer label widths for full joint estimates on the material
solution; indeed we must fit within a ladder-dependent width on
the room labels.
-/

section

/-- Label direction box at depth d. -/
abbrev box (d : ℝ) := window d (d ^ 2)⁻¹

omit [Scale] in
lemma fee_le {d : ℝ} (hd : 1 ≤ d) (j) : fee d j ≤ d ^ 2 := by
  unfold fee; split <;> trop [hd]

lemma dirDerivWithin_box {d : ℝ} (hd : 1 ≤ d) {y : AsymptoticVector3 → AsymptoticVector3} {x A}
    (hy : JetBound (box d) y x A) (j : Fin 3) :
    JetBound (box d) (dirDerivWithin univ (asymptoticUnitVec j) y) x (A * fee d j) := by
  refine hy.dirDerivWithin_of_cost _ (fee_pos (one_pos.trans_le hd) j) fun _ ha => ⟨?_, ?_⟩
  · refine (norm_hor_le _).trans ?_
    rw [norm_smul, norm_asymptoticUnitVec, ha, fee]
    split <;> trop [hd]
  · rw [Pi.smul_apply, norm_smul, ha, fee]
    by_cases hj : 2 = j
    · subst j; simp [asymptoticUnitVec]
    · simp [asymptoticUnitVec, hj]
      exact sq_nonneg _

variable [p : Params] [Address] [Day] [Hall] {e : Deep.Episode} {I : Set 𝓡}

/-- Depth of a piece. -/
abbrev D (e : Deep.Episode) := Deep.draw e.i

abbrev U (e : Deep.Episode) := U₁ e.i

variable [DayOK] [AddressOK] [Ready₁] {x : AsymptoticVector3}

omit [AddressOK] in
lemma imprint (h : LaunchLabels.Live e I) :
    Print (D e) (U e) (k₁ e.i) (a₁ e.i) (fun _ => 0) := by
  simpa only [depth_eq] using Ready₁.print h.depth

lemma addr (h : LaunchLabels.Live e I) (hx : x ∈ disk) :
    CJetOffset (box (D e)) (U e) x 1 := by
  have hd := Deep.one_le_draw e.i
  let P := box (D e)
  -- The longitude component, for which we need only a relative estimate.
  have z : CJetOffset P (fun y => y 2) x (D e ^ 2)⁻¹ := by
    have hp : 0 ≤ (D e ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    refine .ofMap ?_ hp
    refine PositiveOrderJetBound.of_clm (ContinuousLinearMap.proj 2 : AsymptoticVector3 →L[𝓡] 𝓡) ?_ ?_
    · exact norm_zero.trans_le hp
    · exact fun _ hy => hy.2
  have v : CJetOffset P (fun y => U e y 2) x 1 := by
    refine (((z.add_const f0).const_mul (k₁ e.i)).mono ?_).congr ?_
    · rw [h.imprint.k_norm]
      trop [hd]
    · filter_upwards [AddressOK.region.isOpen.mem_nhds hx] with y hy using h.imprint.axial hy
  exact CJetOffset.of_hor (h.imprint.jet hx).toOffset v

lemma addr_col (h : LaunchLabels.Live e I) (hx : x ∈ disk) (j) :
    JetBound (box (D e)) (dirDerivWithin univ (asymptoticUnitVec j) (U e)) x (fee (D e) j) := by
  have h' := dirDerivWithin_box (Deep.one_le_draw e.i) (h.addr hx).offset j
  rw [one_mul] at h'
  refine h'.congr ?_
  filter_upwards with y
  rw [dirDerivWithin_sub_const]

lemma addr_jac (h : LaunchLabels.Live e I) (hx : x ∈ disk) :
    JetBound (box (D e)) (jacobianWithin univ (U e)) x (D e ^ 2) := by
  refine JetBound.of_entry (sq_nonneg _) (fun i j => ?_)
  exact ((h.addr_col hx j).apply i).mono (fee_le (Deep.one_le_draw _) j)

end

/-!
## Label and disc jets in a winding episode

The material layer is plotted over the stress disc. Uniform
room estimates thus give joint material estimates (no loss for
mixed derivatives here). Compose with the label map to get the
bodies of the position and impulse estimates.
-/

section

abbrev Site := (𝓡 × 𝓡) × AsymptoticVector3
abbrev Local := 𝓡 × AsymptoticVector3

variable [p : Params] [Address] [Day] [Hall] {e : Deep.Episode} {I : Set 𝓡}

/-- From our time, tension and particle label to the local variables:
relative tension strength, local time, and room label. -/
def keys (e : Deep.Episode) (z : Site) : 𝓡 × Local :=
  (z.1.2 / e.scale, e.phase z.1.1, U e z.2)

abbrev boxDisc (e : Deep.Episode) : Set Local :=
  closedBall 0 legWidth ×ˢ closedBall 0 e.e.R⁻¹

abbrev rangeDisc (e : Deep.Episode) : Set Local :=
  e.showtime ×ˢ univ

abbrev base (I : Set 𝓡) : Set Site := HyperfiniteJoining.scope I ×ˢ disk

section
variable [DayOK] [FarApart]

lemma maps_key (h : LaunchLabels.Live e I) :
    MapsTo (keys e) (base I) ({z | ‖z‖ < 1} ×ˢ rangeDisc e) := by
  intro z hz
  exact ⟨Deep.tiny_div_radius (slot hz.1) _, h.clock hz.1.1, trivial⟩

omit [FarApart] in
lemma reg_key [Ready₁] (h : LaunchLabels.Live e I) : RegularOn (keys e) (base I) :=
  (RegularOn.id.fst.snd.div (.const _) (fun _ _ => Deep.radius_ne _)).prod
    (((RegularOn.id.fst.fst.sub (.const e.a)).div (.const _) (fun _ _ => (cpowN_pos _).ne')).prod
      (h.imprint.reg.comp RegularOn.id.snd (fun _ hz => hz.2)))

section
omit [Address] [Hall]

omit [FarApart] in
lemma angles_zero (e : Deep.Episode) : 0 ∈ angles (D e) := by
  have hd := Deep.draw_pos e.i
  exact ⟨⟨mem_closedBall_self (by trop [hd]), mem_closedBall_self (by trop [hd])⟩,
    Geo.zero_box hd (by trop [hd])⟩

lemma label_dir {a : 𝓡} (ha : ‖a‖ ≤ e.e.R) :
    MapsTo (a • ·) (rays (D e)) (box (D e)) := by
  rw [Deep.ladder_R] at ha
  rintro y ⟨h₁, h₂⟩
  change a • y ∈ _
  constructor
  · refine (norm_hor_le _).trans ?_
    trop [Deep.one_le_draw e.i, ha, h₁]
  · rw [Pi.smul_apply]; trop [Deep.one_le_draw e.i, ha, h₂]

lemma rays_sub (e : Deep.Episode) : rays (D e) ⊆ box (D e) :=
  fun _ hy => by simpa using label_dir (norm_one.trans_le e.e.R_gt.le) hy

lemma label_map (e : Deep.Episode) (x) :
    PositiveOrderJetBound (angles (D e)) Prod.snd x (box (D e)) :=
  (PositiveOrderJetBound.id (angles_zero e) subset_rfl).snd.mono (rays_sub e)

end

variable [Ready₁] [AddressOK]

/-- Fit into the local direction boxes under the clock and label changes. -/
lemma jet_key (h : LaunchLabels.Live e I) {y} (hy : y ∈ base I) :
    PositiveOrderJetBound (angles (D e)) (keys e) y ({z | ‖z‖ ≤ 1} ×ˢ boxDisc e) := by
  have hi := PositiveOrderJetBound.id (x := y) (angles_zero e) subset_rfl
  refine PositiveOrderJetBound.prod ?_ (.prod ?_ ?_)
  · simp only [div_eq_inv_mul]
    apply hi.fst.snd.const_smul
    intro v hv
    change ‖e.scale⁻¹ • v‖ ≤ 1
    rw [norm_smul, norm_inv, Deep.norm_radius]
    trop [Deep.one_le_draw e.i, mem_closedBall_zero_iff.mp hv]
  · simp only [Deep.Episode.phase_eq]
    apply PositiveOrderJetBound.const_add
    apply hi.fst.fst.const_smul
    intro v hv
    rw [mem_closedBall_zero_iff]
    trop [mem_closedBall_zero_iff.mp hv]
  · obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) (one_pos.trans e.e.R_gt)
    -- Shrink from the wide box to narrow rays to gain smallness in room labels.
    have m := (h.addr hy.2).shrink (r := a)
      (norm_pos_iff.mp (by rw [ha]; exact one_pos.trans e.e.R_gt))
      (rays_sub e) (label_dir ha.le)
    rw [ha, one_div] at m
    exact (m.comp hi.snd).toMap.mono (fun _ => mem_closedBall_zero_iff.mpr)

end

omit [Address] [Hall] in
lemma range_open (e : Deep.Episode) : OpenRep (rangeDisc e) :=
  (openRep_thicken_Icc (Real.exp_pos _) _ _).prod .univ

def Budget (e : Deep.Episode) (I) (f : Site → AsymptoticVector3) (A : ℝ) :=
  RegularOn f (base I) ∧ ∀ y ∈ base I, JetBound (angles (D e)) f y A

variable [DayOK] [AddressOK] [Ready₁] [FarApart]

private lemma joint (h : LaunchLabels.Live e I) (f : 𝓡 → Local → AsymptoticVector3) {A}
    (hf : ∀ z, ‖z‖ < 1 → RegularOn (f (e.scale * z)) (rangeDisc e))
    (hd : ∀ x ∈ rangeDisc e, Disc (fun z => f (e.scale * z) x))
    (hj : ∀ z, ‖z‖ < 1 → ∀ x ∈ rangeDisc e, JetBound (boxDisc e) (f (e.scale * z)) x A) :
    Budget e I (fun y => f y.1.2 (e.phase y.1.1, U e y.2)) A := by
  have reg := Disc.joint (f := fun z => f (e.scale * z)) (range_open e) hf hd
  let F := fun p : 𝓡 × Local => f (e.scale * p.1) p.2
  have eq : (fun y => f y.1.2 (e.phase y.1.1, U e y.2)) = F ∘ keys e := by
    funext y
    simp only [Function.comp_apply, F, keys,
      mul_div_cancel₀ _ (show e.scale ≠ 0 from Deep.radius_ne _)]
  rw [eq]
  refine ⟨reg.comp h.reg_key h.maps_key, fun y hy => ?_⟩
  obtain ⟨h₁, h₂⟩ := h.maps_key hy
  exact (Disc.joint_cjet (range_open e).isOpen reg hd h₂ (fun z hz => hj z hz _ h₂) h₁).comp
    (f := keys e) (h.jet_key hy)

variable [NearlyInternal.ColKernelTheory]

lemma material_position (h : LaunchLabels.Live e I) : Budget e I (showpiece e).Y 1 :=
  joint h (fun σ z => (e.shot σ).motion z.1 false z.2)
    (fun _ hz => (h.law.small hz).ready.motion_reg false)
    (fun x hx => (h.law.project hx.1).motion false x.2)
    (fun _ hz _ hx => (h.law.small hz).ready.motion_jet hx.1 _ _)

lemma material_impulse (h : LaunchLabels.Live e I) :
    Budget e I (showpiece e).N (cost * D e ^ 10) := by
  have n := joint (A := e.e.R) h (fun σ z => (e.shot σ).n z.1 false z.2)
    (fun _ hz => (h.law.small hz).ready.n_reg false)
    (fun x hx => ((h.law.project hx.1).plot.spool.1 false x.2).snd)
    (fun _ hz _ hx => (h.law.small hz).ready.n_jet hx.1 _ _)
  have j := (h.imprint.reg.jacobianWithin_univ AddressOK.region.isOpen).transpose
  refine ⟨(j.comp RegularOn.id.snd (fun _ hy => hy.2)).mulVec n.1, fun y hy => ?_⟩
  refine (((h.addr_jac hy.2).comp (f := Prod.snd) (label_map ..)).transpose.mulVec
    (n.2 y hy)).mono ?_
  rw [Deep.ladder_R]
  trop [Deep.one_le_draw e.i]

end

/-!
## Column estimates

Columns of the positioning map need sharper bounds than follow
from the full joint jet estimates. Here we exploit the stronger
price of the room-space Jacobian, via comparison with pure motion.
-/

section

variable [p : Params] [Day] [Hall]

/-- Actual motion in room labels. -/
def actual (e : Deep.Episode) (t : 𝓡) :=
  (e.shot 0).motion (e.phase t) false

/-- Pure motion in room labels. -/
def nominal (e : Deep.Episode) (t : 𝓡) :=
  e.playback.chart (e.phase t) false

variable {e : Deep.Episode} {I : Set 𝓡} {t : 𝓡} {x : AsymptoticVector3}

lemma reg_actual [NearlyInternal.ColKernelTheory] (h : LaunchLabels.Live e I) (ht : t ∈ I) (x) :
    RegularAt (actual e t) x :=
  (h.law.atZero.ready.motion_jet (h.clock ht) false x).reg.comp
    ((RegularAt.const _).prod RegularAt.id)

variable [DayOK] [FarApart]

lemma actual_second [NearlyInternal.ColKernelTheory] (h : LaunchLabels.Live e I) (ht : t ∈ I) (x v) :
    ‖dirDerivWithin univ v (jacobianWithin univ (actual e t)) x‖ ≤ cost * ‖v‖ := by
  refine (h.law.atZero.second (h.clock ht) false x v).trans ?_
  change max (e.e.L ^ 2) (e.e.R * (Deep.delta / D e)) * ‖v‖ ≤ _
  rw [Deep.ladder_L, Deep.ladder_R]
  trop [Deep.one_le_draw e.i]

lemma nominal_jac (h : LaunchLabels.Live e I) (t x) :
    ‖jacobianWithin univ (nominal e t) x‖ ≤ rate := by
  have eq : nominal e t = e.play.f t ∘ e.playback.base false := by
    unfold nominal
    rw [e.phase_eq]
    rfl
  rw [eq]
  have b : JetBound {v | ‖v‖ ≤ 1} (e.playback.base false) x 1 :=
    (h.law.atZero.ready.playback.base false).cjet x
  have f : JetBound (closedBall 0 (Day.loom.turns ^ 3)⁻¹) (e.play.f t)
      (e.playback.base false x) 1 :=
    (h.law.play.control_f.jet t b.norm).right fun _ hv =>
      ⟨mem_closedBall_self h.law.play.time_pos.le, hv⟩
  rw [jacobianWithin_comp f.reg.diff b.reg.diff]
  refine (norm_matMul_le ..).trans ?_
  trop [(f.cjac h.law.play.space_pos subset_rfl).norm,
    (b.cjac one_pos (fun _ => mem_closedBall_zero_iff.mp)).norm,
      DayOK.mesh, BufferedCylinder.one_lt_turns]

lemma actual_jac [NearlyInternal.ColKernelTheory] (h : LaunchLabels.Live e I) (ht : t ∈ I) (x) :
    ‖jacobianWithin univ (actual e t) x‖ ≤ rate := by
  refine um_transfer (h.nominal_jac t x) (h.law.atZero.jac_close (h.clock ht) false x) ?_
  trop [Deep.size_pos e.i, Deep.size_le e.i, (e.shot 0).e.one_lt]

variable [Address] [AddressOK] [Ready₁] [NearlyInternal.ColKernelTheory]

omit [FarApart] in
lemma col (h : LaunchLabels.Live e I) (ht : t ∈ I) (hx : x ∈ disk) (j) :
    (showpiece e).F (t, 0) x *ᵥ asymptoticUnitVec j =
      jacobianWithin univ (actual e t)
        (U e x) *ᵥ dirDerivWithin univ (asymptoticUnitVec j) (U e) x := by
  rw [View.F, jacobianWithin_mulVec, jacobianWithin_mulVec]
  exact (h.reg_actual ht _).cdr.dirDerivWithin_comp (h.addr hx).reg.cdr (mapsTo_univ ..) _

lemma transverse (h : LaunchLabels.Live e I) (ht : t ∈ I)
    (hx : x ∈ disk) {j : Fin 3} (hj : j ≠ 2) (k) :
    ‖dirDerivWithin univ (asymptoticUnitVec j)
      (fun y => (showpiece e).F (t, 0) y *ᵥ asymptoticUnitVec k) x‖ ≤
      cost / D e * fee (D e) k := by
  have r := (h.reg_actual ht (U e x)).cjac
  have b := h.addr_col hx k
  have eq : (fun y => (showpiece e).F (t, 0) y *ᵥ asymptoticUnitVec k) =ᶠ[𝓝 x]
      (fun y => jacobianWithin univ (actual e t)
        (U e y) *ᵥ dirDerivWithin univ (asymptoticUnitVec k) (U e) y) := by
    filter_upwards [AddressOK.region.isOpen.mem_nhds hx] with y hy using h.col ht hy k
  have eqn := (r.comp (h.addr hx).reg).cdr.dirDerivWithin_mulVec b.reg.cdr (asymptoticUnitVec j)
  rw [dirDerivWithin_congr_near eq, eqn, r.cdr.dirDerivWithin_comp
    (h.addr hx).reg.cdr (mapsTo_univ ..)]
  have ht' : fee (D e) j = (D e)⁻¹ := ite_eq_right hj
  have hd := Deep.one_le_draw e.i
  apply um_add
  · refine (norm_mulVec_le ..).trans ?_
    trop [h.actual_second ht (U e x)
      (dirDerivWithin univ (asymptoticUnitVec j) (U e) x), (h.addr_col hx j).norm,
      b.norm, ht']
  · refine (norm_mulVec_le ..).trans ?_
    trop [h.actual_jac ht (U e x), (dirDerivWithin_box hd b j).norm,
      ht', hd, fee_pos (Deep.draw_pos e.i) k]

public lemma reg_y (h : LaunchLabels.Live e I) :
    RegularOn (showpiece e).Y (HyperfiniteJoining.scope I ×ˢ disk) := h.material_position.1

public lemma reg_n (h : LaunchLabels.Live e I) :
    RegularOn (showpiece e).N (HyperfiniteJoining.scope I ×ˢ disk) := h.material_impulse.1

public lemma focus (h : LaunchLabels.Live e I) (ht : t ∈ I) (hx : x ∈ disk) :
    (showpiece e).Focus (R₁ e.i) t x := by
  rw [depth_eq]
  have hz : ((t, 0), x) ∈ base I := ⟨⟨ht, mem_ball_self (Real.exp_pos _)⟩, hx⟩
  refine ⟨h.material_position.2 _ hz, h.material_impulse.2 _ hz,
    fun j => ?_, h.transverse ht hx⟩
  rw [h.col ht hx]
  refine (norm_mulVec_le ..).trans ?_
  trop [h.actual_jac ht (U e x), (h.addr_col hx j).norm]

end

end Live
end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
