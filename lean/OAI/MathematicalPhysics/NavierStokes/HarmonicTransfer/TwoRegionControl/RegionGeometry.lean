module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Input
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Geometry of the slab, reserve and strip

Elementary lemmas about slab regions, including the action of
stretching coordinates. Also reserve geometry on the same regions:
see `Input`. If the return data are compatible (`Cove`), then emitting
material the way we specified for the strip will in particular supply the
reserve, by geometry alone. And the backward map to the subreserve
(through the return and along that emitting prescription) is contracting.
See `Cove.fromSub_lip`. Compare Paper II, CW.r2.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TwoRegionControl

open Set Metric Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

/-! ## Stretching, slab and room geometry -/

section

section Stretch

lemma stretch_stretch (j k) (x : AsymptoticVector3) :
    stretch j (stretch k x) = stretch (j * k) x := by
  simp [stretch, mul_assoc, mul_left_comm]

lemma stretch_one : stretch 1 = id := by
  ext x i
  fin_cases i <;> simp [stretch]

lemma stretch_inv {k} (hk : k ≠ 0) (x) : stretch k⁻¹ (stretch k x) = x := by
  rw [stretch_stretch, inv_mul_cancel₀ hk, stretch_one]; rfl

lemma stretch_inv' {k} (hk : k ≠ 0) (x) : stretch k (stretch k⁻¹ x) = x := by
  rw [stretch_stretch, mul_inv_cancel₀ hk, stretch_one]; rfl

lemma stretch_aim {Q} (hQ : Q ≠ 0) (s) :
    stretch Q (aim Q s) = fullStretch Q s := by
  simp [stretch, aim, fullStretch, mul_inv_cancel_left₀ hQ]

lemma regular_aim (Q) : Regular (aim Q) := by
  unfold aim
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma regular_stretch (k) : Regular (stretch k) := by
  unfold stretch
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma regularOn_stretch :
    RegularOn (Function.uncurry stretch) {p | p.1 ≠ 0} := by
  change RegularOn (fun p : 𝓡 × AsymptoticVector3 => stretch p.1 p.2) _
  unfold stretch
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := exact fun _ h => h)

lemma dirDerivWithin_stretch (k x v) :
    dirDerivWithin univ v (stretch k) x = stretch k v := by
  unfold stretch
  chain_cd
  simp

lemma det_stretch {k} (hk : k ≠ 0) (x) :
    (jacobianWithin univ (stretch k) x).det = 1 := by
  simp [Matrix.det_fin_three, jacobianWithin, dirDerivWithin_stretch, asymptoticUnitVec, stretch, hk]

end Stretch

lemma norm_le_triplet {x : AsymptoticVector3} {r : ℝ} (hx : ‖x 0‖ ≤ r) (hz : ‖x 1‖ ≤ r)
    (hy : ‖x 2‖ ≤ r) : ‖x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  fin_cases i <;> assumption

private lemma open_upper {r : ℝ} (hr : 0 < r) {f : AsymptoticVector3 → 𝓡} (hf : Continuous f) :
    IsOpen {x | ‖f x‖ ≤ r} :=
  (um_box_isOpen hr).preimage hf

private lemma open_lower {r : ℝ} {f : AsymptoticVector3 → 𝓡} (hf : Continuous f) :
    IsOpen {x | r ≤ ‖f x‖} := by
  simpa [ball, preimage_ofPred_eq, compl_ofPred] using
    ((IsUltrametricDist.isClosed_ball 0 r).preimage hf).isOpen_compl

private lemma open_imp (p : Prop) {q : AsymptoticVector3 → Prop} (h : IsOpen {x | q x}) :
    IsOpen {x | p → q x} := by
  by_cases hp : p
  · simpa [hp] using h
  · simp [hp]

variable [p : Params]

lemma isOpen_aperture (Q) : IsOpen (aperture Q) := by
  unfold aperture
  rw [ofPred_and, ofPred_and]
  refine .inter ?_ (.inter ?_ ?_)
  all_goals exact open_upper (by trop) (by fun_prop)

lemma mem_slab {i s} : s ∈ slab i ↔ InSlab i s := Iff.rfl

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.InSlab
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.inSlab_iff

lemma isOpen_slab (i) : IsOpen (slab i) := by
  simp only [slab, inSlab_iff, ofPred_and]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact open_upper (by trop) (by fun_prop)
  · exact open_upper (by trop) (by fun_prop)
  · exact open_upper (by trop) (by fun_prop)
  · exact open_imp _ (open_lower (by fun_prop))
  · exact open_imp _ (isOpen_lt continuous_const (by fun_prop))
  · exact open_imp _ (isOpen_lt (by fun_prop) continuous_const)
  · exact open_imp _ (open_upper (by trop) (by fun_prop))

lemma axis_x (i) : axis i 0 = 0 := by fin_cases i <;> rfl

lemma Pull.Q_pos {q} (h : Pull q) : 0 < q ^ 4 := pow_pos h.pos _

variable [FarApart]

lemma norm_axis (i) : ‖axis i‖ ≤ wi 0.97 := by
  fin_cases i <;> simp [axis] <;> rw [Pi.norm_single] <;> trop

lemma InSlab.norm_z {i s} (h : InSlab i s) : ‖s 1‖ ≤ wi 0.97 := by
  trop [h.z, (norm_le_pi_norm (axis i) 1).trans (norm_axis i)]

lemma InSlab.norm {i s} (h : InSlab i s) : ‖s‖ ≤ wi 0.97 :=
  norm_le_triplet (h.x.trans (by trop)) h.norm_z (h.depth_le.trans (by trop))

lemma aim_mem {Q} (hQ : Q ≠ 0) {i s} (h : s ∈ slab i) :
    aim Q s ∈ aperture Q := by
  have hs := mem_slab.mp h
  refine ⟨hs.x.trans (by trop), hs.norm_z.trans (by trop), ?_⟩
  simpa [aim, mul_inv_cancel_left₀ hQ] using hs.depth_le

lemma norm_hub (i) : ‖hub i‖ ≤ wi 0.96 := by
  have hx : ‖(Pi.single 0 ((i : ℕ) * width 0.96) : AsymptoticVector3)‖ ≤ wi 0.96 := by
    rw [Pi.norm_single]
    trop
  unfold hub
  trop [norm_axis i, hx]

namespace Pull

variable {q : 𝓡}

lemma Q_large (h : Pull q) : 1 < q ^ 4 :=
  col_lt h.Q_pos.le (by trop [h.big])

lemma norm_stretch (h : Pull q) {k} (hk : k ∈ Icc 1 (q ^ 4))
    {v} (hv : v ∈ aperture (q ^ 4)) :
    ‖stretch k v‖ ≤ wi 0.969 := by
  have hk₁ := norm_mono zero_le_one hk.1
  have hk₂ := norm_mono (zero_le_one.trans hk.1) hk.2
  refine norm_le_triplet ?_ hv.2.1 ?_
  · change ‖k⁻¹ * v 0‖ ≤ _
    trop [hv.1, hk₁]
  · change ‖k * v 2‖ ≤ _
    trop [hv.2.2, hk₂, h.big]

lemma norm_aperture (h : Pull q) {v} (hv : v ∈ aperture (q ^ 4)) :
    ‖v‖ ≤ wi 0.969 := by
  simpa only [stretch_one, id_eq] using h.norm_stretch ⟨le_rfl, h.Q_large.le⟩ hv

lemma aperture_subset_tube (h : Pull q) :
    aperture (q ^ 4) ⊆ Shear.tube := by
  intro v hv
  exact ⟨(h.norm_aperture hv).trans (by trop), by trop [hv.2.2, h.big]⟩

lemma norm_content (h : Pull q) {i s} (hs : s ∈ slab i) :
    ‖content (q ^ 4) i s‖ ≤ scalePowerNorm (-3) := by
  have b := mem_slab.mp hs
  apply norm_le_triplet
  · change ‖(Nscl ^ 3) ^ 2 * ((q ^ 4)⁻¹ * s 0 - axis i 0)‖ ≤ _
    rw [axis_x, sub_zero]
    trop [b.x, h.big]
  · change ‖(Nscl ^ 3)⁻¹ * (s 1 - axis i 1)‖ ≤ _
    trop [b.z]
  · change ‖(Nscl ^ 3)⁻¹ * (s 2 - axis i 2)‖ ≤ _
    trop [b.depth_le, (norm_le_pi_norm _ 2).trans (norm_axis i)]

end Pull

end

/-! ## Geometry of the reserve and strip -/

attribute [local trop_rule] Pi.norm_single

/-- Vertical column. -/
def vertical : 𝓡 →L[𝓡] AsymptoticVector3 :=
  ContinuousLinearMap.single 𝓡 (fun _ : Fin 3 => 𝓡) 2

theorem vertical_apply (a) : vertical a = Pi.single 2 a := rfl

theorem vertical_last (a) : vertical a 2 = a := by rw [vertical_apply, Pi.single_eq_same]

theorem vertical_norm (a) : ‖vertical a‖ = ‖a‖ := Pi.norm_single _

theorem norm_vertical_le : ‖vertical‖ ≤ 1 :=
  vertical.opNorm_le_bound zero_le_one fun _ => by rw [vertical_norm, one_mul]

/-- Tangential projection. -/
def planeL : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  ContinuousLinearMap.id .. - vertical.comp (.proj 2)

theorem planeL_apply (x) : planeL x = plane x := rfl

theorem norm_plane_le (x) : ‖plane x‖ ≤ ‖x‖ := by
  rw [plane]
  trop [norm_le_pi_norm x 2]

theorem norm_planeL_le : ‖planeL‖ ≤ 1 :=
  planeL.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_plane_le x

theorem plane_zero : plane 0 = 0 := map_zero planeL

theorem plane_add (x y) : plane (x + y) = plane x + plane y := map_add planeL x y

theorem plane_smul (a : 𝓡) (x) : plane (a • x) = a • plane x := map_smul planeL a x

theorem plane_sub (x y) : plane (x - y) = plane x - plane y :=
  map_sub planeL x y

theorem plane_last (x) : plane x 2 = 0 := by simp [plane]

theorem plane_tan {x} (hx : x 2 = 0) : plane x = x := by simp [plane, hx]

theorem plane_plane (x) : plane (plane x) = plane x := plane_tan (plane_last _)

theorem plane_normal (a) : plane (Pi.single 2 a) = 0 := by simp [plane]

theorem plane_split (x) : plane x + Pi.single 2 (x 2) = x :=
  sub_add_cancel ..

theorem plane_split_norm (x) : ‖x‖ = max ‖plane x‖ ‖x 2‖ := by
  have e := congrArg (‖·‖) (plane_split x)
  trop [e, norm_plane_le x, norm_le_pi_norm x 2]

theorem regular_plane : Regular plane :=
  RegularOn.id.clm planeL

theorem plane_lift (x a) : plane (x + vertical a) = plane x := by
  rw [plane_add, vertical_apply, plane_normal, add_zero]

theorem plane_drop (x a) : plane (x - vertical a) = plane x := by
  rw [plane_sub, vertical_apply, plane_normal, sub_zero]

theorem Shore.plane_flat (l : Shore) (x) : plane (l.flat x) = plane x :=
  plane_drop _ _

theorem Shore.flat_last (l : Shore) (x) : l.flat x 2 = x 2 - l.g x := by simp [flat]

variable [Params]

namespace IsStrip

variable {r : ℝ} {x : AsymptoticVector3}

theorem change {r'} (h : IsStrip r x) (h' : ‖x 2‖ ≤ r') : IsStrip r' x :=
  ⟨h.first, h.second, h'⟩

theorem small (h : ‖x‖ ≤ wi 0.85) (h' : ‖x 2‖ ≤ r) : IsStrip r x :=
  ⟨(norm_le_pi_norm x 0).trans h,
   ⟨0, by rw [abs_zero]; exact mul_nonneg (by norm_num) (cpowN_pos _).le,
    by rw [sub_zero]; exact (norm_le_pi_norm x 1).trans h⟩,
   h'⟩

variable [FarApart]

theorem retained_of_small (h : ‖x‖ ≤ wi 0.92) : retained x :=
  small (h.trans (by trop [])) ((norm_le_pi_norm x 2).trans h)

theorem retained_of_thin (h : thin x) : retained x :=
  h.change (h.last.trans (by trop []))

theorem norm_le (h : IsStrip r x) (hr : r ≤ wi 0.82) : ‖x‖ ≤ wi 0.82 := by
  refine norm_le_triplet (h.first.trans (by trop [])) ?_ (h.last.trans hr)
  obtain ⟨z, hz, hd⟩ := h.second
  have hn : ‖(1.04 : 𝓡)‖ = 1 := by norm_num [norm_div, norm_ofNat_col]
  trop [norm_le_norm_of_abs_le_abs (hz.trans (le_abs_self _)), hd, hn]

theorem retained_norm (h : retained x) : ‖x‖ ≤ wi 0.82 := h.norm_le (by trop [])

theorem thin_norm (h : thin x) : ‖x‖ ≤ wi 0.82 := h.norm_le (by trop [])

theorem shift {y : AsymptoticVector3} (h : IsStrip r x) (hr : r ≤ wi 0.92)
    (hy : ‖x - y‖ ≤ r) : IsStrip r y := by
  have sub (i) : ‖x i - y i‖ ≤ r := (norm_le_pi_norm (x - y) i).trans hy
  obtain ⟨z, hz, h'⟩ := h.second
  refine ⟨?_, ⟨z, hz, ?_⟩, ?_⟩
  · trop [h.first, sub 0, hr]
  · rw [← sub_sub_sub_cancel_left _ _ (x 1)]
    trop [h', sub 1, hr]
  · trop [h.last, sub 2]

end IsStrip

namespace Shore.Good

variable {l : Shore} (hl : l.Good)

include hl

theorem lip_plane (x y) : ‖l.g x - l.g y‖ ≤ ‖plane (x - y)‖ := by
  rw [← hl.plane_eq x, ← hl.plane_eq y, plane_sub]
  exact hl.lip _ _

theorem norm_g (x) : ‖l.g x‖ ≤ ‖plane x‖ := by
  simpa only [hl.zero, sub_zero] using hl.lip_plane x 0

omit hl [Params] in
private theorem norm_drop {x a} (ha : ‖a‖ ≤ ‖plane x‖) :
    ‖x - vertical a‖ = ‖x‖ := by
  have h := norm_plane_le (x - vertical a)
  rw [plane_drop] at h
  trop [ha, norm_plane_le x, h, vertical_norm a]

theorem norm_flat (x) : ‖l.flat x‖ = ‖x‖ :=
  norm_drop (hl.norm_g x)

theorem norm_drop_scaled (x) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    ‖x - vertical (c * l.g x)‖ = ‖x‖ := by
  apply norm_drop
  trop [hl.norm_g x, hc]

theorem flat_norm_sub (x y) : ‖l.flat x - l.flat y‖ = ‖x - y‖ := by
  rw [Shore.flat, Shore.flat, sub_sub_sub_comm, ← Pi.single_sub]
  exact norm_drop (hl.lip_plane x y)

theorem fromSub_norm_sub (x y) : ‖l.fromSub x - l.fromSub y‖ = ‖x - y‖ := by
  rw [Shore.fromSub, Shore.fromSub, add_sub_add_right_eq_sub, hl.flat_norm_sub]

theorem regular_flat : Regular l.flat :=
  RegularOn.id.sub (hl.reg.clm vertical)

theorem regular_fromSub : Regular l.fromSub :=
  hl.regular_flat.add (.const _)

theorem isOpen_target : IsOpen l.target := by
  have flatLast := (continuous_apply (2 : Fin 3)).comp
    (continuousOn_univ.mp hl.regular_flat.continuousOn)
  have hpos : 0 < ‖l.s‖ * wi 0.804 :=
    mul_pos (norm_pos_iff.mpr hl.pos_s.ne') (Real.exp_pos _)
  exact ((um_box_isOpen hpos).preimage (planeL.continuous.sub continuous_const)).inter
    ((um_box_isOpen (inv_pos.mpr (Real.exp_pos _))).preimage flatLast)

end Shore.Good

theorem isOpen_reserve : IsOpen reserve :=
  IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'

theorem isOpen_packed : IsOpen packed :=
  IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'

theorem norm_toSub : ‖toSub‖ = wi 0.82 := by
  unfold toSub
  trop []

variable [FarApart]

theorem reserve_norm {x} (hx : x ∈ reserve) : ‖x‖ = wi 0.80 := by
  trop [Metric.mem_closedBall.mp hx]

theorem reserve_coveBall : reserve ⊆ coveBall := by
  intro x hx
  rw [coveBall, mem_closedBall_zero_iff, reserve_norm hx]
  trop []

namespace Shore.Good

variable {l : Shore} (hl : l.Good)
include hl

theorem target_subset_patch : l.target ⊆ l.patch := by
  intro x hx
  refine ⟨?_, hx.2⟩
  trop [hx.1, hl.norm_s]

theorem patch_norm {x} (hx : x ∈ l.patch) : ‖x‖ ≤ wi 0.9 := by
  rw [← hl.norm_flat, plane_split_norm, l.plane_flat]
  exact max_le hx.1 (hx.2.trans (by trop []))

theorem target_norm {x} (hx : x ∈ l.target) : ‖x‖ ≤ wi 0.9 :=
  hl.patch_norm (hl.target_subset_patch hx)

theorem fromSub_close {x} (hx : x ∈ l.target) :
    ‖l.fromSub x - toSub‖ ≤ wi 0.9 := by
  rw [Shore.fromSub, add_sub_cancel_right, hl.norm_flat]
  exact hl.target_norm hx

theorem fromSub_norm {x} (hx : x ∈ l.target) : ‖l.fromSub x‖ = wi 0.82 := by
  trop [hl.fromSub_close hx, norm_toSub]

theorem jet_fromSub {x} (hx : x ∈ l.target) :
    JetBound (closedBall 0 ((e 215)⁻¹)) l.fromSub x 1 := by
  have hId : JetBound (closedBall 0 ((e 215)⁻¹)) (fun y => y) x 1 :=
    .id (by trop [hl.target_norm hx])
      (fun _ hy => by trop [mem_closedBall_zero_iff.mp hy])
  exact ((hId.sub ((hl.jet x).clm vertical)).add (.const toSub)).mono (by
    trop [norm_vertical_le, norm_toSub])

end Shore.Good

namespace Cove

variable {l : Shore} {B : ReturnData} (h : Cove l B)

include h

theorem mapsTo_patch (hl : l.Good) : MapsTo B coveBall l.patch := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hi := h.lip hx zero_mem_coveBall
    have hp := norm_plane_le (B x - B 0)
    rw [plane_sub] at hp
    rw [sub_zero] at hi
    trop [hi, hp, h.center, hl.norm_s, mem_closedBall_zero_iff.mp hx]
  · rw [l.flat_last]
    exact (h.thin hx).trans (by trop [])

private theorem tangent_base {x} (hx : x ∈ reserve) :
    ‖plane (B x) - l.s • plane x‖ ≤ ‖l.s‖ * wi 0.804 := by
  have h' := h.tangent (reserve_coveBall hx) zero_mem_coveBall
  rw [sub_zero, plane_sub, sub_right_comm] at h'
  trop [h', h.center, reserve_norm hx]

theorem mapsTo_target (hl : l.Good) : MapsTo B reserve l.target := by
  intro x hx
  refine ⟨?_, (h.mapsTo_patch hl (reserve_coveBall hx)).2⟩
  let p : AsymptoticVector3 := Pi.single 0 (width 0.80)
  have hp : ‖plane x - p‖ ≤ wi 0.805 := by
    have he : plane p = p := by simp [plane, p]
    rw [← he, ← plane_sub]
    apply (norm_plane_le _).trans
    rw [← dist_eq_norm_sub]
    exact hx
  rw [← smul_eq_mul, Pi.single_smul]
  change ‖plane (B x) - l.s • p‖ ≤ _
  rw [← sub_add_sub_cancel (plane (B x)) (l.s • plane x) (l.s • p), ← smul_sub]
  trop [h.tangent_base hx, hp]

/-- Contraction for supplying the incoming reserve from outgoing
starting material, through the return. -/
theorem fromSub_lip (hl : l.Good) {x y} (hx : x ∈ reserve) (hy : y ∈ reserve) :
    ‖l.fromSub (B x) - l.fromSub (B y)‖ ≤ ‖Rc‖⁻¹ * ‖x - y‖ := by
  rw [hl.fromSub_norm_sub, ← hl.norm_s]
  exact h.lip (reserve_coveBall hx) (reserve_coveBall hy)

end Cove

/-! ### A geometric detail of the conclusion

As in th:CW, the portion supplying the reserve is disjoint from
the active array: compare at `tLoad` in side units.
`Cove.mapsTo_target` shows the reserve under backward return is
covered by `target`; thus `Protect.send` supplies it, disjointly by
the following calculation and `Carries.start`. For contraction see
`Cove.fromSub_lip`.
-/

theorem fromSub_gap {l : Shore} (hl : l.Good) {q} (hq : Pull q)
    {x} (hx : x ∈ l.target) {i y} (hy : y ∈ slab i) :
    ‖l.fromSub x - loadAt (q ^ 4) i y‖ = wi 0.82 := by
  unfold loadAt
  trop [hl.fromSub_norm hx, norm_hub i, hq.norm_content hy]

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
