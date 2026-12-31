module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Geometry, times and coordinates

Auxiliary facts for the conventions of `Basic`. In particular,
differentiate frame changes, compare CW/CO time regions, and
match frames for the frozen-patch chart (`Mirrors.jac`).
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Axes

@[simp] lemma norm_center : ‖center‖ = 1 := AsymptoticField.norm_asymptoticUnitVec _

@[simp] lemma det_axes : axes.det = 1 := by simp [axes, Matrix.det_fin_three]

lemma transpose_axes : axesᵀ = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
  rw [Matrix.eta_fin_three axesᵀ]; rfl

@[simp] lemma axes_ortho : axesᵀ * axes = 1 := by
  rw [transpose_axes, axes, Matrix.mul_fin_three, Matrix.one_fin_three]
  simp

@[simp] lemma axes_ortho' : axes * axesᵀ = 1 :=
  mul_eq_one_comm.mp axes_ortho

lemma inv_axes : axes⁻¹ = axesᵀ := Matrix.inv_eq_left_inv axes_ortho

@[simp] lemma axes_axesT (x : AsymptoticVector3) : axes *ᵥ axesᵀ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, axes_ortho', Matrix.one_mulVec]
@[simp] lemma axesT_axes (x : AsymptoticVector3) : axesᵀ *ᵥ axes *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, axes_ortho, Matrix.one_mulVec]

@[simp] lemma norm_axes : ‖axes‖ = 1 := by
  apply le_antisymm
  · rw [Matrix.norm_le_iff zero_le_one]
    simp [axes, Fin.forall_fin_succ]
  · simpa [axes] using Matrix.norm_entry_le_entrywise_sup_norm axes (i := 0) (j := 0)

@[simp] lemma norm_axes_mulVec (x : AsymptoticVector3) : ‖axes *ᵥ x‖ = ‖x‖ := by
  apply le_antisymm
  · simpa using norm_mulVec_le axes x
  · simpa using norm_mulVec_le axesᵀ (axes *ᵥ x)
@[simp] lemma norm_axesT_mulVec (x : AsymptoticVector3) : ‖axesᵀ *ᵥ x‖ = ‖x‖ := by
  rw [← norm_axes_mulVec, axes_axesT]

@[simp] lemma out_loc (x : AsymptoticVector3) : out (loc x) = x := by simp [loc, out]
@[simp] lemma loc_out (x : AsymptoticVector3) : loc (out x) = x := by simp [loc, out]

lemma loc_sub (x y : AsymptoticVector3) : loc x - loc y = axes *ᵥ (x - y) := by
  rw [loc, loc, add_sub_add_left_eq_sub, Matrix.mulVec_sub]
lemma out_sub (x y : AsymptoticVector3) : out x - out y = axesᵀ *ᵥ (x - y) := by
  rw [out, out, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right]

lemma regular_loc : Regular loc := (RegularOn.const _).add ((RegularOn.const _).mulVec .id)
lemma regular_out : Regular out := (RegularOn.const _).mulVec (.sub .id (.const _))

lemma jacobianWithin_affine (A : AsymptoticMatrix3) (z b x : AsymptoticVector3) :
    jacobianWithin univ (fun y => b + A *ᵥ (y - z)) x = A := by
  simp only [Matrix.mulVec_sub]
  rw [jacobianWithin_const_add, jacobianWithin_sub_const, jacobianWithin_mulVec_id]

lemma jacobianWithin_loc (x : AsymptoticVector3) : jacobianWithin univ loc x = axes := by
  simpa only [sub_zero] using! jacobianWithin_affine axes 0 center x

lemma jacobianWithin_out (x : AsymptoticVector3) : jacobianWithin univ out x = axesᵀ := by
  simpa only [zero_add] using! jacobianWithin_affine axesᵀ center 0 x

lemma jacobianWithin_comp₂ {f g r : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}
    (hr : RegularAt r (g (f x))) (hg : RegularAt g (f x)) (hf : RegularAt f x) :
    jacobianWithin univ (r ∘ g ∘ f) x =
      jacobianWithin univ r (g (f x)) * jacobianWithin univ g (f x) * jacobianWithin univ f x := by
  rw [jacobianWithin_comp (f := g ∘ f) (x := x) hr.diff
    (hg.comp hf).diff, jacobianWithin_comp hg.diff hf.diff,
    mul_assoc, Function.comp_apply]

private lemma reg_mulVec (A : AsymptoticMatrix3) (x : AsymptoticVector3) :
    RegularAt (fun y => A *ᵥ y) x := (RegularAt.const _).mulVec .id

lemma jacobianWithin_move {f : Field} {t : 𝓡}
    {x : AsymptoticVector3} (h : RegularAt (f t) (axesᵀ *ᵥ x)) :
    jacobianWithin univ (move f t) x = axes * jacobianWithin univ (f t) (axesᵀ *ᵥ x) * axesᵀ := by
  have hj := jacobianWithin_comp₂ (regular_loc.regAt Filter.univ_mem) h (reg_mulVec axesᵀ x)
  rw [jacobianWithin_loc, jacobianWithin_mulVec_id] at hj
  exact hj

lemma jacobianWithin_wind {f : Field} {t : 𝓡} {x : AsymptoticVector3} (h : RegularAt (f t) (out x)) :
    jacobianWithin univ (wind f t) x = axes * jacobianWithin univ (f t) (out x) * axesᵀ := by
  have hj := jacobianWithin_comp₂ (reg_mulVec axes _) h (regular_out.regAt Filter.univ_mem)
  rw [jacobianWithin_out, jacobianWithin_mulVec_id] at hj
  exact hj

attribute [scoped trop_rule]
  norm_matMul_le norm_mulVec_le Matrix.norm_transpose norm_axes norm_center

end Axes

variable [p : Params]

lemma side_center : pSide = rSide • (axesᵀ *ᵥ center) := by
  ext i; fin_cases i <;>
    simp [pSide, axes, center, asymptoticUnitVec]

lemma ofSide_loc (x : AsymptoticVector3) : ofSide x = rSide • (axesᵀ *ᵥ loc x) := by
  rw [ofSide, loc, Matrix.mulVec_add, axesT_axes,
    smul_add, side_center]

section Times

export watch (approach_turn approach_pack reset_pack turn_pack)

lemma times_eq : uIcc tApproach tPack = times := uIcc_of_le approach_pack.le

lemma approach_mem_times : tApproach ∈ times := ⟨le_rfl, approach_pack.le⟩
lemma dwell_mem_times : tDwell ∈ times :=
  ⟨approach_lt_dwell.le, (dwell_lt_turn.trans turn_pack).le⟩
lemma turn_mem_times : tTurn ∈ times := ⟨approach_turn.le, turn_pack.le⟩
lemma pack_mem_times : tPack ∈ times := ⟨approach_pack.le, le_rfl⟩

lemma times_sub {s t : 𝓡} (hs : s ∈ times) (ht : t ∈ times) :
    uIcc s t ⊆ times :=
  ordConnected_Icc.uIcc_subset hs ht

lemma times_unit : times ⊆ Icc 0 1 :=
  Icc_subset_Icc (watch.load_pos.trans load_lt_approach).le
    (watch.pack_back.trans watch.back_one).le

lemma times_norm {t : 𝓡} (ht : t ∈ times) : ‖t‖ ≤ 1 :=
  col_unit_le (times_unit ht)
lemma times_diff {s t : 𝓡} (hs : s ∈ times) (ht : t ∈ times) : ‖s - t‖ ≤ 1 :=
  um_sub (times_norm hs) (times_norm ht)

lemma times_length : ‖tPack - tApproach‖ = 1 := by
  refine le_antisymm (times_diff pack_mem_times approach_mem_times) (gap_lower ?_)
  exact le_trans (by norm_num [tDwell, tReset]) (sub_le_sub reset_pack.le approach_lt_dwell.le)

lemma guard_pos : 0 < guardTime := inv_pos.mpr (cpowN_pos _)

lemma shear_window_times : Shear.window ⊆ times :=
  Icc_subset_Icc approach_turn.le depart_lt_pack.le

lemma scan_inner : Shear.scan ⊆ Icc tTurn tReset := by
  have h := inv_nonneg.mpr (cpowN_pos (p.S 195)).le
  exact Icc_subset_Icc (le_add_of_nonneg_right h) (sub_le_self _ h)

lemma scan_window : Shear.scan ⊆ Shear.window :=
  scan_inner.trans (Icc_subset_Icc le_rfl reset_lt_depart.le)

variable (s : Stops) (i : Bool)

lemma buffer_full : buffer s i ⊆ buffer s true :=
  Icc_subset_Icc le_rfl (add_le_add_left (s.stop_le i) _)

variable [FarApart]

lemma buffer_open_scan {t} (ht : t ∈ buffer s i) : Shear.scan ∈ nhds t := by
  apply Icc_mem_nhds
  · refine lt_of_lt_of_le ?_ ht.1
    rw [lt_sub_iff_add_lt, add_assoc, ← lt_sub_iff_add_lt']
    have h : 1 ≤ ‖start - tTurn‖ := gap_lower (by norm_num [start, tTurn])
    exact col_lt (by norm_num [start, tTurn]) (by trop)
  · refine ht.2.trans_lt ((add_le_add_left (s.stop_le i) _).trans_lt ?_)
    change (tReset - _ + _) < _
    rw [sub_add, sub_lt_sub_iff_left, lt_sub_iff_add_lt]
    exact col_lt (inv_pos.mpr (cpowN_pos _)).le (by trop)

lemma buffer_scan : buffer s i ⊆ Shear.scan :=
  fun _ ht => mem_of_mem_nhds (buffer_open_scan s i ht)

lemma buffer_times : buffer s i ⊆ times :=
  (buffer_scan s i).trans (scan_window.trans shear_window_times)

lemma span : (win s i).span = Icc start (s.stop i) :=
  uIcc_of_le (win s i).lt.le

lemma span_buffer : (win s i).span ⊆ buffer s i := by
  rw [span]
  exact Icc_subset_Icc (sub_le_self _ guard_pos.le) (le_add_of_nonneg_right guard_pos.le)

lemma span_times : (win s i).span ⊆ times :=
  (span_buffer s i).trans (buffer_times s i)

lemma core : Icc 0.105 0.1429 ⊆ (win s i).core := by
  rintro t ⟨hl, hu⟩
  have hn : (0:𝓡) ≤ 0.00001 := by norm_num
  have l : 0.00001 ≤ t - start :=
    le_trans (by norm_num [start]) (sub_le_sub hl le_rfl)
  have u := le_trans (by norm_num : (0.00001:𝓡) ≤ 0.143 - 0.1429)
    (sub_le_sub (s.le_stop i) hu)
  have hh : exp (-9/10 * (win s i).ω) ≤ 1 := by trop [lin% (win s i).ω_pos]
  refine ⟨?_, hh.trans (gap_lower l), hh.trans (gap_lower u)⟩
  rw [span]
  exact ⟨sub_nonneg.mp (hn.trans l), sub_nonneg.mp (hn.trans u)⟩

end Times

section Region

lemma isOpen_room : IsOpen room :=
  um_box_isOpen (Real.exp_pos _)

lemma isOpen_inner : IsOpen inner :=
  um_box_isOpen (Real.exp_pos _)

lemma isOpen_patch (z : AsymptoticVector3) : IsOpen (patch z) :=
  (um_box_isOpen (Real.exp_pos _)).preimage (continuous_id.sub continuous_const)

lemma room_nhds : room ∈ nhds (0 : AsymptoticVector3) :=
  um_box_mem_nhds (Real.exp_pos _)

lemma self_mem_patch (z : AsymptoticVector3) : z ∈ patch z := by
  simpa [patch] using Real.exp_nonneg _

variable {x y z : AsymptoticVector3}

lemma patch_shift (hx : x ∈ patch z) (hy : y - x ∈ rays) : y ∈ patch z :=
  um_trans hy hx

variable [FarApart]

omit p [FarApart] in
lemma disk_sub {r s : ℝ} (h : r ≤ s) : {x : AsymptoticVector3 | ‖x‖ ≤ r} ⊆ {x | ‖x‖ ≤ s} :=
  fun _ hx => le_trans hx h

lemma rays_sub : rays ⊆ raysWide := disk_sub (by trop [])

lemma inner_room : inner ⊆ room := disk_sub (by trop [])

lemma raysWide_domain : raysWide ⊆ a.domain := fun _ hx =>
  ⟨le_trans hx (by trop []), le_trans (norm_le_pi_norm _ _) (le_trans hx (by trop []))⟩

lemma domain_add (hx : x ∈ a.domain) (hy : y ∈ a.domain) :
    x + y ∈ a.domain :=
  MaterialKernel.add_mem_box hx hy

lemma patch_domain (hz : z ∈ a.domain) : patch z ⊆ a.domain := by
  intro x hx
  exact sub_add_cancel x z ▸ domain_add (raysWide_domain (rays_sub hx)) hz

end Region

section Mirrors

omit p in
lemma Lease.jacobianWithin_place (l : Lease) (z : AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :
    jacobianWithin univ (l.place z t) x = l.jac z t :=
  jacobianWithin_affine _ _ _ _

omit p in
lemma Lease.regular_place (l : Lease) (z : AsymptoticVector3) (t : 𝓡) :
    Regular (l.place z t) :=
  (RegularOn.const _).add ((RegularOn.const _).mulVec (.sub .id (.const _)))

variable [FarApart] {ε : ℝ} {m : MaterialKernel.Motion} {l : Lease} {ψ : AsymptoticVector3 → Field}
variable (h : Mirrors ε m l ψ)
include h

lemma Mirrors.time : m.I = times := by unfold MaterialKernel.Motion.I; rw [h.start, h.finish]

lemma Mirrors.maps {z : AsymptoticVector3} (hz : z ∈ a.domain) {t : 𝓡} (ht : t ∈ times) :
    MapsTo (ψ z t) (patch z) (patch z) := by
  intro x hx
  apply patch_shift hx
  refine (h.close _ hz _ ht x hx).trans ?_
  trop [show ‖x - z‖ ≤ Q (-10) from hx]

lemma Mirrors.jac {z x : AsymptoticVector3} (hz : z ∈ a.domain) {t : 𝓡} (ht : t ∈ times)
    (hx : x ∈ patch z) :
    m.A t (ψ z t x) * jacobianWithin univ (ψ z t) x = l.jac z t := by
  have hf := h.rate_F.jet _ ht _ (patch_domain hz (h.maps hz ht hx))
  have hp := (h.rate _ hz).jet _ ht _ hx
  unfold MaterialKernel.Motion.A
  rw [← jacobianWithin_comp hf.reg.diff hp.reg.diff, jacobianWithin_congr _, l.jacobianWithin_place]
  exact Filter.mem_of_superset ((isOpen_patch z).mem_nhds hx) (h.place _ hz _ ht)

lemma Mirrors.det (hm : MaterialKernel.Controls a m)
    (hl : l.Valid) {z x : AsymptoticVector3} (hz : z ∈ a.domain)
    {t : 𝓡} (ht : t ∈ times) (hx : x ∈ patch z) :
    (jacobianWithin univ (ψ z t) x).det = 1 := by
  have d := hm.det t (h.time.symm ▸ ht) _ (patch_domain hz (h.maps hz ht hx))
  have eq := congrArg Matrix.det (h.jac hz ht hx)
  rwa [Matrix.det_mul, d, one_mul, hl.det _ hz _ ht] at eq

end Mirrors

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
