module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
import OAI.Analysis.Calculus.Gevrey.Calculus
import OAI.Analysis.VectorCalculus.FrechetDerivative

/-!
# Single geometry
Facts about the disk, room and access rail. Jacobian on and near the two parts
of a single model where we prescribed the map.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding

open Set Filter Clasp
open scoped Real Topology FastVector

variable {p q : R3} {a b : ℝ}

@[fun_prop] theorem continuous_level : Continuous level := by unfold level; fun_prop

@[fun_prop] theorem gAt_level : GevreyAt level p := by unfold level; fun_prop

theorem one_lt_pi : 1 < π := one_lt_two.trans_le Real.two_le_pi

theorem unit_radius (hp : p ∈ ctube 1 1) : -π < p 1 := ctube_radius one_lt_pi hp

theorem sub_tube : ctube 1 1 ⊆ tube 2 2 := ctube_subset_tube one_lt_two one_lt_two

theorem exists_volumeCoordinates (p : R3) : ∃ q : R3, q 1 = level p ∧ volumeCoordinates q = p := by
  let z : ℂ := ⟨p 1, p 2⟩
  have h : radius (level p) = ‖z‖ := by
    rw [radius, level, ← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm]
    congr 1
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    change _ = p 1 * p 1 + p 2 * p 2
    ring
  refine ⟨!₂[p 0, level p, z.arg / (2 * π)], rfl, ?_⟩
  refine vec_ext rfl ?_ ?_
  · change radius (level p) * Real.cos (2 * π * (z.arg / (2 * π))) = _
    rw [h, mul_div_cancel₀ _ (by positivity), Complex.norm_mul_cos_arg]
  · change radius (level p) * Real.sin (2 * π * (z.arg / (2 * π))) = _
    rw [h, mul_div_cancel₀ _ (by positivity), Complex.norm_mul_sin_arg]

theorem rel_volumeCoordinates_lift (hp : -π < p 1) :
    Rel p (exists_volumeCoordinates (volumeCoordinates p)).choose :=
  let e := (exists_volumeCoordinates (volumeCoordinates p)).choose_spec
  (volumeCoordinates_eq_volumeCoordinates hp (by rwa [e.1, level_volumeCoordinates hp])).mp e.2.symm

theorem image_volumeCoordinates_tube (hb : b ≤ π) :
    volumeCoordinates '' tube a b = {p | |p 0| < a ∧ |level p| < b} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [level_volumeCoordinates (tube_radius hb hq)] using mem_tube.mp hq
  · rintro ⟨h, g⟩
    obtain ⟨q, hq, rfl⟩ := exists_volumeCoordinates p
    exact ⟨q, ⟨h, hq.symm ▸ g⟩, rfl⟩

theorem mem_room : p ∈ room ↔ |p 0| ≤ 1 ∧ |level p| ≤ 1 := Iff.rfl

theorem mem_disk : p ∈ disk ↔ |p 0| ≤ 1 ∧ level p ≤ 1 := Iff.rfl

theorem room_subset_disk : room ⊆ disk := fun _ hp => ⟨hp.1, le_trans (le_abs_self _) hp.2⟩

theorem volumeCoordinates_mem_room_iff : volumeCoordinates p ∈ room ↔ p ∈ ctube 1 1 := by
  constructor
  · intro hp
    have := level_volumeCoordinates_inv ((neg_lt_neg one_lt_pi).trans_le (abs_le.mp hp.2).1)
    simpa [mem_room, mem_ctube, level_volumeCoordinates this] using hp
  · intro hp
    simpa [mem_room, mem_ctube, level_volumeCoordinates (unit_radius hp)] using hp

theorem volumeCoordinates_mem_room (hp : p ∈ ctube 1 1) :
    volumeCoordinates p ∈ room := volumeCoordinates_mem_room_iff.mpr hp

theorem room_eq_image : room = volumeCoordinates '' ctube 1 1 := by
  rw [← show volumeCoordinates ⁻¹' room = ctube 1 1 from ext fun _ => volumeCoordinates_mem_room_iff,
    image_preimage_eq _ (fun p => ⟨_, (exists_volumeCoordinates p).choose_spec.2⟩)]

theorem volumeCoordinates_mem_disk (hp : p ∈ ctube 1 1) : volumeCoordinates p ∈ disk :=
  room_subset_disk (volumeCoordinates_mem_room hp)

theorem isClosed_cylinder (c : ℝ) : IsClosed {p : R3 | |p 0| ≤ 1 ∧ level p ≤ c} :=
  (isClosed_le (by fun_prop : Continuous fun p : R3 => |p 0|) continuous_const).inter
    (isClosed_le continuous_level continuous_const)

private theorem mem_inside {f : R3 → ℝ} (hf : Continuous f) (h : |p 0| < 1) (g : f p < 1) :
    p ∈ interior {x : R3 | |x 0| ≤ 1 ∧ f x ≤ 1} := by
  rw [mem_interior_iff_mem_nhds]
  have h₁ := (by fun_prop : Continuous fun p : R3 => |p 0|).continuousAt.eventually_lt
    continuousAt_const h
  have h₂ := hf.continuousAt.eventually_lt continuousAt_const g
  exact (h₁.and h₂).mono fun _ hq => ⟨hq.1.le, hq.2.le⟩

theorem mem_interior_room (h : |p 0| < 1) (g : |level p| < 1) : p ∈ interior room :=
  mem_inside continuous_level.abs h g

theorem mem_interior_disk (h : |p 0| < 1) (g : level p < 1) : p ∈ interior disk :=
  mem_inside continuous_level h g

theorem zero_mem_interior_disk : 0 ∈ interior disk :=
  mem_interior_disk (by simp) (by simp [level]; linarith [Real.pi_pos])

theorem norm_lt_two_of_mem_disk (hp : p ∈ disk) : ‖p‖ < 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_lt' (by norm_num)]
  simp [Fin.sum_univ_succ]
  have h₁ : p 0 ^ 2 ≤ 1 := by simpa using hp.1
  have h₂ : p 1 ^ 2 + p 2 ^ 2 - 1 < 1 := (mul_lt_mul_iff_right₀ Real.pi_pos).mp
    (hp.2.trans_lt (by linarith [Real.two_le_pi]))
  linarith

theorem isCompact_disk : IsCompact disk :=
  (isCompact_closedBall (0 : R3) 2).of_isClosed_subset (isClosed_cylinder 1) fun _ hp =>
    mem_closedBall_zero_iff.mpr (norm_lt_two_of_mem_disk hp).le

theorem isCompact_room : IsCompact room := by
  rw [room_eq_image]
  exact compact_volumeCoordinates_image ..

theorem convexOn_level : ConvexOn ℝ univ level := by
  have sq (i) : ConvexOn ℝ univ (fun p : R3 => (p i) ^ 2) :=
    (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).comp_linearMap
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).toLinearMap
  exact (((sq 1).add (sq 2)).sub (concaveOn_const 1 convex_univ)).smul Real.pi_pos.le

theorem convex_disk : Convex ℝ disk := by
  intro x hx y hy a b ha hb hab
  constructor
  · have := convex_Icc (-1 : ℝ) 1 (abs_le.mp hx.1) (abs_le.mp hy.1) ha hb hab
    exact abs_le.mpr this
  · exact ((convexOn_level.convex_le 1) ⟨mem_univ _, hx.2⟩ ⟨mem_univ _, hy.2⟩ ha hb hab).2

theorem mem_rail : p ∈ rail ↔ p 1 = 1 ∧ p 2 = 0 := Iff.rfl

theorem isClosed_rail : IsClosed rail :=
  (isClosed_eq (by fun_prop : Continuous fun p : R3 => p 1) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous fun p : R3 => p 2) continuous_const)

theorem level_eq_zero_of_mem_rail (hp : p ∈ rail) : level p = 0 := by
  simp [level, hp.1, hp.2]

theorem volumeCoordinates_mem_rail (hp : -π < p 1) :
    volumeCoordinates p ∈ rail ↔ p 1 = 0 ∧ ∃ k : ℤ, p 2 = k := by
  rw [mem_rail]
  have h := volumeCoordinates_eq_volumeCoordinates
    (show -π < (!₂[p 0, 0, 0] : R3) 1 by exact neg_lt_zero.mpr Real.pi_pos) hp
  rw [volumeCoordinates_mark, rel_iff] at h
  simp at h
  rw [@eq_comm _ (p 1), ← h]
  constructor
  · rintro ⟨a, b⟩; exact vec_ext rfl a.symm b.symm
  · intro h; rw [← h]; exact ⟨rfl, rfl⟩

/-! ## On a prescribed disk -/

variable {B : ℝ} {d e : ℕ} {c : ℝ → R2} {f : R3 → R3}

theorem gev_coil (hc : LocallyGevrey c) : LocallyGevrey (coil b d e c) := by
  intro p
  unfold coil
  fun_prop

theorem fderiv_coil (hc : LocallyGevrey c) (p v : R3) :
    fderiv ℝ (coil b d e c) p v =
    !₂[v 0 / (b * d) + v 2 * deriv c (p 2) 0, v 1 / (b * e) + v 2 * deriv c (p 2) 1,
      (d : ℝ) * e * v 2] := by
  apply (hasDerivAt_col (gev_coil hc p) v).unique
  have hv := hasDerivAt_proj p v
  have hc' : HasDerivAt (fun t : ℝ => c ((p + t • v) 2)) (v 2 • deriv c (p 2)) 0 :=
    (hc _).differentiableAt.hasDerivAt.scomp_of_eq _ (hv 2) (by simp)
  have hc'' (i) : HasDerivAt (fun t : ℝ => c ((p + t • v) 2) i) (v 2 * deriv c (p 2) i) 0 :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hc'
  exact hasDerivAt_vec (((hv 0).div_const _).add (hc'' 0)) (((hv 1).div_const _).add (hc'' 1))
    ((hv 2).const_mul _)

theorem det_coil (hc : LocallyGevrey c) (hd : 0 < d) (he : 0 < e) (hb : 0 < b) (p : R3) :
    (fderiv ℝ (coil b d e c) p).det = 1 / b ^ 2 := by
  simp [det_cols, vol, fderiv_coil hc, ax]
  field_simp

def barCLM (b B : ℝ) (d e : ℕ) : R3 →L[ℝ] R3 :=
  matDiag ![(b ^ 2 * B ^ 2 * d * e)⁻¹, B * d, B * e]

theorem barCLM_apply (b B d e p) : barCLM b B d e p = barLin b B d e p := by
  rw [barCLM, matDiag_three, barLin, inv_mul_eq_div]

theorem det_barCLM (hd : 0 < d) (he : 0 < e) (hb : 0 < b) (hB : 0 < B) :
    (barCLM b B d e).det = 1 / b ^ 2 := by
  simp [barCLM, det_matDiag, Fin.prod_univ_succ]
  field_simp

namespace SingleRaw

variable (hf : SingleRaw b B d e c f)
include hf

theorem b_pos : 0 < b := by linarith [hf.b_ge]
theorem B_pos : 0 < B := by linarith [hf.B_ge]

theorem fderiv_bar (hp : p ∈ disk) (h : level (f p) ≤ -1) :
    ∀ᶠ q in 𝓝 p, fderiv ℝ f q = barCLM b B d e := by
  let L := barCLM b B d e
  have hf' : f =ᶠ[𝓝 p] fun q => f p + L q - L p := by
    filter_upwards [hf.bar _ hp h] with q hq
    rw [hq, add_sub_assoc, ← map_sub, barCLM_apply]
  filter_upwards [hf'.fderiv (𝕜 := ℝ)] with q hq
  exact hq.trans (((L.hasFDerivAt.const_add _).sub_const _).fderiv)

theorem det_bar (hp : p ∈ disk) (h : level (f p) ≤ -1) :
    ∀ᶠ q in 𝓝 p, (fderiv ℝ f q).det = 1 / b ^ 2 := by
  filter_upwards [hf.fderiv_bar hp h] with q hq
  rw [hq, det_barCLM hf.d_pos hf.e_pos hf.b_pos hf.B_pos]

theorem coil_mem (hp : p ∈ tube 2 2) : coil b d e c p ∈ tube (1 / 2) (1 / 2) :=
  coil_mem_tube hf.b_ge hf.d_pos hf.e_pos hf.bound hp

theorem coil_radius (hp : p ∈ tube 2 2) : -π < coil b d e c p 1 :=
  tube_radius (by linarith [one_lt_pi]) (hf.coil_mem hp)

theorem wind_eq (hp : p ∈ ctube 1 1) : f (volumeCoordinates p) = volumeCoordinates (coil b d e c p) :=
  (hf.wind p hp).self_of_nhds

theorem maps_room (p) (hp : p ∈ room) : |f p 0| < 1 / 2 ∧ |level (f p)| < 1 / 2 := by
  rw [room_eq_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have h : q ∈ tube 2 2 := sub_tube hq
  rw [hf.wind_eq hq, level_volumeCoordinates (hf.coil_radius h)]
  exact hf.coil_mem h

theorem mapsTo_room : MapsTo f room room := by
  intro p hp
  obtain ⟨h, g⟩ := hf.maps_room p hp
  exact ⟨h.le.trans (by norm_num), g.le.trans (by norm_num)⟩

theorem mapsTo_disk : MapsTo f disk disk := by
  intro p hp
  exact ⟨(hf.maps p hp).1.le, (hf.maps p hp).2.le⟩

theorem fderiv_wind (hp : p ∈ ctube 1 1) :
    ∀ᶠ q in 𝓝 p, (fderiv ℝ f (volumeCoordinates q)).comp (fderiv ℝ volumeCoordinates q) =
      (fderiv ℝ volumeCoordinates (coil b d e c q)).comp (fderiv ℝ (coil b d e c) q) := by
  have h : f ∘ volumeCoordinates =ᶠ[𝓝 p] volumeCoordinates ∘ coil b d e c := hf.wind p hp
  have hp' : p ∈ tube 2 2 := sub_tube hp
  filter_upwards [h.fderiv (𝕜 := ℝ), isOpen_tube.mem_nhds hp',
    continuous_volumeCoordinates.continuousAt.eventually
      (hf.gev _ (volumeCoordinates_mem_disk hp)).eventually]
    with q hd hq hg
  rwa [fderiv_comp _ hg.differentiableAt
    (differentiableAt_volumeCoordinates (tube_radius Real.two_le_pi hq)),
    fderiv_comp _ (differentiableAt_volumeCoordinates (hf.coil_radius hq))
      (gev_coil hf.gev_c q).differentiableAt] at hd

end SingleRaw

theorem map_nhds_volumeCoordinates (hp : -π < p 1) :
    map volumeCoordinates (𝓝 p) = 𝓝 (volumeCoordinates p) :=
  (gAt_volumeCoordinates hp).map_nhds (invertible_det (by simp [det_volumeCoordinates hp]))

theorem SingleRaw.det_room (hf : SingleRaw b B d e c f) (hp : p ∈ room) :
    ∀ᶠ q in 𝓝 p, (fderiv ℝ f q).det = 1 / b ^ 2 := by
  rw [room_eq_image] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  have hp' : p ∈ tube 2 2 := sub_tube hp
  rw [← map_nhds_volumeCoordinates (unit_radius hp), eventually_map]
  filter_upwards [hf.fderiv_wind hp, isOpen_tube.mem_nhds hp'] with q hd hq
  have h := congrArg ContinuousLinearMap.det hd
  rwa [det_comp_clm, det_comp_clm, det_volumeCoordinates (tube_radius Real.two_le_pi hq),
    det_volumeCoordinates (hf.coil_radius hq), mul_one, one_mul,
    det_coil hf.gev_c hf.d_pos hf.e_pos hf.b_pos] at h

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
