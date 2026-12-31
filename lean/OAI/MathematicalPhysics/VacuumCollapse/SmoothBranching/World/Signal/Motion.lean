module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-! # Room: restriction, homogeneity and time translation -/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Set Filter Bichar Geometry
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {g : Met} {e : Phase} {s s' t t' a b r : ℝ}

public lemma ConeRise.of_subray (live : Lives g s e t)
    (hs : s ≤ s') (ht : t' ≤ t) (h : ConeRise g s' (ray g s e s') t') :
    ConeRise g s e t := by
  obtain ⟨u, u', v, w, hu, huu', hv, hv', h⟩ := h
  have hsv := (hu.trans huu').trans hv
  have hs' := live.sub (mem_uIcc_of_le hs ((hsv.trans hv').le.trans ht))
  have hv'' := live.sub (mem_uIcc_of_le (hs.trans hsv.le) (hv'.le.trans ht))
  rw [hs'.comp hv''] at h
  exact ⟨_, _, _, _, hs.trans_lt hu, huu', hv, hv'.trans_le ht, h⟩

private lemma rescale_vert (hr : 0 < r) (v : V 3) :
    (phaseD (ray g) s (rescale r e) t (0, r • v)).1 =
    (phaseD (ray g) s e t (0, v)).1 := by
  let c : Phase ≃L[ℝ] Phase :=
    .prodCongr (.refl _ _) (Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl _ _)
  let f := fun e => ray g s e t
  have h : f ∘ c = c ∘ f := funext fun _ => ray_rescale hr
  apply_fun fun f => fderiv ℝ f e at h
  rw [c.comp_right_fderiv, c.comp_fderiv] at h
  have eq := congrArg Prod.fst (DFunLike.congr_fun h (0, v))
  exact eq

private lemma rescale_coneDet (hr : 0 < r) (w) :
    coneDet g s (rescale r e) (fun i => r • w i) t = coneDet g s e w t := by
  simp only [coneDet, ray_rescale hr, rescale_fst, rescale_vert hr]

private lemma rescale_up (hr : 0 < r) (h : ConeRise g s e t) :
    ConeRise g s (rescale r e) t := by
  obtain ⟨u, u', v, w, hu, huu', hv, hv', h⟩ := h
  refine ⟨u, u', v, fun i => r • w i, hu, huu', hv, hv', ?_⟩
  rwa [ray_rescale hr, rescale_coneDet hr, rescale_coneDet hr]

public lemma rescale_coneRise_iff (hr : 0 < r) :
    ConeRise g s (rescale r e) t ↔ ConeRise g s e t := by
  refine ⟨fun h => ?_, rescale_up hr⟩
  have h' := rescale_up (inv_pos.mpr hr) h
  rwa [← rescale_mul, inv_mul_cancel₀ hr.ne', rescale_one] at h'

private lemma shift_coneDet (w) :
    coneDet (shift a g) s e w t =
    (Real.exp (-2*a))^2 * coneDet g (s+a) e w (t+a) := by
  have eq : Real.exp (2*t) = Real.exp (-2*a) * Real.exp (2*(t+a)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold coneDet phaseD
  simp only [ray_shift, shift_tx, eq, mul_smul]
  have det (M : Mat 2 2) (c : ℝ) : c^2 * M.det = (c • M).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [det]
  congr 1
  ext
  exact smul_bil _ _ _ _

public lemma shift_coneRise_iff :
    ConeRise (shift a g) s e t ↔ ConeRise g (s+a) e (t+a) := by
  unfold ConeRise
  let p := Equiv.addRight a
  refine Equiv.exists_congr p fun u => Equiv.exists_congr p fun u' =>
    Equiv.exists_congr p fun v => exists_congr fun w => ?_
  have hp (x) : p x = x + a := rfl
  simp only [hp, add_lt_add_iff_right, ray_shift, shift_coneDet,
    mul_lt_mul_iff_right₀ (show 0 < (Real.exp (-2*a))^2 by positivity)]

public lemma shift_spacious_iff :
    Spacious (shift a g) s t ↔ Spacious g (s+a) (t+a) := by
  have h (z) : z ∈ narrow ↔ z + tx a 0 ∈ narrow := by simp [narrow, shell, sp_add]
  simp only [Spacious, through_shift a h, shift_coneRise_iff]

public lemma SlowExit.mono (h : SlowExit g s t b) (hsub : Icc s' t' ⊆ Icc s t) :
    SlowExit g s' t' b := fun p hp ↦ h p (tube_mono hsub hp)

public lemma shift_slowExit_iff :
    SlowExit (shift a g) s t b ↔ SlowExit g (s+a) (t+a) b := by
  refine Equiv.forall_congr (Equiv.addRight (tx a 0)) fun p => ?_
  simp [tube, sp_add, shift]

public lemma shift_roomAt_iff :
    RoomAt (shift a g) t b ↔ RoomAt g (t+a) b := by
  have eq (g : Met) (t b) : RoomAt g t b ↔
      0 < b ∧ SlowExit g t (t+3*b) b ∧ Spacious g t (t+b) ∧ Spacious g (t+b) (t+2*b) := by
    exact ⟨fun h => ⟨h.pos, h.slow, h.first, h.second⟩,
      fun ⟨h, i, j, k⟩ => ⟨h, i, j, k⟩⟩
  simp only [eq, shift_slowExit_iff, shift_spacious_iff]
  rw [add_right_comm t (3*b), add_right_comm t b, add_right_comm t (2*b)]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
