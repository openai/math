module

public import OAI.Analysis.VectorCalculus.MatrixIdentities

/-! # Parabolic frames

Paper IV, changes of coordinates (§Moving frames). Spatial part is
`c + l R x`. For the discrete marching argument the frame boost `u`
is the secant velocity of the origin in ambient units.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open scoped FastVector

/-- A rotation. Use cross product preservation instead of determinant. -/
structure IsRot (R : R3 →L[ℝ] R3) : Prop where
  norm (x) : ‖R x‖ = ‖x‖
  cross (x y) : R (cross x y) = cross (R x) (R y)

namespace IsRot

variable {R S : R3 →L[ℝ] R3}

theorem one : IsRot 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem comp (h : IsRot R) (k : IsRot S) : IsRot (R.comp S) where
  norm x := (h.norm (S x)).trans (k.norm x)
  cross x y := (congrArg R (k.cross x y)).trans (h.cross _ _)

-- Explicitly noncomputable to avoid an LCNF compiler issue.
noncomputable def linearIsometry (h : IsRot R) : R3 →ₗᵢ[ℝ] R3 := ⟨R.toLinearMap, h.norm⟩

theorem isometry (h : IsRot R) : Isometry R := h.linearIsometry.isometry

theorem surjective (h : IsRot R) : Function.Surjective R :=
  LinearMap.surjective_of_injective (f := R.toLinearMap) h.isometry.injective

theorem inner (h : IsRot R) (x y) : inner ℝ (R x) (R y) = inner ℝ x y :=
  h.linearIsometry.inner_map_map x y

theorem transpose_apply (h : IsRot R) (x) : transp R (R x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [← dot_eq_inner, dot_transp, dot_eq_inner, h.inner]

theorem apply_transpose (h : IsRot R) (x) : R (transp R x) = x := by
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [h.transpose_apply]

theorem transpose (h : IsRot R) : IsRot (transp R) where
  norm x := by
    rw [← h.norm (transp R x), h.apply_transpose]
  cross x y := by
    apply h.isometry.injective
    rw [h.apply_transpose, h.cross, h.apply_transpose, h.apply_transpose]

theorem op_norm (h : IsRot R) : ‖R‖ = 1 :=
  h.linearIsometry.norm_toContinuousLinearMap

end IsRot

/-- Parabolic frame in an ambient chart at an instant.
`l` is length scale; `R` rotation (child vectors to ambient vectors);
`c` origin; `u` frame boost in ambient units. -/
@[ext]
structure Frame where
  l : ℝ
  R : R3 →L[ℝ] R3
  c : R3
  u : R3
  pos : 0 < l
  rot : IsRot R

namespace Frame

/-- The linear isometry given by the rotation of the frame. -/
def o (a : Frame) : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap := a.R.toLinearMap
  invFun := transp a.R
  left_inv := a.rot.transpose_apply
  right_inv := a.rot.apply_transpose
  norm_map' := a.rot.norm

variable (F G : Frame)

def space (x : R3) : R3 := F.c + F.l • F.R x

/-- Pull a velocity field or a piece thereof (no boost correction). -/
def pull (v : R3 → R3) (x : R3) : R3 :=
  F.l • transp F.R (v (F.space x))

/-- Velocity relative to the moving frame. -/
def vel (v : R3 → R3) (x : R3) : R3 :=
  F.l • transp F.R (v (F.space x) - F.u)

/-- Pull vorticity. -/
def vort (w : R3 → R3) (x : R3) : R3 :=
  F.l ^ 2 • transp F.R (w (F.space x))

def comp : Frame :=
  ⟨F.l * G.l, F.R.comp G.R, F.space G.c, F.u + F.l⁻¹ • F.R G.u,
    mul_pos F.pos G.pos, F.rot.comp G.rot⟩

def symm : Frame :=
  ⟨F.l⁻¹, transp F.R, -(F.l⁻¹ • transp F.R F.c), -(F.l • transp F.R F.u),
    inv_pos.mpr F.pos, F.rot.transpose⟩

def refl : Frame := ⟨1, 1, 0, 0, one_pos, IsRot.one⟩

instance : Inhabited Frame := ⟨.refl⟩

/-- Set boost to zero to get the purely spatial frame. -/
def still : Frame := { F with u := 0 }

/-- March from F to G over time h in ambient units. -/
structure March (h : ℝ) : Prop where
  len : G.l = F.l
  rot : G.R = F.R
  center : G.c = F.c + h • F.u

end Frame

/-! ## Frame algebra -/

namespace Frame

variable (F G H : Frame)
variable (x : R3) (v w : R3 → R3)

@[simp] theorem l_comp : (F.comp G).l = F.l * G.l := rfl
@[simp] theorem R_comp : (F.comp G).R = F.R.comp G.R := rfl
@[simp] theorem c_comp : (F.comp G).c = F.space G.c := rfl
@[simp] theorem u_comp : (F.comp G).u = F.u + F.l⁻¹ • F.R G.u := rfl

@[simp] theorem l_symm : F.symm.l = F.l⁻¹ := rfl
@[simp] theorem R_symm : F.symm.R = transp F.R := rfl
@[simp] theorem c_symm : F.symm.c = -(F.l⁻¹ • transp F.R F.c) := rfl
@[simp] theorem u_symm : F.symm.u = -(F.l • transp F.R F.u) := rfl

@[simp] theorem l_still : F.still.l = F.l := rfl
@[simp] theorem R_still : F.still.R = F.R := rfl
@[simp] theorem c_still : F.still.c = F.c := rfl
@[simp] theorem u_still : F.still.u = 0 := rfl

@[simp] theorem l_refl : refl.l = 1 := rfl
@[simp] theorem R_refl : refl.R = 1 := rfl
@[simp] theorem c_refl : refl.c = 0 := rfl
@[simp] theorem u_refl : refl.u = 0 := rfl

theorem ne : F.l ≠ 0 := F.pos.ne'

@[simp] theorem space_zero : F.space 0 = F.c := by simp [space]

theorem space_add (y) : F.space (x + y) = F.space x + F.l • F.R y := by
  rw [space, map_add, smul_add, ← add_assoc]
  rfl

theorem space_sub_space (y) : F.space x - F.space y = F.l • F.R (x - y) := by
  simp [space, smul_sub]

theorem dist_space (y) : dist (F.space x) (F.space y) = F.l * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, space_sub_space, norm_smul_of_nonneg F.pos.le, F.rot.norm]

theorem dist_space_center : dist (F.space x) F.c = F.l * ‖x‖ := by
  rw [← F.space_zero, dist_space, dist_zero_right]

@[simp] theorem space_refl : refl.space x = x := by simp [space]

@[simp] theorem space_still : F.still.space = F.space := rfl

theorem space_comp : (F.comp G).space x = F.space (G.space x) := by
  simp [space, smul_add, mul_smul, add_assoc]

@[simp] theorem space_symm_space : F.symm.space (F.space x) = x := by
  simp [space, smul_add, F.rot.transpose_apply, F.ne]

@[simp] theorem space_space_symm : F.space (F.symm.space x) = x := by
  simp [space, smul_add, F.rot.apply_transpose, F.ne]

theorem comp_assoc : (F.comp G).comp H = F.comp (G.comp H) := by
  apply Frame.ext
  · simp [mul_assoc]
  · rfl
  · exact space_comp F G H.c
  · simp [smul_comm F.l⁻¹ G.l⁻¹, mul_smul, smul_add, add_assoc]

@[simp] theorem refl_comp : refl.comp F = F := by
  apply Frame.ext <;> simp
  rfl

@[simp] theorem comp_refl : F.comp refl = F := by
  apply Frame.ext <;> simp
  rfl

@[simp] theorem symm_comp_self : F.symm.comp F = refl := by
  apply Frame.ext
  · simp [F.ne]
  · apply ContinuousLinearMap.ext
    exact F.rot.transpose_apply
  · simpa using F.space_symm_space 0
  · simp

@[simp] theorem self_comp_symm : F.comp F.symm = refl := by
  apply Frame.ext
  · simp [F.ne]
  · apply ContinuousLinearMap.ext
    exact F.rot.apply_transpose
  · simpa using F.space_space_symm 0
  · simp [F.rot.apply_transpose, F.ne]

theorem comp_left_injective : Function.Injective F.comp := by
  intro G H h
  simpa [← comp_assoc] using congrArg F.symm.comp h

theorem comp_right_injective : Function.Injective (·.comp F : Frame → Frame) := by
  intro G H h
  simpa [comp_assoc] using congrArg (·.comp F.symm : Frame → Frame) h

@[simp] theorem symm_symm : F.symm.symm = F :=
  F.symm.comp_left_injective (by simp)

theorem symm_comp : (F.comp G).symm = G.symm.comp F.symm := by
  apply (F.comp G).comp_left_injective
  rw [self_comp_symm, comp_assoc, ← comp_assoc G, self_comp_symm, refl_comp, self_comp_symm]

@[simp] theorem still_still : F.still.still = F.still := rfl
@[simp] theorem still_refl : refl.still = refl := rfl

theorem still_comp : (F.comp G).still = F.still.comp G.still := by
  apply Frame.ext <;> simp

theorem still_symm : F.symm.still = F.still.symm := by
  apply Frame.ext <;> simp

theorem norm_pull : ‖F.pull v x‖ = F.l * ‖v (F.space x)‖ := by
  rw [pull, norm_smul_of_nonneg F.pos.le, F.rot.transpose.norm]

theorem norm_vel : ‖F.vel v x‖ = F.l * ‖v (F.space x) - F.u‖ := by
  rw [vel, norm_smul_of_nonneg F.pos.le, F.rot.transpose.norm]

theorem norm_vort : ‖F.vort v x‖ = F.l ^ 2 * ‖v (F.space x)‖ := by
  rw [vort, norm_smul_of_nonneg (sq_nonneg _), F.rot.transpose.norm]

@[simp] theorem vel_still : F.still.vel v = F.pull v := by
  funext x
  simp [pull, vel]

theorem vel_eq : F.vel v x = F.pull v x - F.l • transp F.R F.u := by
  simp [pull, vel, smul_sub]

/-- Slot boost in slot units. -/
def boost := F.l • transp F.R F.u

theorem vel_boost :
    F.vel v = fun y => F.pull v y - F.boost :=
  funext fun _ => F.vel_eq ..

theorem pull_symm_space : F.symm.pull v (F.space x) = F.l⁻¹ • F.R (v x) := by
  simp [pull]

theorem vort_symm_space :
    F.symm.vort v (F.space x) = F.l⁻¹ ^ 2 • F.R (v x) := by
  simp [vort]

@[simp] theorem pull_refl : refl.pull v = v := by
  funext x
  simp [pull]

@[simp] theorem pull_still : F.still.pull v = F.pull v := rfl

theorem pull_comp : (F.comp G).pull v = G.pull (F.pull v) := by
  funext x
  simp [pull, space_comp, transp_comp, mul_smul,
    smul_comm F.l G.l]

@[simp] theorem pull_pull_symm : F.pull (F.symm.pull v) = v := by
  rw [← pull_comp, symm_comp_self, pull_refl]

@[simp] theorem pull_symm_pull : F.symm.pull (F.pull v) = v := by
  rw [← pull_comp, self_comp_symm, pull_refl]

@[simp] theorem vort_refl : refl.vort v = v := by
  funext x
  simp [vort]

@[simp] theorem vort_still : F.still.vort v = F.vort v := rfl

theorem vort_comp : (F.comp G).vort v = G.vort (F.vort v) := by
  funext x
  simp [vort, space_comp, transp_comp, mul_smul,
    smul_comm (F.l ^ 2) (G.l ^ 2), mul_pow]

@[simp] theorem vort_vort_symm : F.vort (F.symm.vort v) = v := by
  rw [← vort_comp, symm_comp_self, vort_refl]

@[simp] theorem vort_symm_vort : F.symm.vort (F.vort v) = v := by
  rw [← vort_comp, self_comp_symm, vort_refl]

@[simp] theorem vel_refl : refl.vel v = v := by
  funext x
  simp [vel]

theorem vel_comp : (F.comp G).vel v = G.vel (F.vel v) := by
  funext x
  simp [vel, space_comp, transp_comp, mul_smul,
    smul_comm F.l G.l, smul_sub, F.rot.transpose_apply, F.ne, ← sub_sub]

@[simp] theorem vel_vel_symm : F.vel (F.symm.vel v) = v := by
  rw [← vel_comp, symm_comp_self, vel_refl]

@[simp] theorem vel_symm_vel : F.symm.vel (F.vel v) = v := by
  rw [← vel_comp, self_comp_symm, vel_refl]

@[simp] theorem pull_zero : F.pull 0 = 0 := by
  funext x
  simp [pull]

theorem pull_add : F.pull (v + w) = F.pull v + F.pull w := by
  funext x
  simp [pull, smul_add]

theorem pull_sub : F.pull (v - w) = F.pull v - F.pull w := by
  funext x
  simp [pull, smul_sub]

@[simp] theorem vort_zero : F.vort 0 = 0 := by
  funext x
  simp [vort]

theorem vort_add : F.vort (v + w) = F.vort v + F.vort w := by
  funext x
  simp [vort, smul_add]

theorem vort_sub : F.vort (v - w) = F.vort v - F.vort w := by
  funext x
  simp [vort, smul_sub]

theorem vel_add : F.vel (v + w) = F.vel v + F.pull w := by
  funext x
  rw [Pi.add_apply, vel_eq, vel_eq, pull_add, Pi.add_apply, add_sub_right_comm]

theorem vel_sub_vel : F.vel v - F.vel w = F.pull (v - w) := by
  funext x
  rw [Pi.sub_apply, vel_eq, vel_eq, pull_sub, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem norm_vel_sub :
    ‖F.vel v x - F.vel w x‖ = F.l * ‖v (F.space x) - w (F.space x)‖ := by
  rw [← Pi.sub_apply, vel_sub_vel, norm_pull, Pi.sub_apply]

namespace March

variable {F G} {F' G' : Frame} {s t : ℝ}

theorem space (h : F.March F' s) (x) :
    F'.space x = F.space x + s • F.u := by
  rw [Frame.space, Frame.space, h.len, h.rot, h.center, add_right_comm]

theorem static (h : F.u = 0) : F.March F s :=
  ⟨rfl, rfl, by simp [h]⟩

theorem comp (h : F.March F' s) (h' : G.March G' t) (he : s = F.l ^ 2 * t) :
    (F.comp G).March (F'.comp G') s where
  len := by simp [h.len, h'.len]
  rot := by simp [h.rot, h'.rot]
  center := by
    rw [c_comp, h.space, h'.center, space_add, map_smul, u_comp,
      smul_add, smul_smul, smul_smul]
    have ha : s * F.l⁻¹ = F.l * t := by rw [he]; field_simp [F.ne]
    rw [ha, c_comp, add_right_comm, add_assoc]

end March

end Frame
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
