module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round

/-!
# A direct screen coordinate calculation

For the round-ray estimates we used a frame rotating with the time coordinate.
To compute screen coordinates one can cancel out the rotation at the evaluation
point. This gives simple formulas, even for moving points and very large times.

Here are those formulas as functions of position and velocity, and their
symmetry properties. In particular for a reversed ray, with four-velocity
minus the reversed four-velocity, the pitch is unchanged, but in transporting
screen coordinates of vectors (just reversed, no minus) one has to negate
the second coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Direct

set_option autoImplicit false

@[expose] public section
noncomputable section

open AxK ZoomCalc

variable [Zoom]

/-- Cross product. -/
def wedge (a b : KV 3) : KV 3 :=
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

/-- Radial derivative. -/
def radial (x v : K4) : K :=
  sdir x ⬝ᵥ ksp v

/-- Corotating angular differential, rotated back. -/
def grad (s : K) (x v : K4) : KV 3 :=
  (srad x)⁻¹ • (ksp v - radial x v • sdir x) - (s/3 * T v) • axial (sdir x)

def speed (s : K) (x v : K4) : K :=
  K.sqrt (grad s x v ⬝ᵥ grad s x v)

def front (s : K) (x v : K4) : KV 3 :=
  (speed s x v)⁻¹ • grad s x v

def side (s : K) (x v : K4) : KV 3 :=
  wedge (sdir x) (front s x v)

def pitch (s : K) (x v : K4) : K :=
  -(axial (sdir x) ⬝ᵥ front s x v)

def coords (s : K) (x v w : K4) : Vec2 K :=
  ![(radial x w - T w / T v * radial x v) / K.sqrt 3, side s x v ⬝ᵥ grad s x w]

/-- Spatial part of reversal. This has positive orientation. -/
def flip (a : KV 3) : KV 3 :=
  vec3 (a 0) (-a 1) (-a 2)

/-! ## Rotation algebra -/

variable (z : K) (a b : KV 3)

private theorem turn_def :
    turn z a =
      vec3 (z.cos * a 0 - z.sin * a 1) (z.sin * a 0 + z.cos * a 1) (a 2) := by
  funext i
  fin_cases i <;> rfl

theorem turn_dot_turn : turn z a ⬝ᵥ turn z b = a ⬝ᵥ b := by
  rw [turn_def, turn_def]
  simp only [dotProduct, Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
  linear_combination (a 0 * b 0 + a 1 * b 1) * K.sin_sq_add_cos_sq z

private theorem ext {a b : KV 3} (h : a 0 = b 0) (i : a 1 = b 1) (j : a 2 = b 2) : a = b := by
  rw [←vec3_eta a, h, i, j, vec3_eta]

theorem wedge_turn : wedge (turn z a) (turn z b) = turn z (wedge a b) := by
  apply ext <;> simp only [wedge, turn_def, vec3_0, vec3_1, vec3_2]
  · ring
  · ring
  · linear_combination (a 0 * b 1 - a 1 * b 0) * K.sin_sq_add_cos_sq z

theorem axial_turn : axial (turn z a) = turn z (axial a) := by
  apply ext
  · simp only [axial, turn_def, vec3_0, vec3_1]; ring
  · simp only [axial, turn_def, vec3_0, vec3_1]; ring
  · rfl

theorem turn_sub : turn z (a-b) = turn z a - turn z b := by
  apply ext
  · simp only [turn_def, vec3_0, Pi.sub_apply]; ring
  · simp only [turn_def, vec3_1, Pi.sub_apply]; ring
  · rfl

theorem turn_smul (c : K) : turn z (c • a) = c • turn z a := by
  apply ext
  · simp only [turn_def, vec3_0, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [turn_def, vec3_1, Pi.smul_apply, smul_eq_mul]; ring
  · rfl

theorem flip_dot_flip : flip a ⬝ᵥ flip b = a ⬝ᵥ b := by
  simp only [dotProduct, Fin.sum_univ_three, flip, vec3_0, vec3_1, vec3_2, neg_mul_neg]

theorem wedge_flip : wedge (flip a) (flip b) = flip (wedge a b) := by
  apply ext <;> simp [wedge, flip, add_comm, sub_eq_add_neg]

theorem axial_flip : axial (flip a) = -flip (axial a) := by
  apply ext <;> simp [axial, flip]

theorem flip_sub : flip (a-b) = flip a - flip b := by
  apply ext <;> simp [flip, sub_eq_add_neg, add_comm]

theorem flip_smul (c : K) : flip (c • a) = c • flip a := by
  apply ext <;> simp [flip]

theorem wedge_neg : wedge a (-b) = -wedge a b := by
  apply ext <;> simp [wedge, sub_eq_add_neg, add_comm]

/-! ## The direct formula -/

variable (s : K) (g : Background K) (p : Phase K) (x v w : K4)

theorem radial_eq : radial x v = dr x ⬝ᵥ v := by
  conv_rhs => rw [← ktx_ksp v]
  rw [dr, ktx_dotProduct, zero_mul, zero_add]
  rfl

theorem dn_eq : dn s x v = turn (-s/3 * T x) (grad s x v) := by
  simp only [dn, grad, radial_eq, n, turn_sub, turn_smul, axial_turn]

theorem front_eq :
    Round.front s g p = turn (-s/3 * T p.1) (front s p.1 (vel g p)) := by
  simp only [front, speed, Round.front, W, dn_eq, turn_dot_turn, turn_smul]

theorem side_eq :
    Round.side s g p = turn (-s/3 * T p.1) (side s p.1 (vel g p)) := by
  rw [side, ← wedge_turn, ← front_eq]
  rfl

theorem pitch_eq : Round.pitch s g p = pitch s p.1 (vel g p) := by
  rw [Round.pitch, front_eq, n, axial_turn, turn_dot_turn]
  rfl

theorem coords_eq :
    Round.coords s g p w = coords s p.1 (vel g p) w := by
  simp only [Round.coords, coords, radial_eq, pace, dn_eq, side_eq, turn_dot_turn,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-! ## Translation and rotation -/

theorem pitch_shiftT (t : K) : pitch s (shiftT t x) v = pitch s x v := by
  simp [pitch, front, speed, grad, radial, sdir, shiftT, srad]

theorem coords_shiftT (t : K) :
    coords s (shiftT t x) v w = coords s x v w := by
  simp [coords, side, front, speed, grad, radial, sdir, shiftT, srad]

theorem T_rot : T (rot z x) = T x := rfl

theorem ksp_rot : ksp (rot z x) = turn z (ksp x) := by
  apply ext <;> rfl

private theorem radiusRot : srad (rot z x) = srad x := by
  rw [srad, ksp_rot, turn_dot_turn]; rfl

theorem sdir_rot : sdir (rot z x) = turn z (sdir x) := by
  rw [sdir, radiusRot, ksp_rot, ← turn_smul]; rfl

theorem radial_rot : radial (rot z x) (rot z v) = radial x v := by
  rw [radial, ksp_rot, sdir_rot, turn_dot_turn]; rfl

theorem grad_rot : grad s (rot z x) (rot z v) = turn z (grad s x v) := by
  simp only [grad, ksp_rot, radiusRot, sdir_rot, axial_turn, T_rot, radial_rot,
    turn_sub, turn_smul]

theorem speed_rot : speed s (rot z x) (rot z v) = speed s x v := by
  rw [speed, grad_rot, turn_dot_turn]; rfl

theorem front_rot : front s (rot z x) (rot z v) = turn z (front s x v) := by
  rw [front, grad_rot, speed_rot, ← turn_smul]; rfl

theorem side_rot : side s (rot z x) (rot z v) = turn z (side s x v) := by
  rw [side, front_rot, sdir_rot, wedge_turn]; rfl

theorem pitch_rot : pitch s (rot z x) (rot z v) = pitch s x v := by
  rw [pitch, sdir_rot, axial_turn, front_rot, turn_dot_turn]; rfl

theorem coords_rot :
    coords s (rot z x) (rot z v) (rot z w) = coords s x v w := by
  simp only [coords, T_rot, radial_rot, grad_rot, side_rot, turn_dot_turn]

/-! ## Reversal -/

theorem T_rev : T (rev x) = -T x :=
  neg_div ..

theorem T_neg : T (-x) = -T x :=
  neg_div ..

theorem ksp_rev : ksp (rev x) = flip (ksp x) := by
  apply ext <;> rfl

private theorem radiusRev : srad (rev x) = srad x := by
  rw [srad, ksp_rev, flip_dot_flip]; rfl

theorem sdir_rev : sdir (rev x) = flip (sdir x) := by
  rw [sdir, radiusRev, ksp_rev, ← flip_smul]; rfl

theorem radial_rev : radial (rev x) (rev v) = radial x v := by
  rw [radial, ksp_rev, sdir_rev, flip_dot_flip]; rfl

theorem radial_neg : radial x (-v) = -radial x v := by
  simp only [radial, ksp_neg, dotProduct_neg]

theorem grad_rev : grad s (rev x) (rev v) = flip (grad s x v) := by
  simp only [grad, ksp_rev, radiusRev, sdir_rev, axial_flip, T_rev, radial_rev,
    flip_sub, flip_smul, mul_neg, neg_smul, smul_neg, neg_neg]

theorem grad_neg : grad s x (-v) = -grad s x v := by
  simp only [grad, ksp_neg, T_neg, radial_neg, mul_neg, neg_smul, smul_neg, smul_sub]
  abel

theorem speed_reverse : speed s (rev x) (-rev v) = speed s x v := by
  rw [speed, grad_neg, grad_rev, dotProduct_neg, neg_dotProduct, neg_neg,
    flip_dot_flip]
  rfl

theorem front_reverse : front s (rev x) (-rev v) = -flip (front s x v) := by
  rw [front, grad_neg, grad_rev, speed_reverse, smul_neg, ← flip_smul]; rfl

theorem side_reverse : side s (rev x) (-rev v) = -flip (side s x v) := by
  rw [side, front_reverse, sdir_rev, wedge_neg, wedge_flip]; rfl

theorem pitch_reverse : pitch s (rev x) (-rev v) = pitch s x v := by
  rw [pitch, sdir_rev, axial_flip, front_reverse, dotProduct_neg, neg_dotProduct,
    neg_neg, flip_dot_flip]; rfl

theorem coords_reverse :
    coords s (rev x) (-rev v) (rev w) =
    ![coords s x v w 0, -coords s x v w 1] := by
  rw [coords, radial_neg, radial_rev, radial_rev, T_neg, T_rev, T_rev,
    neg_neg, neg_div, neg_mul_neg, side_reverse, grad_rev, neg_dotProduct,
    flip_dot_flip]
  rfl

/-! ## Positive velocity scaling -/

variable {c : K}

theorem T_smul : T (c • x) = c * T x :=
  mul_div_assoc ..

theorem radial_smul : radial x (c • v) = c * radial x v := by
  simp only [radial, ksp_smul, dotProduct_smul, smul_eq_mul]

theorem grad_smul : grad s x (c • v) = c • grad s x v := by
  rw [grad, grad, ksp_smul, radial_smul, mul_smul, ← smul_sub, T_smul,
    mul_left_comm (s / 3) c, mul_smul, smul_comm _ c, ← smul_sub]

theorem speed_smul (h : 0 < c) : speed s x (c • v) = c * speed s x v := by
  rw [speed, grad_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, K.sqrt_mul (sq_nonneg _), K.sqrt_sq h.le]
  rfl

theorem front_smul (h : 0 < c) : front s x (c • v) = front s x v := by
  rw [front, speed_smul _ _ _ h, grad_smul, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ h.ne', mul_one]
  rfl

theorem side_smul (h : 0 < c) : side s x (c • v) = side s x v := by
  rw [side, front_smul _ _ _ h]; rfl

theorem pitch_smul (h : 0 < c) : pitch s x (c • v) = pitch s x v := by
  rw [pitch, front_smul _ _ _ h]; rfl

theorem coords_smul (h : 0 < c) :
    coords s x (c • v) w = coords s x v w := by
  rw [coords, radial_smul, T_smul, side_smul _ _ _ h, mul_comm c (T v),
    div_mul_eq_div_div, ← mul_assoc _ c, div_mul_cancel₀ _ h.ne']
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Direct
