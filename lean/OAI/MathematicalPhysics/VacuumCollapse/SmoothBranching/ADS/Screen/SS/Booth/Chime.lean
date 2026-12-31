module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenKinScrew

/-!
# Projection algebra on the price-field screen

At the round screen, Schwarzschild splits orthogonally as the
induced metric and a normal slot. Consequences for trace-free
projections and kinematic rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

def adjust (n : KS2) (l v : K) : KMat 4 4 :=
  let z := (-l/3) • dt + v • axis (ring 3 n)
  Matrix.vecMulVec dt z + Matrix.vecMulVec z dt

open Kin Kin.Rock Matrix

theorem ring_face (n) : ring 3 n = face 0 n := rfl

theorem ring_mem {w : ℝ} (n : KS2) : ring 3 n ∈ extAF w :=
  .inl (StageFloor.srad_face 0 n).ge

/-- Scalar blocks on time and radial lines, identity on their orthogonal. -/
def block (n : KS2) (a b : K) : KMat 4 4 :=
  tang n - (1-a) • vecMulVec dt dt + b • vecMulVec (normal n) (normal n)

section
variable (n : KS2) (a b : K)

theorem gam_eq : gam n = block n (-1/3) 0 := by
  rw [gam, block, zero_smul, add_zero]
  norm_num

theorem tang_eq_block : tang n = block n 1 0 := by simp [block]

theorem blk_t : (block n a b)ᵀ = block n a b := by
  simp [block, transpose_vecMulVec, transpose_tang]

theorem blk_one : block n 1 1 = 1 := by
  simp [block, tang_eq]

theorem tr_eq (H) : tr n H = (block n (-3) 0 * H).trace := by
  rw [← blk_t, ← EE.pair_eq_trace, tr, block]
  norm_num

theorem tr_linear : IsLinearMap K (tr n) where
  map_add H H' := by simp only [tr_eq, mul_add, trace_add]
  map_smul a H := by simp only [tr_eq, Matrix.mul_smul, trace_smul]

variable [AxK.Theory]

theorem blk_mulVec (x) :
    block n a b *ᵥ x =
    x - ((1-a)*x 0) • dt - ((1-b)*(normal n ⬝ᵥ x)) • normal n := by
  simp only [block, add_mulVec, sub_mulVec, tang_mulVec, smul_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, dt_dotProduct]
  module

theorem blk_dt : block n a b *ᵥ dt = a • dt := by
  rw [blk_mulVec, dotProduct_comm, dt_dotProduct, normal_zero, dt_zero]
  module

theorem blk_n : block n a b *ᵥ normal n = b • normal n := by
  rw [blk_mulVec, normal_zero, normal_sq]
  module

theorem blk_mul (x y) : block n a b * block n x y = block n (a*x) (b*y) := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, blk_mulVec n x, mulVec_sub, mulVec_sub,
    mulVec_smul, mulVec_smul, blk_dt, blk_n, blk_mulVec, blk_mulVec]
  module

theorem bg_eq : schwarzPilot.g (ring 3 n) = block n (-1/3) 3 := by
  have e : keta 4 = 1 - (2 : K) • vecMulVec dt dt := by
    ext i j
    simp only [keta, diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      vecMulVec_apply, dt_eq, Pi.single_apply, smul_eq_mul]
    grind only
  change keta 4 + _ + _ • vecMulVec (dr (ring 3 n)) (dr (ring 3 n)) = _
  rw [e, ring_face, dr_face, StageFloor.srad_face, block, tang_eq]
  unfold KerrK.square
  module

theorem up_eq : (schwarzPilot.g (ring 3 n))⁻¹ = block n (-3) (1/3) := by
  apply inv_eq_right_inv
  rw [bg_eq, blk_mul]
  norm_num [blk_one]

theorem radial_up :
    ktx 0 n.val ᵥ* (schwarzPilot.g (ring 3 n))⁻¹ = (1/3:K) • ktx 0 n.val := by
  rw [up_eq, ← mulVec_transpose, blk_t]
  exact blk_n ..

theorem cut_blk : cut n (block n a b) = block n a 0 := by
  rw [cut, tang_eq_block, blk_mul, blk_mul, one_mul, mul_one, mul_zero]

theorem cut_gam : cut n (gam n) = gam n := by rw [gam_eq, cut_blk]

theorem cut_bg : cut n (schwarzPilot.g (ring 3 n)) = gam n := by rw [bg_eq, cut_blk, gam_eq]

theorem trace_cut_blk (H) :
    (block n a b * cut n H).trace = (block n a 0 * H).trace := by
  rw [cut, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [← cut_blk n a b]
  rfl

theorem tr_cut (H) : tr n (cut n H) = tr n H := by
  rw [tr_eq, tr_eq, trace_cut_blk]

theorem tr_eq_bg (H) :
    tr n (cut n H) = EE.pair (schwarzPilot.g (ring 3 n))⁻¹ (cut n H) := by
  rw [tr_cut, tr_eq, up_eq, EE.pair_eq_trace, blk_t, trace_cut_blk]

theorem tr_gam : tr n (gam n) = 3 := by
  rw [tr_eq, gam_eq, blk_mul, show (-3:K)*(-1/3) = 1 by norm_num, mul_zero,
    ← tang_eq_block, tang_eq, trace_sub, trace_vecMulVec, normal_sq]
  norm_num

end

/-! ## Frame and tangential projection -/

theorem cut_linear (n) : IsLinearMap K (cut n) where
  map_add x y := by simp only [cut, mul_add, add_mul]
  map_smul a x := by simp only [cut, Matrix.mul_smul, Matrix.smul_mul]

theorem cut_mul (n) {A B : KMat 4 4} (h : A * tang n = A) (k : B * tang n = B) (G) :
    cut n (Aᵀ * G * B) = Aᵀ * G * B := by
  have t : tang n * Aᵀ = Aᵀ := by
    rw [← transpose_tang, ← transpose_mul, h]
  rw [cut, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc _ _ (tang n), k]

theorem cut_cut (n H) : cut n (cut n H) = cut n H := by
  simpa only [cut, transpose_tang] using cut_mul n (tang_sq n) (tang_sq n) H

theorem symm_clin {p : Pilot} {n : KS2} {h : Ten} {T : K} (b : Knob)
    (g : (p.g (face 0 n)).IsSymm) (u : (h (face T n)).IsSymm) :
    (clin p h b T n).IsSymm := by
  simp only [Matrix.IsSymm, clin, cut, dpin, transpose_sub, transpose_mul, transpose_tang, u.eq,
    transpose_add, transpose_smul, g.eq, transpose_transpose, Matrix.mul_assoc]
  rw [add_comm ((frame _ _)ᵀ * (_ * dframe _ _))]

variable [AxK.Theory]

theorem cut_clin (p h b T n) : cut n (clin p h b T n) = clin p h b T n := by
  simp only [clin, dpin, (cut_linear n).map_sub, cut_cut, (cut_linear n).map_add,
    (cut_linear n).map_smul, cut_mul, frame_tang, dframe_tang]

theorem blk_axis (n a b) : block n a b *ᵥ axis (ring 3 n) = axis (ring 3 n) := by
  rw [blk_mulVec, axis_zero, ring_face, ← dr_face 0, dr_dot_axis]
  module

/-- Identify lapse and screw-rate slots, leaving only
the conformal slot. -/
theorem clin_eq (h : Ten) (a : Knob) (n) :
    clin schwarzPilot h a 0 n =
      cut n (h (ring 3 n)) - ((a.1 n) • gam n + adjust n a.2.1 a.2.2) := by
  have fr : frame stand n = tang n := by
    rw [frame_eq_kick _ _ 0]
    change kick 1 0 _ * _ = _
    rw [kick_one, Matrix.one_mul]
  rw [clin, dpin, fr, transpose_tang, show stand.1 n = 0 from rfl, add_zero, one_smul,
    ← ring_face, ← cut, cut_bg]
  congr 2
  rw [dframe, adjust, bg_eq, ← ring_face, tang_eq_block, Matrix.mul_assoc, blk_mul,
    blk_mul, transpose_vecMulVec, vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, blk_t]
  simp only [mulVec_add, mulVec_smul, blk_dt, blk_axis, one_mul, mul_one]
  rw [smul_smul, show a.2.1 * (-1/3) = -a.2.1/3 by ring]

theorem clin_tf (h : Ten) (a : Knob) (n) :
    tf n (clin schwarzPilot h a 0 n) =
    tf n (h (ring 3 n) - adjust n a.2.1 a.2.2) := by
  rw [clin_eq, tf, tf]
  simp only [(cut_linear _).map_sub, (cut_linear _).map_add, (cut_linear _).map_smul,
    (tr_linear _).map_sub, (tr_linear _).map_add, (tr_linear _).map_smul,
    cut_cut, cut_gam, tr_gam, tr_cut, smul_eq_mul]
  module

theorem tf_tf (n H) : tf n (tf n H) = tf n H := by
  simp only [tf, (cut_linear _).map_sub, (cut_linear _).map_smul,
    (tr_linear _).map_sub, (tr_linear _).map_smul,
    cut_cut, cut_gam, tr_gam, tr_cut, smul_eq_mul]
  module

theorem blk_comm (n φ b a) :
    block (move b φ n) a 0 * moveM b φ = moveM b φ * block n a 0 := by
  simp only [block, zero_smul, add_zero, sub_mul, mul_sub, moveM_tang, Matrix.mul_smul,
    Matrix.smul_mul, vecMulVec_mul, mul_vecMulVec, dt_moveM, moveM_dt]

theorem tr_neg (n H) :
    tr (-n) (parityM * H * parityM) = tr n H := by
  have h := blk_comm n 0 true (-3)
  rw [moveM_parity, move_parity] at h
  rw [tr_eq, tr_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, trace_mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, parityM_mul_self, Matrix.one_mul]

/-! ## Reference motions and dial -/

section
omit [AxK.Theory]

theorem kill_linear : IsLinearMap K kill where
  map_add c d := by
    funext x
    rw [Pi.add_apply, kill, kill, kill, ksp_add, add_kcross3, ← ktx_add, Pi.add_apply]
  map_smul a c := by
    funext x
    rw [Pi.smul_apply, kill, kill, ksp_smul, smul_kcross3, ← ktx_smul]
    rfl

theorem post_linear : IsLinearMap K post where
  map_add c d := by
    funext n; simp only [Pi.add_apply, post, kill_linear.map_add, mulVec_add]
  map_smul a c := by
    funext n; simp only [Pi.smul_apply, post, kill_linear.map_smul, mulVec_smul]

theorem kill_radial (c : KV 4) (n : KS2) : normal n ⬝ᵥ kill c (ring 3 n) = 0 := by
  rw [kill, normal, ring, ksp_ktx, ktx_dotProduct, zero_mul, zero_add,
    kcross3_smul, dotProduct_smul, dot_kcross3_right, smul_zero]

theorem kill_parity (c x) : kill c (parity x) = parity (kill c x) := by
  simp only [kill, parity, ksp_ktx, kcross3_neg, ktx_zero]

end

theorem post_gam (c : KV 4) (n : KS2) : post c n = gam n *ᵥ kill c (ring 3 n) := by
  change schwarzPilot.g _ *ᵥ _ = _
  simp only [bg_eq, gam_eq, blk_mulVec, kill_radial, mul_zero, zero_smul]

omit [AxK.Theory] in
theorem kill_rot (z v x) : kill (rot z v) (rot z x) = rot z (kill v x) := by
  let c := K.cos z
  let s := K.sin z
  funext i; fin_cases i
  · rfl
  · change (s*v 1 + c*v 2)*x 3 - v 3*(s*x 1 + c*x 2) =
      c*(v 2*x 3 - v 3*x 2) - s*(v 3*x 1 - v 1*x 3)
    ring
  · change v 3*(c*x 1 - s*x 2) - (c*v 1-s*v 2)*x 3 =
      s*(v 2*x 3 - v 3*x 2) + c*(v 3*x 1 - v 1*x 3)
    ring
  · change (c*v 1-s*v 2)*(s*x 1 + c*x 2) - (s*v 1 + c*v 2)*(c*x 1 - s*x 2) =
      v 1*x 2 - v 2*x 1
    have h : s^2 + c^2 = 1 := z.sin_sq_add_cos_sq
    linear_combination (v 1*x 2-v 2*x 1)*h

theorem ring_parity (n) : ring 3 (-n) = parity (ring 3 n) := by
  have e := moveM_ray true 0 0 n 3
  rw [moveM_parity, move_parity, parityM_mulVec] at e
  exact e.symm

theorem ring_turn (z n) : ring 3 (turn z n) = rot z (ring 3 n) :=
  (moveM_ray false z 0 n 3).symm.trans (rotM_mulVec ..)

theorem gam_neg (n) : gam (-n) = parityM * gam n * parityM := by
  have h := blk_comm n 0 true (-1/3)
  rw [moveM_parity, move_parity] at h
  rw [gam_eq, gam_eq, ← h, Matrix.mul_assoc, parityM_mul_self, Matrix.mul_one]

theorem post_parity (v n) : post v (-n) = parity (post v n) := by
  rw [post_gam, post_gam, ring_parity, kill_parity, gam_neg, ← mulVec_mulVec,
    parityM_mulVec, parity_parity, ← mulVec_mulVec, parityM_mulVec]

theorem post_turn (z v n) :
    post ((rotM z)ᵀ *ᵥ v) n = (rotM z)ᵀ *ᵥ post v (turn z n) := by
  rw [transpose_rotM, rotM_mulVec, rotM_mulVec]
  apply rot_injective z
  have h : gam (turn z n) * rotM z = rotM z * gam n := by
    rw [gam_eq, gam_eq]
    exact blk_comm n z false _
  rw [rot_rot_neg, post_gam, post_gam, ← rotM_mulVec, mulVec_mulVec, ← h, ← mulVec_mulVec,
    rotM_mulVec, ← kill_rot, rot_rot_neg, ring_turn]

theorem turn_kill (z v) : turnVec z (kill v) = kill ((rotM z)ᵀ *ᵥ v) := by
  funext x
  rw [turnVec, transpose_rotM, rotM_mulVec, rotM_mulVec, ← kill_rot, rot_neg_rot]

section
omit [AxK.Theory]

theorem kill_lifts : Lifts (Function.uncurry kill) :=
  ⟨fun p => tx (p.1 0) (cross3 (sp p.1) (sp p.2)), fun _ _ _ h =>
    (h.fst 0).ktx (h.fst.ksp.cross3 h.snd.ksp)⟩

/-- Density testing a tensor against a reference motion. -/
def tinkle (v : KV 4) (h : Ten) (n : KS2) : K :=
  normal n ⬝ᵥ (h (ring 3 n) *ᵥ kill v (ring 3 n))

theorem dot_dial (h : Ten) (v : KV 4) :
    v ⬝ᵥ dial h = ∫ᶻ n, tinkle v h n ∂kArea2 := by
  let M : KV 4 →ₗ[K] K := {
    toFun v := ∫ᶻ n, tinkle v h n ∂kArea2
    map_add' _ _ := by
      simp only [tinkle, kill_linear.map_add, Pi.add_apply, mulVec_add, dotProduct_add, integralZ_add]
    map_smul' _ _ := by
      simp only [tinkle, kill_linear.map_smul, Pi.smul_apply, mulVec_smul, dotProduct_smul,
        smul_eq_mul, integralZ_const_mul, RingHom.id_apply] }
  change ∑ i, v i • M (Pi.single i 1) = M v
  simp only [← map_smul, ← map_sum]
  congr 1; funext i; simp [Pi.single_apply]

theorem dial_linear : IsLinearMap K dial where
  map_add h k := by
    funext i
    simp only [dial, Pi.add_apply, add_mulVec, dotProduct_add, integralZ_add]
  map_smul c h := by
    funext i
    simp only [dial, Pi.smul_apply, smul_mulVec, dotProduct_smul, smul_eq_mul, integralZ_const_mul]

theorem dial_congr {w : ℝ} {h k : Ten} (e : Set.EqOn h k (extAF w)) : dial h = dial k := by
  funext i
  simp only [dial, e (ring_mem _)]

section
variable [KGeom] {w : ℝ}

theorem normal_lifts : Lifts normal := StageFloor.lifts_tx (.const _) lifts_val

theorem ring_lifts : Lifts (Function.uncurry ring) :=
  StageFloor.lifts_tx (.const _) (.smul (.fst .id) ((LiftsOn.id.snd).post lifts_val))

theorem face_lifts : Lifts (ring 3) := ((LiftsOn.const _).pair .id).post ring_lifts

variable {I R : Type} [Reps I R] {s : Set I}

theorem face_in_family {E S : Type} [Reps E S] {g : I → KV 4 → E}
    (l : LiftsOn (Function.uncurry g) (s ×ˢ extAF w)) :
    LiftsOn (fun x => g x.1 (ring 3 x.2)) (s ×ˢ Set.univ) :=
  l.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post face_lifts))
    (fun _ h => ⟨h.1, ring_mem _⟩)

private theorem tinkle_lifts' {h : I → Ten} (v : KV 4) {n : I → KS2}
    (ln : LiftsOn n s) (l : LiftsOn (fun i => h i (ring 3 (n i))) s) :
    LiftsOn (fun i => tinkle v (h i) (n i)) s := by
  have a := ln.post normal_lifts
  have b := l.mulVec (((LiftsOn.const v).pair (ln.post face_lifts)).post kill_lifts)
  unfold tinkle dotProduct
  exact .sum (fun i _ => (a.apply i).mul (b.apply i))

theorem tinkle_lifts {h : Ten} (l : LiftsOn h (extAF w)) (v : KV 4) : Lifts (tinkle v h) :=
  tinkle_lifts' v .id (l.comp face_lifts (fun _ _ => ring_mem _))

theorem dial_lifts [GenericTheory] [KAreaRender] {h : I → Ten}
    (l : LiftsOn (Function.uncurry h) (s ×ˢ extAF w)) : LiftsOn (fun i => dial (h i)) s := by
  refine .pi fun j => ?_
  change LiftsOn (fun i => ∫ᶻ n, tinkle (Pi.single j 1) (h i) n ∂kArea2) s
  apply LiftsOn.integralZ_finite
  rw [kArea_set]
  exact tinkle_lifts' _ (.snd .id) (face_in_family l)

variable {q : ℝ}

theorem normal_price (n) : Price 0 (normal n) :=
  Price.zero.ktx (exactPrice_ksph_val n).price

theorem kill_face_price {v} (hv : Price q v) (n) : Price q (kill v (ring 3 n)) := by
  apply Price.ktx (hv _)
  rw [ring, ksp_ktx]
  simpa only [add_zero] using hv.ksp.kcross3 ((Price.ofNat 3).smul (exactPrice_ksph_val n).price)

omit [KGeom] in
theorem sphere_price [GenericTheory] [KAreaRender]
    {f : KS2 → K} (l : Lifts f) (b : ∀ n, Price q (f n)) :
    Price q (integralZ kArea2 f) := by
  have k : Price 0 kArea2.mass := by rw [kArea_mass]; exact .real _
  simpa only [zero_add] using price_integralZ_finite k (l.mono (Set.subset_univ _)) (fun _ _ => b _)

omit [KGeom] in
theorem slot_price (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem dial_price [GenericTheory] [KAreaRender] {h : Ten} (l : LiftsOn h (extAF w))
    (b : ∀ n, Price q (h (ring 3 n))) : Price q (dial h) := by
  intro i
  refine sphere_price (tinkle_lifts l _) fun n => ?_
  simpa only [normal, add_zero, zero_add] using (normal_price n).kdot
    ((b n).mulVec (kill_face_price (slot_price i) n))

end
end

section
variable [KGeom] {w : ℝ}

theorem dial_turn [KAreaSym] {h : Ten} (l : LiftsOn h (extAF w)) (z) :
    dial (turnTen z h) = (rotM z)ᵀ *ᵥ dial h := by
  suffices ∀ v, v ⬝ᵥ dial (turnTen z h) = v ⬝ᵥ ((rotM z)ᵀ *ᵥ dial h) from
    funext fun i => by simpa using this (Pi.single i 1)
  intro v
  rw [dotProduct_mulVec, vecMul_transpose, rotM_mulVec, dot_dial, dot_dial]
  rw [← kArea_move false z (tinkle_lifts l _)]
  congr 1; funext n
  have e : rotM z *ᵥ normal n = normal (move false z n) := moveM_normal false z n
  rw [tinkle, turnTen, ← mulVec_mulVec, ← mulVec_mulVec, rotM_mulVec, ← kill_rot,
    dotProduct_mulVec, vecMul_transpose, e, ← ring_turn]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
