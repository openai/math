module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# The boost and rotation algebra

Here we do some first-order algebra at a point of the cylinder, for
ADS ysetup §§4–5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped RealArith
open Matrix Real

theorem tExt {u v : V 4} (ht : u 0 = v 0) (hs : space u = space v) : u = v := by
  rw [← vecT_space u, ← vecT_space v, ht, hs]

theorem space_add (u v : V 4) : space (u + v) = space u + space v := rfl
theorem space_sub (u v : V 4) : space (u - v) = space u - space v := rfl
theorem space_smul (a : ℝ) (u : V 4) : space (a • u) = a • space u := rfl

-- notation

local notation:max "gx " i:arg p:arg => zGrad (Fin.castSucc i) p

variable (p : ESU)

abbrev x (p : ESU) : V 3 := S3.xyz p.2
abbrev z (p : ESU) := S3.z p.2

def boost (i : Fin 3) : V 4 :=
  vecT (cos p.1 * x p i) (sin p.1 • gx i p)

def rot (i j : Fin 3) : V 4 :=
  vecT 0 (x p i • gx j p - x p j • gx i p)

def dil : V 4 :=
  vecT (sin p.1 * z p) (-cos p.1 • zGrad 3 p)

/-- Covariant derivative of a boost (for the compact metric). -/
def jBoost (i : Fin 3) (u : V 4) : V 4 :=
  vecT (-sin p.1 * u 0 * x p i + cos p.1 * (gx i p ⬝ᵥ space u))
    ((cos p.1 * u 0) • gx i p - (sin p.1 * x p i) • space u)

def jRot (i j : Fin 3) (u : V 4) : V 4 :=
  vecT 0 ((gx i p ⬝ᵥ space u) • gx j p - (gx j p ⬝ᵥ space u) • gx i p)

def jDil (u : V 4) : V 4 :=
  vecT (cos p.1 * u 0 * z p + sin p.1 * (zGrad 3 p ⬝ᵥ space u))
    ((sin p.1 * u 0) • zGrad 3 p + (cos p.1 * z p) • space u)

def jZ : ZIdx → V 4 → V 4
  | .inl (.inl i) => jBoost p i
  | .inl (.inr i) => jRot p (i + 1) (i + 2)
  | .inr _ => fun u => z p • jDil p u + (zGrad 3 p ⬝ᵥ space u) • dil p

/-! ## The Gram matrix of spatial gradients -/

theorem grad_pack (i : Fin 4) :
    packQ (zGrad i p) (p.2.1 i) = mulQ (Pi.single i 1) p.2⁻¹.1 := by
  have h (a : V 4) :
      a ⬝ᵥ mulQ (Pi.single i 1) p.2⁻¹.1 = mulQ a p.2.1 i := by
    have h := dot_mulQ_right a (mulQ (Pi.single i 1) p.2⁻¹.1) p.2.1
    rw [mulQ_assoc, S3.mulQ_inv_left, mulQ_one, p.2.2, mul_one, dotProduct_single, mul_one] at h
    exact h.symm
  apply Qext
  · rw [imQ_packQ]
    funext j
    have hj := h (packQ (Pi.single j 1) 0)
    rw [dot_Q, imQ_packQ, reQ_packQ, single_dotProduct, one_mul, zero_mul, add_zero] at hj
    exact hj.symm
  · rw [S3.val_inv, reQ_packQ, re_mulQ_conj, single_dotProduct, one_mul]

theorem grad_basisAt (i : Fin 4) (v : V 3) :
    zGrad i p ⬝ᵥ v = S3.basisAt p.2 v i := by
  have h := dot_mulQ_right (packQ (zGrad i p) (p.2.1 i)) (packQ v 0) p.2.1
  rw [dot_packQ, p.2.2, mul_one, mul_zero, add_zero, grad_pack, mulQ_assoc,
    S3.mulQ_inv_left, mulQ_one, single_dotProduct, one_mul] at h
  exact h.symm

theorem grad_dot (i j : Fin 4) :
    zGrad i p ⬝ᵥ zGrad j p = (if i = j then 1 else 0) - p.2.1 i * p.2.1 j := by
  rw [eq_sub_iff_add_eq, ← dot_packQ, grad_pack, grad_pack, dot_mulQ_right, p.2⁻¹.2,
    mul_one, single_dotProduct, one_mul]
  exact Pi.single_apply _ _ _

def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem delta_comm (i j : Fin 3) : delta i j = delta j i := by
  simp only [delta, eq_comm]

theorem gx_dot (i j : Fin 3) : gx i p ⬝ᵥ gx j p = delta i j - x p i * x p j := by
  simp only [grad_dot, Fin.castSucc_inj]
  rfl

theorem gx_wall (i : Fin 3) : gx i p ⬝ᵥ zGrad 3 p = -(x p i * z p) := by
  rw [grad_dot, ite_eq_right (show i.castSucc ≠ 3 from Fin.castSucc_ne_last i), zero_sub]
  rfl

theorem wall_gx (i : Fin 3) : zGrad 3 p ⬝ᵥ gx i p = -(x p i * z p) := by
  rw [dotProduct_comm, gx_wall]

/-! ## Basic brackets -/

local macro "calcbracket" : tactic =>
  `(tactic| (simp only [boost, rot, dil, jBoost, jRot, jDil, space_add, space_sub,
      space_smul, space_vecT, vecT_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct_smul, dotProduct_sub, gx_dot, gx_wall, wall_gx, delta_comm] <;> try rarith))

theorem boost_boost (i j : Fin 3) :
    jBoost p j (boost p i) - jBoost p i (boost p j) = rot p i j := by
  apply tExt
  · calcbracket
  · funext a
    calcbracket
    rarith [sin_sq_add_cos_sq p.1 * (x p i * gx j p a - x p j * gx i p a)]

theorem rot_boost (i j k : Fin 3) :
    jBoost p k (rot p i j) - jRot p i j (boost p k) =
      delta j k • boost p i - delta i k • boost p j := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem rot_rot (i j k l : Fin 3) :
    jRot p k l (rot p i j) - jRot p i j (rot p k l) =
      delta j k • rot p i l - delta i k • rot p j l -
        (delta j l • rot p i k - delta i l • rot p j k) := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem boost_dil (i : Fin 3) : jDil p (boost p i) = jBoost p i (dil p) := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem rot_dil (i j : Fin 3) : jDil p (rot p i j) = jRot p i j (dil p) := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem dz_boost (i : Fin 3) :
    zGrad 3 p ⬝ᵥ space (boost p i) = z p * (-sin p.1 * x p i) := by calcbracket

theorem dz_rot (i j : Fin 3) : zGrad 3 p ⬝ᵥ space (rot p i j) = 0 := by calcbracket

theorem jBoost_smul (i : Fin 3) (a : ℝ) (u : V 4) :
    jBoost p i (a • u) = a • jBoost p i u := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem jRot_smul (i j : Fin 3) (a : ℝ) (u : V 4) :
    jRot p i j (a • u) = a • jRot p i j u := by
  apply tExt
  · calcbracket
  · funext; calcbracket

theorem rot_self (i : Fin 3) : rot p i i = 0 := by
  apply tExt
  · rfl
  · rw [rot, space_vecT, sub_self]; rfl

theorem rot_swap (i j : Fin 3) : rot p i j = -rot p j i := by
  apply tExt
  · exact (neg_zero (G := ℝ)).symm
  · change space _ = -space (rot p j i)
    rw [rot, rot, space_vecT, space_vecT, neg_sub]

def jBracket (a b : ZIdx) :=
  jZ p b (Z a p) - jZ p a (Z b p)

theorem jBracket_boost_dil (i : Fin 3) :
    jBracket p (.boost i) .dil = (-sin p.1 * x p i) • Z .dil p := by
  change z p • jDil p (boost p i) + _ - jBoost p i (z p • dil p) =
    _ • z p • dil p
  rw [jBoost_smul, boost_dil, add_sub_cancel_left]
  change (zGrad 3 p ⬝ᵥ space (boost p i)) • _ = _
  rw [dz_boost, mul_comm, mul_smul]

theorem jBracket_rot_dil (i : Fin 3) : jBracket p (.rot i) .dil = 0 := by
  change z p • jDil p (rot p _ _) + (zGrad 3 p ⬝ᵥ space (rot p _ _)) • _ -
      jRot p (i + 1) (i + 2) (z p • dil p) = 0
  rw [jRot_smul, rot_dil, dz_rot, zero_smul, add_zero, sub_self]

theorem jBracket_closed
    (P : (ESU → V 4) → Prop)
    (hZ : ∀ a, P (Z a))
    (hD : ∀ i : Fin 3, P fun p => (-sin p.1 * x p i) • Z .dil p)
    (hsub : ∀ {f g}, P f → P g → P fun p => f p - g p)
    (hsm : ∀ (r : ℝ) {f}, P f → P fun p => r • f p)
    (a b : ZIdx) :
    P fun p => jBracket p a b := by
  have zero : P (fun _ => 0) := by simpa only [zero_smul] using hsm 0 (hZ .dil)
  have neg {f} (h : P f) : P fun p => -f p := by
    simpa only [neg_one_smul] using hsm (-1) h
  have rotP (i j : Fin 3) : P fun p => rot p i j := by
    have : i = j ∨ ∃ k, (i = k + 1 ∧ j = k + 2) ∨ (j = k + 1 ∧ i = k + 2) := by
      revert i j; decide
    rcases this with rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa only [rot_self]
    · exact hZ (.rot k)
    · rw [funext fun p => rot_swap p (k + 2) (k + 1)]
      exact neg (hZ (.rot k))
  have boos (i) : P fun p => boost p i := hZ (.boost i)
  have swap (a b) (h : P fun p => jBracket p b a) : P fun p => jBracket p a b := by
    simpa only [jBracket, neg_sub] using neg h
  have bd i : P fun p => jBracket p (.boost i) .dil := by
    rw [funext fun p => jBracket_boost_dil p i]
    exact hD i
  have rd i : P fun p => jBracket p (.rot i) .dil := by
    rw [funext fun p => jBracket_rot_dil p i]
    exact zero
  have rb (i k : Fin 3) : P fun p => jBracket p (.rot i) (.boost k) := by
    exact Eq.mpr (congrArg P (funext fun p => rot_boost p (i + 1) (i + 2) k))
      (hsub (hsm _ (boos _)) (hsm _ (boos _)))
  rcases a with (i | i) | ⟨⟩ <;> rcases b with (j | j) | ⟨⟩
  · exact Eq.mpr (congrArg P (funext fun p => boost_boost p i j)) (rotP i j)
  · exact swap _ _ (rb j i)
  · exact bd i
  · exact rb i j
  · exact Eq.mpr (congrArg P (funext fun p => rot_rot p (i + 1) (i + 2) (j + 1) (j + 2)))
      (hsub (hsub (hsm _ (rotP ..)) (hsm _ (rotP ..)))
        (hsub (hsm _ (rotP ..)) (hsm _ (rotP ..))))
  · exact rd i
  · exact swap _ _ (bd j)
  · exact swap _ _ (rd j)
  · simpa only [jBracket, sub_self]

theorem dot_vecT (s : ℝ) (v : V 3) (q : V 4) :
    q ⬝ᵥ vecT s v = q 0 * s + space q ⬝ᵥ v := by
  rw [dotProduct, Fin.sum_univ_succ, vecT_zero]
  simp only [vecT_succ]; rfl

/-- Empty incidence/conformal Killing relation. For the derivative along
time with unit spatial direction `n`, the derivative of the boost symbol
factors the signed cone (`τ = a` here). -/
theorem boost_conformal (i : Fin 3) (n : V 3) (hn : n ⬝ᵥ n = 1) (τ a : ℝ) :
    vecT (-τ) (a • n) ⬝ᵥ jBoost p i (vecT 1 n)
      = (a - τ) * (jBoost p i (vecT 1 n)) 0 := by
  simp only [jBoost, space_vecT, vecT_zero, dot_vecT, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, hn, smul_eq_mul, dotProduct_comm n (gx i p)]
  rarith

/-! ## Reflection -/

theorem grad_im (i : Fin 4) :
    zGrad i p = imQ (mulQ (Pi.single i 1) p.2⁻¹.1) := by
  rw [← grad_pack, imQ_packQ]

theorem grad_rotate (i : Fin 4) :
    S3.rotate p.2⁻¹ *ᵥ zGrad i p = imQ (mulQ p.2⁻¹.1 (Pi.single i 1)) := by
  rw [grad_im, ← S3.adj_im, S3.adj, mulQ_assoc, mulQ_assoc, S3.mulQ_inv_right,
    mulQ_one]

theorem grad_inversion (i : Fin 4) :
    zGrad i (ESU.inversion p) = imQ (mulQ (Pi.single i 1) p.2.1) := by
  rw [grad_im, ESU.inversion, inv_inv]

theorem grad_mirror (i : Fin 4) :
    zGrad i (ESU.mirror p) = -zGrad i (ESU.inversion p) := by
  have neg : (S3.mirror p.2)⁻¹.1 = -p.2.1 := by
    change conjQ (-p.2⁻¹.1) = _
    rw [conjQ_neg, ← S3.val_inv, inv_inv]
  rw [grad_im, ESU.mirror, neg, mulQ_neg, imQ_neg, grad_inversion]

theorem gx_inversion (i : Fin 3) :
    gx i (ESU.inversion p) = S3.rotate p.2⁻¹ *ᵥ gx i p := by
  have : reQ (Pi.single i.castSucc (1:ℝ)) = 0 := Pi.single_eq_of_ne
    (show (3:Fin 4) ≠ i.castSucc from (Fin.castSucc_ne_last i).symm) _
  rw [grad_rotate, grad_inversion, mulQ_im, S3.val_inv, conjQ, mulQ_im, this]
  simp only [imQ_packQ, reQ_packQ, zero_smul, zero_add, add_zero]
  rw [neg_cross3, cross3_swap]

theorem threeQ : Pi.single 3 1 = oneQ := by
  apply Qext
  · funext i
    change (Pi.single 3 1 : V 4) i.castSucc = _
    rw [Pi.single_eq_of_ne (show i.castSucc ≠ 3 from i.castSucc_ne_last),
      oneQ, imQ_packQ]; rfl
  · rfl

theorem wall_inversion :
    zGrad 3 (ESU.inversion p) = -(S3.rotate p.2⁻¹ *ᵥ zGrad 3 p) := by
  rw [grad_inversion, grad_rotate, threeQ, one_mulQ, mulQ_one, S3.val_inv, conjQ,
    imQ_packQ, neg_neg]

theorem spatialBlock_vecT (M : Mat 3 3) (a : ℝ) (v : V 3) :
    ESU.spatialBlock M *ᵥ vecT a v = vecT a (M *ᵥ v) := by
  funext i
  change (vecT (vecT 1 0) (fun i => vecT 0 (M i))) i ⬝ᵥ vecT a v = _
  rw [dot_vecT]
  cases i using Fin.cases
  · rw [vecT_zero, vecT_zero, space_vecT, one_mul, zero_dotProduct, add_zero, vecT_zero]
  · rw [vecT_succ, vecT_zero, space_vecT, zero_mul, zero_add, vecT_succ]
    rfl

theorem mirrorRot_vecT (a : ℝ) (v : V 3) :
    ESU.mirrorRot p *ᵥ vecT a v = vecT a (-(S3.rotate p.2⁻¹ *ᵥ v)) := by
  rw [ESU.mirrorRot, spatialBlock_vecT, neg_mulVec]

theorem xyz_inv : x (ESU.inversion p) = -x p := imQ_packQ ..

theorem xyz_mirror : x (ESU.mirror p) = x p := by
  change -x (ESU.inversion p) = _
  rw [xyz_inv, neg_neg]

theorem z_inv : z (ESU.inversion p) = z p := rfl

theorem z_mirror : z (ESU.mirror p) = -z p := rfl

theorem vecT_neg (a : ℝ) (v : V 3) : vecT (-a) (-v) = -vecT a v := by
  funext i; fin_cases i <;> rfl

theorem boost_inversion (i : Fin 3) :
    boost (ESU.inversion p) i = -(ESU.mirrorRot p *ᵥ boost p i) := by
  rw [boost, boost, mirrorRot_vecT, ← vecT_neg, neg_neg, xyz_inv, gx_inversion,
    Pi.neg_apply, mul_neg, mulVec_smul]
  rfl

theorem rot_inversion (i j : Fin 3) :
    rot (ESU.inversion p) i j = ESU.mirrorRot p *ᵥ rot p i j := by
  rw [rot, rot, mirrorRot_vecT, xyz_inv, mulVec_sub, neg_sub]
  simp only [mulVec_smul, gx_inversion, Pi.neg_apply, neg_smul]
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

theorem dil_inversion : dil (ESU.inversion p) = ESU.mirrorRot p *ᵥ dil p := by
  rw [dil, dil, mirrorRot_vecT, wall_inversion, smul_neg, mulVec_smul, z_inv]
  rfl

theorem boost_mirror (i : Fin 3) :
    boost (ESU.mirror p) i = ESU.mirrorRot p *ᵥ boost p i := by
  rw [boost, boost, mirrorRot_vecT, xyz_mirror, grad_mirror, gx_inversion, smul_neg,
    mulVec_smul]
  rfl

theorem rot_mirror (i j : Fin 3) :
    rot (ESU.mirror p) i j = ESU.mirrorRot p *ᵥ rot p i j := by
  rw [rot, rot, mirrorRot_vecT, xyz_mirror, mulVec_sub, neg_sub]
  simp only [mulVec_smul, grad_mirror, gx_inversion, smul_neg]
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

theorem dil_mirror :
    dil (ESU.mirror p) = -(ESU.mirrorRot p *ᵥ dil p) := by
  rw [dil, dil, mirrorRot_vecT, z_mirror, grad_mirror, wall_inversion, neg_neg,
    mul_neg, ← vecT_neg, neg_neg, mulVec_smul]
  rfl

/-! ## The radial ideal

Consider incidence with the marks, along the empty null flow, in a
direction `n` in cylinder-frame components. By a quaternion identity,
the triple of boost symbols `beta` on the characteristic (normalized to
time frequency one) is minus the imaginary part of the empty ray's foot
point at a mark time `t≡0 mod 2π`.

Along the zero set we're on one of the two aligned sheets of the cone,
with the corresponding conormal. All angular constraints (= symbols
of the generators) vanish there too.
-/

def beta (n : V 3) : V 3 :=
  fun i => vecT (-1) n ⬝ᵥ boost p i

def polar (t : ℝ) (n : V 3) : V 4 := packQ (sin t • n) (cos t)

def foot (n : V 3) : V 4 := mulQ (polar (-p.1) n) p.2.1

def corner (n : V 3) := reQ (foot p n)

theorem beta_eq (n : V 3) : beta p n = -imQ (foot p n) := by
  have split : polar (-p.1) n = cos p.1 • oneQ + (-sin p.1) • packQ n 0 := by
    rw [polar, cos_neg, sin_neg, oneQ, ← packQ_smul, ← packQ_smul,
      ← packQ_add, smul_zero, zero_add, mul_one, mul_zero, add_zero]
  funext i
  rw [beta, boost, dot_vecT, space_vecT, vecT_zero, dotProduct_smul,
    dotProduct_comm, grad_basisAt, foot, split, add_mulQ, smul_mulQ, smul_mulQ, one_mulQ]
  change _ = -(cos p.1 * x p i + -sin p.1 * S3.basisAt p.2 n _)
  rw [smul_eq_mul]
  rarith

variable {p}
variable {n : V 3}

/-- Quaternion product law on a great circle with a specified axis. -/
theorem mulQ_polar (hn : rad n = 1) (t s : ℝ) :
    mulQ (polar t n) (polar s n) = polar (t + s) n := by
  simp only [polar, mulQ, imQ_packQ, reQ_packQ, smul_cross3, cross3_smul, cross3_self,
    smul_zero, add_zero, smul_dotProduct, dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul,
    mul_one, sin_add, cos_add]
  rw [smul_smul, smul_smul, ← add_smul, mul_comm (cos s), add_comm,
    mul_comm (sin s) (sin t)]

theorem polar_zero (n : V 3) : polar 0 n = oneQ := by
  rw [polar, sin_zero, cos_zero, zero_smul]
  rfl

theorem rad_polar (hn : rad n = 1) (t : ℝ) : rad (polar t n) = 1 :=
  rad_eq_one.mpr (S3.polar t ⟨n, rad_eq_one.mp hn⟩).2

theorem foot_eq (p : ESU) (n : V 3) : foot p n = packQ (-(beta p n)) (corner p n) := by
  rw [beta_eq, corner, neg_neg, packQ_imQ_reQ]

theorem corner_eq (hn : rad n = 1) (p : ESU) :
    rad (beta p n) ^ 2 + corner p n ^ 2 = 1 := by
  have h : foot p n ⬝ᵥ foot p n = 1 := by
    rw [foot, dot_mulQ, p.2.2, mul_one, rad_eq_one.mp (rad_polar hn _)]
  rw [foot_eq, dot_packQ, neg_dotProduct, dotProduct_neg, neg_neg] at h
  rwa [rad_sq, sq]

theorem restore (hn : rad n = 1) (p : ESU) :
    mulQ (polar p.1 n) (packQ (-(beta p n)) (corner p n)) = p.2.1 := by
  rw [← foot_eq, foot, ← mulQ_assoc, mulQ_polar hn, add_neg_cancel, polar_zero, one_mulQ]

theorem mulQ_real (q : V 4) (a : ℝ) :
    mulQ q (packQ 0 a) = a • q := by
  have : packQ 0 a = a • oneQ := by
    rw [oneQ, ← packQ_smul, mul_one, smul_zero]
  rw [this, mulQ_smul, mulQ_one]

theorem beta_zero (hn : rad n = 1) (p : ESU) :
    beta p n = 0 ↔ ∃ c : ℝ, p.2.1 = c • polar p.1 n := by
  constructor
  · intro h
    have r := restore hn p
    rw [h, neg_zero, mulQ_real] at r
    exact ⟨_, r.symm⟩
  · rintro ⟨c, h⟩
    rw [beta_eq, foot, h, mulQ_smul, mulQ_polar hn, neg_add_cancel,
      polar_zero, imQ_smul, oneQ, imQ_packQ, smul_zero, neg_zero]

theorem basisAt_polar {c : ℝ} (hn : rad n = 1) (hp : p.2.1 = (c : ℝ) • polar p.1 n) :
    S3.basisAt p.2 n = (c : ℝ) • packQ (cos p.1 • n) (-sin p.1) := by
  rw [S3.basisAt, hp, mulQ_smul]
  simp only [polar, mulQ, imQ_packQ, reQ_packQ, cross3_smul, cross3_self, zero_smul,
    smul_zero, add_zero, zero_add, dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul,
    mul_one, zero_mul, zero_sub]

theorem rot_dot_zero (hn : rad n = 1) (hb : beta p n = 0) (i j : Fin 3) :
    vecT (-1) n ⬝ᵥ rot p i j = 0 := by
  obtain ⟨c, hp⟩ := (beta_zero hn p).mp hb
  rw [rot, dot_vecT, space_vecT, dotProduct_comm, sub_dotProduct,
    smul_dotProduct, smul_dotProduct, grad_basisAt, grad_basisAt, basisAt_polar hn hp]
  simp only [smul_eq_mul, Pi.smul_apply, packQ_castSucc, x, S3.xyz, hp, imQ_smul, polar,
    imQ_packQ]
  rarith

theorem dil_dot_zero (hn : rad n = 1) (hb : beta p n = 0) :
    vecT (-1) n ⬝ᵥ dil p = 0 := by
  obtain ⟨c, hp⟩ := (beta_zero hn p).mp hb
  rw [dil, dot_vecT, vecT_zero, space_vecT, dotProduct_smul, dotProduct_comm,
    grad_basisAt, basisAt_polar hn hp, z, S3.z, hp, reQ_smul, polar, reQ_packQ]
  change _ + (-cos p.1 * (c * -sin p.1)) = 0
  rarith

theorem Z_dot_zero (hn : rad n = 1) (hb : beta p n = 0) (k : ZIdx) :
    vecT (-1) n ⬝ᵥ Z k p = 0 := by
  rcases k with (i | i) | ⟨⟩
  · exact congrFun hb i
  · exact rot_dot_zero hn hb _ _
  · change _ ⬝ᵥ z p • dil p = 0
    rw [dotProduct_smul, dil_dot_zero hn hb, smul_zero]

/-! ## Homotopy to the radial locus

Given `p` near the radial locus for a direction `n`, we construct a function
of a parameter `b` near the line segment from zero to `beta`. At those endpoints
it gives the original point and a radial point respectively.
The homotopy preserves the wall and both sides.

We give an ambient formula; normalize `slideSpace` to land on the sphere.
-/

def slideTime (p : ESU) (n b : V 3) :=
  p.1 - arctan ((n ⬝ᵥ b) / corner p n)

def perp (n b : V 3) :=
  b - (n ⬝ᵥ b) • n

def slideSpace (p : ESU) (n b : V 3) :=
  p.2.1 + mulQ (polar p.1 n) (packQ (perp n b) 0)

theorem slideTime_zero (p : ESU) (n : V 3) :
    slideTime p n 0 = p.1 := by simp [slideTime]

theorem slideSpace_zero (p : ESU) (n : V 3) :
    slideSpace p n 0 = p.2.1 := by simp [slideSpace, perp, mulQ_real]

theorem slideSpace_wall (p : ESU) (hn : rad n = 1) (b : V 3) :
    reQ (slideSpace p n b) = z p := by
  have : n ⬝ᵥ perp n b = 0 := by
    rw [perp, dotProduct_sub, dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul, mul_one,
      sub_self]
  rw [slideSpace, polar, reQ_add, mulQ_re, reQ_packQ, reQ_packQ, imQ_packQ, imQ_packQ,
    smul_dotProduct, this, smul_zero, mul_zero, sub_zero, add_zero]
  rfl

theorem slideSpace_eq (p : ESU) (hn : rad n = 1) (b : V 3) :
    slideSpace p n b =
      mulQ (polar p.1 n) (packQ (-beta p n + perp n b) (corner p n)) := by
  unfold slideSpace
  rw [← restore hn p, ← mulQ_add, ← packQ_add, add_zero]

theorem slideSpace_rad (p : ESU) (hn : rad n = 1) (b : V 3) :
    |corner p n| ≤ rad (slideSpace p n b) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (rad_nonneg _), sq_abs, rad_sq, slideSpace_eq p hn,
    dot_mulQ, rad_eq_one.mp (rad_polar hn _), one_mul, dot_packQ, ← rad_sq, ← sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem slideSpace_beta (hn : rad n = 1) (hc : corner p n ≠ 0) :
    ∃ a : ℝ, slideSpace p n (beta p n) = a • polar (slideTime p n (beta p n)) n := by
  let t := arctan ((n ⬝ᵥ beta p n) / corner p n)
  have ht : cos t ≠ 0 := (cos_arctan_pos _).ne'
  have x := tan_arctan ((n ⬝ᵥ beta p n) / corner p n)
  rw [tan_eq_sin_div_cos, div_eq_div_iff ht hc] at x
  have e : corner p n / cos t * (-sin t) = -(n ⬝ᵥ beta p n) := by
    apply mul_right_cancel₀ ht
    rarith [x, div_mul_cancel₀ (corner p n) ht * sin t]
  have ep : (corner p n / cos t) • polar (-t) n =
      packQ (-beta p n + perp n (beta p n)) (corner p n) := by
    rw [polar, ← packQ_smul, sin_neg, cos_neg, smul_smul, e, perp, neg_smul,
      div_mul_cancel₀ _ ht]
    congr 1; abel
  refine ⟨corner p n / cos t, ?_⟩
  rw [slideSpace_eq p hn, ← ep, mulQ_smul, mulQ_polar hn, ← sub_eq_add_neg]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
