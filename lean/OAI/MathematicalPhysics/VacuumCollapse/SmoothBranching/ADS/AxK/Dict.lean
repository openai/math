module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Axial dictionary over the zoom field

Many identities over K follow directly by transfer, using that the maps
in question work well on representatives. Strict inequalities such as
membership in the polar patch need care; we use some intrinsic inverse
trigonometry over K.

We also verify widths of regularity and some differentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.Dict

set_option autoImplicit false

noncomputable section

section
open scoped ZoomCalc.ZRead

open ZoomCalc Ultra Cal
open ZoomCalc.K (sin cos)
open scoped Matrix

/-! ### Transfer rules -/

section
variable {A R : Type} [Reps A R]
variable {a b c d : A} {x y z w : Hy R}

lemma rv3 (h : Reads a x) (g : Reads b y) (f : Reads c z) :
    Reads (vec3 a b c) (vec3 x y z) := by
  intro i
  fin_cases i
  exact h
  exact g
  exact f

lemma rv4 (h : Reads a x) (g : Reads b y) (f : Reads c z) (e : Reads d w) :
    Reads (vec4 a b c d) (vec4 x y z w) := by
  intro i
  fin_cases i
  exact h
  exact g
  exact f
  exact e
end

attribute [local zread] rv3 rv4 Reads.ktx Reads.ksp Reads.arctan

section

variable [Zoom]

@[local zread]
lemma rows {a b c d : KV 4} {x y z w : Hy (V 4)}
    (h : Reads a x) (g : Reads b y) (f : Reads c z) (e : Reads d w) :
    Reads (rows4 a b c d) (rows4 x y z w) := rv4 h g f e

variable {p : KV 4} {a b : K} {x : Hy (V 4)} {u v : Hy ℝ}

@[local zread] lemma reads_dt : Reads dt Ax.dt := by
  unfold dt Ax.dt
  zread

@[local zread] lemma rsrad (h : Reads p x) : Reads (srad p) (Ax.srad x) := by
  unfold srad Ax.srad rad
  zread [h]

@[local zread] lemma rdr (h : Reads p x) (hn : srad p ≠ 0) :
    Reads (dr p) (Ax.dr x) := by
  unfold dr Ax.dr
  zread [h]
  exact hn

@[local zread] lemma raxis (hp : Reads p x) :
    Reads (axis p) (Ax.axis x) := by
  unfold axis Ax.axis
  zread [hp]

@[local zread] lemma rcylrad (hp : Reads p x) :
    Reads (cylrad p) (Ax.cylrad x) := by
  unfold cylrad Ax.cylrad
  zread [hp]

@[local zread] lemma rrev (hp : Reads p x) :
    Reads (rev p) (Ax.rev x) := by
  unfold rev Ax.rev
  zread [hp]

@[local zread] lemma reads_revM :
    Reads revM Ax.revM := by
  unfold revM Ax.revM
  zread

@[local zread] lemma rrot (ha : Reads a u) (hp : Reads p x) :
    Reads (rot a p) (Ax.rot u x) := by
  unfold rot Ax.rot
  zread [ha, hp]

@[local zread] lemma rrotM (ha : Reads a u) :
    Reads (rotM a) (Ax.rotM u) := by
  unfold rotM Ax.rotM
  zread [ha]

@[local zread] lemma runit (ha : Reads a u) (hb : Reads b v) :
    Reads (unit a b) (Ax.unit u v) := by
  unfold unit Ax.unit
  zread [ha, hb]

@[local zread] lemma rshiftZ (ha : Reads a u) (hp : Reads p x) :
    Reads (shiftZ a p) (Ax.shiftZ u x) := by
  unfold shiftZ Ax.shiftZ
  zread [ha, hp]

@[local zread] lemma rshiftT (ha : Reads a u) (hp : Reads p x) :
    Reads (shiftT a p) (Ax.shiftT u x) := by
  unfold shiftT Ax.shiftT
  zread [ha, hp]

@[local zread] lemma rpolar (hp : Reads p x) :
    Reads (polar p) (Ax.polar x) := by
  unfold polar Ax.polar
  zread [hp]

@[local zread] lemma rpolarRev (hp : Reads p x) :
    Reads (polarRev p) (Ax.polarRev x) := by
  unfold polarRev Ax.polarRev
  zread [hp]

@[local zread] lemma rpolarJac (hp : Reads p x) :
    Reads (polarJac p) (Ax.polarJac x) := by
  dsimp only [polarJac, Ax.polarJac]
  zread [hp]

@[local zread] lemma rlatitude (hp : Reads p x) (hn : cylrad p ≠ 0) :
    Reads (latitude p) (Ax.latitude x) := by
  unfold latitude Ax.latitude
  zread [hp]
  exact hn

@[local zread] lemma rlongitude (ha : Reads a u) (hp : Reads p x)
    (hn : rot (-a) p 1 ≠ 0) :
    Reads (longitude a p) (Ax.longitude u x) := by
  unfold longitude Ax.longitude
  zread [ha, hp]
  exact hn

@[local zread] lemma rpolarInv (ha : Reads a u) (hp : Reads p x)
    (hn : rot (-a) p 1 ≠ 0) (hc : cylrad p ≠ 0) :
    Reads (polarInv a p) (Ax.polarInv u x) := by
  unfold polarInv Ax.polarInv
  zread [ha, hp] <;> assumption

@[local zread] lemma rone : Reads (1 : KMat 4 4) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  split <;> zread

@[local zread] lemma rdet {M : KMat 4 4} {N : Hy (Mat 4 4)} (h : Reads M N) :
    Reads M.det N.det := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  zread [h]

/-! ### Algebraic and periodic identities -/

/-- Transfer a universal equation to the zoom field via the reading rules. -/
local macro "via " f:ident xs:(ppSpace ident)* : tactic => do
  let args ← xs.mapM fun x => `(rep $x)
  let hints ← xs.mapM fun x => `(Reads.rep $x)
  `(tactic| refine Reads.eq ?_ ?_ (Ev.of_forall ($f $args*)) <;> zread [$hints,*])

lemma dt_eq : dt = Pi.single 0 1 := by
  apply ext4 <;> rfl

lemma dt_dotProduct (p : KV 4) : dt ⬝ᵥ p = p 0 := by
  via Ax.dt_dotProduct p

lemma dt_zero : dt 0 = 1 := rfl

lemma shiftT_eq_add_smul (t : K) (p : KV 4) : shiftT t p = p + t • dt := by
  via Ax.shiftT_eq_add_smul t p

lemma ksp_shiftT (t : K) (p : KV 4) : ksp (shiftT t p) = ksp p := by
  via Ax.sp_shiftT t p

lemma srad_shiftT (t : K) (p : KV 4) : srad (shiftT t p) = srad p := by
  via Ax.srad_shiftT t p

lemma shiftT_add (s : K) (t : K) (p : KV 4) :
    shiftT (s + t) p = shiftT s (shiftT t p) := by
  via Ax.shiftT_add s t p

lemma shiftT_zero (p : KV 4) : shiftT 0 p = p := by
  via Ax.shiftT_zero p

lemma shiftZ_add (z : K) (w : K) (q : KV 4) :
    shiftZ (z + w) q = shiftZ z (shiftZ w q) := by
  via Ax.shiftZ_add z w q

lemma shiftZ_zero (q : KV 4) : shiftZ 0 q = q := by
  via Ax.shiftZ_zero q

lemma rev_rev (p : KV 4) : rev (rev p) = p := by
  via Ax.rev_rev p

lemma rot_zero (p : KV 4) : rot 0 p = p := by
  via Ax.rot_zero p

lemma rot_add (z : K) (w : K) (p : KV 4) : rot (z + w) p = rot z (rot w p) := by
  via Ax.rot_add z w p

lemma rot_neg_rot (z : K) (p : KV 4) : rot (-z) (rot z p) = p := by
  via Ax.rot_neg_rot z p

lemma rot_rot_neg (z : K) (p : KV 4) : rot z (rot (-z) p) = p := by
  via Ax.rot_rot_neg z p

lemma rot_injective (z : K) : Function.Injective (rot z) :=
  Function.LeftInverse.injective (rot_neg_rot z)

lemma rev_rot (z : K) (p : KV 4) : rev (rot z p) = rot (-z) (rev p) := by
  via Ax.rev_rot z p

lemma rev_shiftT (t : K) (p : KV 4) : rev (shiftT t p) = shiftT (-t) (rev p) := by
  via Ax.rev_shiftT t p

lemma rot_shiftT (z : K) (t : K) (p : KV 4) : rot z (shiftT t p) = shiftT t (rot z p) := by
  via Ax.rot_shiftT z t p

lemma rotM_mulVec (z : K) (p : KV 4) : rotM z *ᵥ p = rot z p := by
  via Ax.rotM_mulVec z p

lemma revM_mulVec (p : KV 4) : revM *ᵥ p = rev p := by
  via Ax.revM_mulVec p

lemma rotM_add (z : K) (w : K) : rotM (z + w) = rotM z * rotM w := by
  via Ax.rotM_add z w

lemma rotM_zero : rotM 0 = 1 := by
  via Ax.rotM_zero

lemma revM_mul_self : revM * revM = 1 := by
  via Ax.revM_mul_self

lemma transpose_rotM (z : K) : (rotM z)ᵀ = rotM (-z) := by
  via Ax.transpose_rotM z

lemma transpose_revM : revMᵀ = revM := by
  via Ax.transpose_revM

lemma srad_nonneg (p : KV 4) : 0 ≤ srad p := K.sqrt_nonneg _

lemma cylrad_nonneg (p : KV 4) : 0 ≤ cylrad p := K.sqrt_nonneg _

lemma srad_sq (p : KV 4) : srad p ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  via Ax.srad_sq p

lemma cylrad_sq (p : KV 4) : cylrad p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
  via Ax.cylrad_sq p

lemma srad_sq' (p : KV 4) : srad p ^ 2 = cylrad p ^ 2 + p 3 ^ 2 := by
  via Ax.srad_sq' p

lemma cylrad_le (p : KV 4) : cylrad p ≤ srad p := by
  refine Reads.le ?_ ?_ (Ev.of_forall (Ax.cylrad_le (rep p))) <;> zread [Reads.rep p]

lemma cylrad_shiftT (t : K) (p : KV 4) : cylrad (shiftT t p) = cylrad p := by
  via Ax.cylrad_shiftT t p

lemma cylrad_rev (p : KV 4) : cylrad (rev p) = cylrad p := by
  via Ax.cylrad_rev p

lemma srad_rev (p : KV 4) : srad (rev p) = srad p := by
  via Ax.srad_rev p

lemma cylrad_rot (z : K) (p : KV 4) : cylrad (rot z p) = cylrad p := by
  via Ax.cylrad_rot z p

lemma srad_rot (z : K) (p : KV 4) : srad (rot z p) = srad p := by
  via Ax.srad_rot z p

lemma polar_eq (q : KV 4) : polar q =
    vec4 (q 0)
      (q 2 * (cos (q 3) * cos (q 1)))
      (q 2 * (cos (q 3) * sin (q 1)))
      (q 2 * sin (q 3)) := by
  via Ax.polar_eq q

lemma polar_zero (q : KV 4) : polar q 0 = q 0 := by
  via Ax.polar_zero q

lemma polar_shiftT (t : K) (q : KV 4) : polar (shiftT t q) = shiftT t (polar q) := by
  via Ax.polar_shiftT t q

lemma polar_shiftZ (z : K) (q : KV 4) : polar (shiftZ z q) = rot z (polar q) := by
  via Ax.polar_shiftZ z q

lemma polar_polarRev (q : KV 4) : polar (polarRev q) = rev (polar q) := by
  via Ax.polar_polarRev q

omit [Zoom] in
lemma real_unit_sq (z y : ℝ) : Ax.unit z y ⬝ᵥ Ax.unit z y = 1 := by
  rw [← rad_sq, Ax.rad_unit, one_pow]

lemma dot_unit (z : K) (y : K) : unit z y ⬝ᵥ unit z y = 1 := by
  via real_unit_sq z y

lemma polar_shiftZ_period (q : KV 4) {k : K} (hk : IntK k) :
    polar (shiftZ (k * (2 * K.pi)) q) = polar q := by
  obtain ⟨z,hz⟩ := hk
  refine Reads.eq ?_ ?_ (Ev.of_forall (Ax.polar_shiftZ_period (rep q) z)) <;>
    zread [Reads.rep q, hz]

lemma polarDom_shiftT (t : K) {q : KV 4} : shiftT t q ∈ polarDom ↔ q ∈ polarDom := Iff.rfl

lemma polarDom_shiftZ (z : K) {q : KV 4} : shiftZ z q ∈ polarDom ↔ q ∈ polarDom := Iff.rfl

lemma polarDom_polarRev {q : KV 4} : polarRev q ∈ polarDom ↔ q ∈ polarDom := by
  simp [polarDom, polarRev]

lemma rdom {q : KV 4} (h : q ∈ polarDom) : Ev (rep q ∈ Ax.polarDom) := by
  have h₁ := ((Reads.rep q).apply 2).ev_pos h.1
  have h₂ := ((Reads.rep q).apply 3).abs.ev_lt (.div .pi_const (.ofNat 2) two_ne_zero) h.2
  filter_upwards [h₁,h₂] with _ hr hy using ⟨hr,hy⟩

lemma srad_polar {q : KV 4} (h : q ∈ polarDom) : srad (polar q) = q 2 := by
  apply (rsrad (rpolar (Reads.rep q))).eq ((Reads.rep q).apply 2)
  filter_upwards [rdom h] with _ hi using Ax.srad_polar hi

lemma cos_pos {q : KV 4} (h : q ∈ polarDom) : 0 < cos (q 3) :=
  K.cos_pos_of_abs_lt_pi_div_two h.2

lemma cylrad_polar {q : KV 4} (h : q ∈ polarDom) :
    cylrad (polar q) = q 2 * cos (q 3) := by
  have r := Reads.rep q
  apply (rcylrad (rpolar r)).eq ((r.apply 2).mul (r.apply 3).cos)
  filter_upwards [rdom h] with _ hi using Ax.cylrad_polar hi

lemma cylrad_polar_pos {q : KV 4} (h : q ∈ polarDom) : 0 < cylrad (polar q) := by
  rw [cylrad_polar h]
  exact mul_pos h.1 (cos_pos h)

lemma latitude_polar {q : KV 4} (h : q ∈ polarDom) : latitude (polar q) = q 3 := by
  rw [latitude, cylrad_polar h, polar_eq, vec4_3, mul_div_mul_left _ _ h.1.ne']
  exact K.arctan_tan h.2

lemma polar_eq_polar_iff {p : KV 4} {q : KV 4} (h : q ∈ polarDom) (h' : p ∈ polarDom) :
    polar q = polar p ↔ ∃ k : K, IntK k ∧ p = shiftZ (k * (2 * K.pi)) q := by
  refine ⟨fun e => ?_, ?_⟩
  · have ht : p 0 = q 0 := by rw [← polar_zero p, ← e, polar_zero]
    have hr : p 2 = q 2 := by rw [← srad_polar h', ← e, srad_polar h]
    have hy : p 3 = q 3 := by rw [← latitude_polar h', ← e, latitude_polar h]
    rw [polar_eq, polar_eq, hr, hy] at e
    have hc : cos (p 1) = cos (q 1) :=
      mul_left_cancel₀ (cos_pos h).ne' (mul_left_cancel₀ h.1.ne' (congrFun e.symm 1))
    have hs : sin (p 1) = sin (q 1) :=
      mul_left_cancel₀ (cos_pos h).ne' (mul_left_cancel₀ h.1.ne' (congrFun e.symm 2))
    have hn : 2 * K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_ne_zero
    refine ⟨p 1 / (2 * K.pi) - q 1 / (2 * K.pi), KC.wave_eq_wave_iff.mp ?_, ?_⟩
    · rw [KC.wave, KC.wave, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn,
        KC.phase, KC.phase, hc, hs]
    · refine ext4 ht ?_ hr hy
      rw [shiftZ, vec4_1, sub_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn,
        add_sub_cancel]
  · rintro ⟨k,hk,rfl⟩
    rw [polar_shiftZ_period _ hk]

lemma polar_maps {z : K} {q : KV 4} (h : q ∈ polarPatch z) : polar q ∈ polarTarget z := by
  change 0 < rot (-z) (polar q) 1
  rw [← polar_shiftZ, polar_eq, vec4_1, shiftZ, vec4_2, vec4_3, vec4_1, ← sub_eq_add_neg]
  exact mul_pos h.1.1 (mul_pos (cos_pos h.1) (K.cos_pos_of_abs_lt_pi_div_two h.2))

lemma longitude_polar {z : K} {q : KV 4} (h : q ∈ polarPatch z) :
    longitude z (polar q) = q 1 := by
  rw [longitude, ← polar_shiftZ, polar_eq, vec4_2, vec4_1]
  simp only [shiftZ, vec4_1, vec4_2, vec4_3, ← sub_eq_add_neg]
  rw [mul_div_mul_left _ _ h.1.1.ne', mul_div_mul_left _ _ (cos_pos h.1).ne',
    K.arctan_tan h.2, add_sub_cancel]

lemma polarInv_polar {z : K} {q : KV 4} (h : q ∈ polarPatch z) : polarInv z (polar q) = q := by
  exact ext4 (polar_zero q) (longitude_polar h) (srad_polar h.1) (latitude_polar h.1)

lemma abs_le_cylrad (p : KV 4) : |p 1| ≤ cylrad p := by
  apply le_of_sq_le_sq _ (cylrad_nonneg p)
  rw [sq_abs, cylrad_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma cylrad_pos_of_target {z : K} {p : KV 4} (h : p ∈ polarTarget z) : 0 < cylrad p := by
  rw [← cylrad_rot (-z)]
  exact lt_of_lt_of_le h ((le_abs_self _).trans (abs_le_cylrad _))

lemma srad_pos_of_target {z : K} {p : KV 4} (h : p ∈ polarTarget z) : 0 < srad p := (cylrad_pos_of_target h).trans_le (cylrad_le p)

lemma polarInv_maps {z : K} {p : KV 4} (h : p ∈ polarTarget z) : polarInv z p ∈ polarPatch z := by
  refine ⟨⟨srad_pos_of_target h, K.abs_arctan_lt _⟩, ?_⟩
  rw [polarInv, vec4_1, longitude, add_sub_cancel_left]
  exact K.abs_arctan_lt _

lemma polar_polarInv {z : K} {p : KV 4} (h : p ∈ polarTarget z) : polar (polarInv z p) = p := by
  have hn : rot (-z) p 1 ≠ 0 := ne_of_gt h
  have u := Reads.rep z
  have v := Reads.rep p
  refine (rpolar (rpolarInv u v hn (cylrad_pos_of_target h).ne')).eq v ?_
  filter_upwards [((rrot u.neg v).apply 1).ev_pos h] with _ hi
  exact Ax.polar_polarInv hi

lemma exists_target {p : KV 4} (h : 0 < cylrad p) :
    ∃ z ∈ ({0, K.pi/2, K.pi, - (K.pi/2)} : Set K), p ∈ polarTarget z := by
  rcases lt_trichotomy 0 (p 1) with hp | hp | hp
  · exact ⟨0, by simp, by simpa [polarTarget, rot] using hp⟩
  · rcases lt_trichotomy 0 (p 2) with hq | hq | hq
    · exact ⟨K.pi/2, by simp, by simpa [polarTarget, rot] using hq⟩
    · simp [cylrad, ← hp, ← hq] at h
    · exact ⟨-(K.pi/2), by simp, by simpa [polarTarget, rot] using hq⟩
  · exact ⟨K.pi, by simp, by simpa [polarTarget, rot] using hp⟩

lemma exists_polar {p : KV 4} (h : 0 < cylrad p) : ∃ q ∈ polarDom, polar q = p := by
  obtain ⟨z,_,hz⟩ := exists_target h
  exact ⟨_, (polarInv_maps hz).1, polar_polarInv hz⟩

lemma parity_eq (x : KV 4) :
    parity x = vec4 (x 0) (-x 1) (-x 2) (-x 3) := by
  apply ext4 <;> rfl

lemma parity_parity (x : KV 4) : parity (parity x) = x := by
  simp [parity]

lemma parity_rot (z : K) (x : KV 4) :
    parity (rot z x) = rot z (parity x) := by
  apply ext4 <;>
    simp only [parity_eq, rot, vec4_0, vec4_1, vec4_2, vec4_3, mul_neg,
      neg_add, sub_eq_add_neg, neg_neg]

lemma parity_shiftT (t : K) (x : KV 4) :
    parity (shiftT t x) = shiftT t (parity x) := by
  simp [shiftT, parity]

lemma parityM_mulVec (x : KV 4) : parityM *ᵥ x = parity x := by
  rw [parityM, Matrix.neg_mulVec, ← ktx_ksp x, keta_mulVec_ktx, parity,
    ksp_ktx, ktx_zero, ← ktx_neg, neg_neg]

lemma transpose_parityM : parityMᵀ = parityM := by simp [parityM]

lemma parityM_mul_self : parityM * parityM = 1 := by simp [parityM]

lemma srad_parity (x : KV 4) : srad (parity x) = srad x := by
  simp [srad, parity]

lemma det_rotM (z : K) : (rotM z).det = 1 := by
  via Ax.det_rotM z

lemma det_revM : revM.det = -1 := by
  via Ax.det_revM

lemma det_parityM : parityM.det = -1 := by
  rw [parityM, Matrix.det_neg, keta, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

lemma det_polarJac (q : KV 4) :
    (polarJac q).det = -(q 2 ^ 2 * cos (q 3)) := by
  via Ax.det_polarJac q

lemma rad_dot (x : KV 4) : srad x ^ 2 = ksp x ⬝ᵥ ksp x := by
  refine Reads.eq ?_ ?_ (Ev.of_forall (show Ax.srad (rep x) ^ 2 = _ from rad_sq _)) <;>
    zread [Reads.rep x]

lemma dr_dot_self {x : KV 4} : 0 < srad x → dr x ⬝ᵥ dr x = 1 := by
  intro h
  rw [dr, ktx_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← rad_dot, ← mul_assoc, ← sq (srad x)⁻¹, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h.ne'),
    zero_mul, zero_add]

lemma dr_eq (x : KV 4) :
    dr x = vec4 0 ((srad x)⁻¹ * x 1) ((srad x)⁻¹ * x 2) ((srad x)⁻¹ * x 3) := by
  apply ext4 <;> rfl

lemma dr_shiftT (t : K) (x : KV 4) :
    dr (shiftT t x) = dr x := by rw [dr, dr, srad_shiftT, ksp_shiftT]

lemma dr_rot (z : K) (x : KV 4) :
    dr (rot z x) = rot z (dr x) := by
  rw [dr_eq, srad_rot, dr_eq]
  apply ext4 <;> simp only [rot, vec4_0, vec4_1, vec4_2, vec4_3] <;> ring

lemma dr_rev (x : KV 4) : dr (rev x) = rev (dr x) := by
  rw [dr_eq, srad_rev, dr_eq]
  apply ext4 <;> simp [rev]

lemma dr_parity (x : KV 4) : dr (parity x) = parity (dr x) := by
  rw [dr_eq, srad_parity, dr_eq]
  apply ext4 <;> simp [parity_eq]

/-! ### Price estimates -/

omit [Zoom] in
lemma price_vec4 {A : Type} [Prices A] {a b c d : A} {p : ℝ}
    (ha : Price p a) (hb : Price p b) (hc : Price p c) (hd : Price p d) :
    Price p (vec4 a b c d) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

lemma price_rotM (z : K) : Price 0 (rotM z) :=
  price_vec4 (price_vec4 .one .zero .zero .zero)
    (price_vec4 .zero (Price.cos z) (Price.sin z).neg .zero)
    (price_vec4 .zero (Price.sin z) (Price.cos z) .zero)
    (price_vec4 .zero .zero .zero .one)

lemma price_dt : Price 0 dt := price_vec4 .one .zero .zero .zero

lemma price_revM : Price 0 revM := by
  have h : Price 0 (vec4 (-1 : K) 1 (-1) (-1)) :=
    price_vec4 (.neg .one) .one (.neg .one) (.neg .one)
  intro i j
  by_cases he : i = j
  · subst j
    rw [revM, Matrix.diagonal_apply_eq]
    exact h.apply i
  · rw [revM, Matrix.diagonal_apply_ne _ he]
    exact .zero

lemma price_parityM : Price 0 parityM := by
  apply Price.neg
  intro i j
  rw [keta, Matrix.diagonal_apply]
  split
  · split
    · exact .neg .one
    · exact .one
  · exact .zero

lemma price_rot (z : K) {x : KV 4} {p : ℝ} :
    Price p x → Price p (rot z x) := by
  intro h
  simpa only [rotM_mulVec, zero_add] using (price_rotM z).mulVec h

lemma abs_le_of_dot {n : ℕ} {x : KV n} {r : K} (hn : 0 ≤ r)
    (he : x ⬝ᵥ x = r^2) (i : Fin n) : |x i| ≤ r := by
  refine le_of_sq_le_sq ?_ hn
  rw [sq_abs, ← he, sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma price_dr (x : KV 4) : Price 0 (dr x) := by
  rcases (srad_nonneg x).eq_or_lt with h|h
  · simp [dr, ← h]
  intro i
  apply Price.one.of_abs_le
  rw [abs_one]
  exact abs_le_of_dot zero_le_one ((dr_dot_self h).trans (one_pow 2).symm) i

lemma price_srad_iff {x : KV 4} {p : ℝ} :
    Price p (srad x) ↔ Price p (ksp x) := by
  constructor
  · intro h i
    exact h.of_abs_le ((abs_le_of_dot (srad_nonneg x) (rad_dot x).symm i).trans (le_abs_self _))
  · intro h
    have g : Price (p+p) (ksp x ⬝ᵥ ksp x) :=
      Price.sum fun i _ => (h.apply i).mul (h.apply i)
    simpa only [add_self_div_two, srad] using g.sqrt

lemma price_srad_sub {x y : KV 4} {p : ℝ} :
    Price p (x - y) → Price p (srad x - srad y) := by
  intro h
  apply (price_srad_iff.mpr h.ksp).of_abs_le
  refine le_trans ?_ (le_abs_self _)
  refine ((rsrad (Reads.rep x)).sub (rsrad (Reads.rep y))).abs.le
    (rsrad ((Reads.rep x).sub (Reads.rep y))) (Ev.of_forall ?_)
  exact abs_rad_sub_rad_le _ _

def plane (x : KV 4) : KV 4 := vec4 0 (x 1) (x 2) 0

lemma via_plane (x : KV 4) : cylrad x = srad (plane x) := by
  apply (sq_eq_sq₀ (cylrad_nonneg x) (srad_nonneg _)).mp
  simp [cylrad_sq, srad_sq, plane]

lemma plane_sub (x y : KV 4) : plane x - plane y = plane (x-y) := by
  apply ext4 <;> simp [plane]

lemma price_cylrad_sub {x y : KV 4} {p : ℝ} :
    Price p (x - y) → Price p (cylrad x - cylrad y) := by
  intro h
  rw [via_plane, via_plane]
  apply price_srad_sub
  rw [plane_sub]
  exact price_vec4 .zero (h.apply 1) (h.apply 2) .zero

/-! ### Widths -/

section

lemma arc3 {a b c : K → K} (ha : Arc a) (hb : Arc b) (hc : Arc c) :
    Arc (fun t => vec3 (a t) (b t) (c t)) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc

lemma arc4 {A : Type} [Arcs A] {a b c d : K → A}
    (ha : Arc a) (hb : Arc b) (hc : Arc c) (hd : Arc d) :
    Arc (fun t => vec4 (a t) (b t) (c t) (d t)) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

lemma hol_rev : Hol rev Set.univ :=
  fun _ hf _ => arc4 (hf.apply 0).neg (hf.apply 1) (hf.apply 2).neg (hf.apply 3).neg

lemma hol_parity : Hol parity Set.univ :=
  fun _ hf _ => (hf.apply 0).ktx hf.ksp.neg

lemma hol_axis : Hol axis Set.univ :=
  fun _ hf _ => arc4 (.const 0) (hf.apply 2).neg (hf.apply 1) (.const 0)

lemma hol_shiftT : Hol (Function.uncurry shiftT) Set.univ :=
  fun _ hf _ => ((hf.snd.apply 0).add hf.fst).ktx hf.snd.ksp

lemma hol_shiftZ : Hol (Function.uncurry shiftZ) Set.univ :=
  fun _ hf _ => arc4 (hf.snd.apply 0) ((hf.snd.apply 1).add hf.fst)
    (hf.snd.apply 2) (hf.snd.apply 3)

/-- Arc through a prescribed disc. -/
structure Through {A : Type} [Arcs A] [Prices A] [Sub A]
    (w : ℝ) (a : A) (f : K → A) : Prop where
  arc : Arc f
  high : ∀ ⦃t⦄, t ∈ delta → High w (f t - a)

variable {w l : ℝ} {f g : K → K} {F : K → KV 4}

lemma Through.apply (h : Through w p F) (i : Fin 4) :
    Through w (p i) (fun t => F t i) :=
  ⟨h.arc.apply i, fun _ ht => (h.high ht).apply i⟩

lemma Through.inc (h : Through w a f) (t : K) (ht : t ∈ delta) :
    Price w (f t - f 0) :=
  ((h.high ht).sub_trans (h.high zero_mem_delta).sub_symm).price

lemma Through.price (h : Through w a f) (ha : Price l a) (hl : l ≤ w) :
    ∀ t ∈ delta, Price l (f t) := by
  intro t ht
  simpa only [sub_add_cancel] using ((h.high ht).price.mono hl).add ha

lemma Through.low (h : Through w a f) (ha : Low l a) (hl : l ≤ w) {t : K} (ht : t ∈ delta) :
    Low l (f t) := by
  simpa only [add_sub_cancel] using ha.add ((h.high ht).mono hl)

lemma Through.inv [ArcTheory] (h : Through w a f) (ha : Low w a) :
    Arc (fun t => (f t)⁻¹) :=
  h.arc.inv_of_price_sub h.inc (h.low ha le_rfl zero_mem_delta)

variable [ElemTheory]

lemma Through.cos (h : Through 0 a f) : Arc (fun t => cos (f t)) := h.arc.cos h.inc
lemma Through.sin (h : Through 0 a f) : Arc (fun t => sin (f t)) := h.arc.sin h.inc

lemma Through.unit (h : Through 0 a f) (k : Through 0 b g) :
    Arc (fun t => unit (f t) (g t)) :=
  arc3 (k.cos.mul h.cos) (k.cos.mul h.sin) k.sin

lemma Through.rotate (h : Through 0 a f) (k : Arc F) :
    Arc (fun t => rot (f t) (F t)) :=
  arc4 (k.apply 0)
    ((h.cos.mul (k.apply 1)).sub (h.sin.mul (k.apply 2)))
    ((h.sin.mul (k.apply 1)).add (h.cos.mul (k.apply 2)))
    (k.apply 3)

lemma hol_rot (z : K) : Hol (Function.uncurry rot) (disc 0 z ×ˢ Set.univ) := by
  intro F h g
  have k : Through 0 z (fun t => (F t).1) := ⟨h.fst, fun _ ht => (g ht).1⟩
  exact k.rotate h.snd

lemma hol_rot_const (z : K) : Hol (rot z) Set.univ := by
  intro F h _
  have k : Through 0 z (fun _ => z) := ⟨.const z, fun _ _ => by simp⟩
  exact k.rotate h

lemma hol_rotM (z : K) : Hol rotM (disc 0 z) := by
  intro f hf g
  have h : Through 0 z f := ⟨hf, g⟩
  exact arc4 (.const _) (arc4 (.const 0) h.cos h.sin.neg (.const 0))
    (arc4 (.const 0) h.sin h.cos (.const 0)) (.const _)

lemma hol_unit (z y : K) : Hol (Function.uncurry unit) (disc 0 (z, y)) := by
  intro F h g
  change ∀ ⦃t⦄, t ∈ delta → High 0 (F t - (z,y)) at g
  have k : Through 0 z (fun t => (F t).1) := ⟨h.fst, fun _ ht => (g ht).fst⟩
  have l : Through 0 y (fun t => (F t).2) := ⟨h.snd, fun _ ht => (g ht).snd⟩
  exact k.unit l

lemma hol_polar (q : KV 4) : Hol polar (disc 0 q) := by
  intro F hf g
  have h : Through 0 q F := ⟨hf, g⟩
  exact (hf.apply 0).ktx ((hf.apply 2).smul ((h.apply 1).unit (h.apply 3)))

lemma hol_polarJac (q : KV 4) : Hol polarJac (disc 0 q) := by
  intro F hf g
  have h : Through 0 q F := ⟨hf, g⟩
  have z := h.apply 1
  have y := h.apply 3
  have r := hf.apply 2
  exact arc4 (.const _)
    (arc4 (.const 0) ((r.neg.mul y.cos).mul z.sin) (y.cos.mul z.cos)
      ((r.neg.mul y.sin).mul z.cos))
    (arc4 (.const 0) ((r.mul y.cos).mul z.cos) (y.cos.mul z.sin)
      ((r.neg.mul y.sin).mul z.sin))
    (arc4 (.const 0) (.const 0) y.sin (r.mul y.cos))

lemma Through.sphere (h : Through w p F) (hp : Low w (srad p)) :
    Through w (srad p) (fun t => srad (F t)) := by
  have hw {t} (ht : t ∈ delta) : High w (srad (F t) - srad p) := by
    obtain ⟨q,hq,hv⟩ := h.high ht
    exact ⟨q,hq,price_srad_sub hv⟩
  refine ⟨?_, fun _ ht => hw ht⟩
  obtain ⟨q,hq⟩ := exists_exact hp.ne_zero
  have hle := hq.price.le hp
  have hs : Low q (srad (F 0)) := by
    simpa only [add_sub_cancel] using hq.low.add ((hw zero_mem_delta).mono hle)
  have hb {t} (ht : t ∈ delta) :
      Price ((2:ℕ) * q) (ksp (F t) ⬝ᵥ ksp (F t)) := by
    rw [← rad_dot]
    apply Price.pow
    simpa only [add_sub_cancel] using hq.price.add ((hw ht).price.mono hle)
  have ha : Arc (fun t => ksp (F t) ⬝ᵥ ksp (F t)) :=
    Arc.sum fun _ _ => (h.arc.ksp.apply _).mul (h.arc.ksp.apply _)
  exact ha.sqrt (by rw [← rad_dot]; exact hs.pow 2)
    (fun _ ht => (hb ht).sub (hb zero_mem_delta))

omit [ElemTheory] in
lemma Through.project (h : Through w p F) :
    Through w (plane p) (fun t => plane (F t)) where
  arc := arc4 (.const 0) (h.arc.apply 1) (h.arc.apply 2) (.const 0)
  high t ht := by
    rw [plane_sub]
    obtain ⟨q,hq,hv⟩ := h.high ht
    exact ⟨q,hq,price_vec4 .zero (hv.apply 1) (hv.apply 2) .zero⟩

lemma Through.cylinder (h : Through w p F) (hp : Low w (cylrad p)) :
    Through w (cylrad p) (fun t => cylrad (F t)) := by
  simp only [via_plane] at hp ⊢
  exact h.project.sphere hp

lemma Through.spin (h : Through w p F) (z : K) :
    Through w (rot z p) (fun t => rot z (F t)) where
  arc := hol_rot_const z h.arc (by intro; simp)
  high t ht := by
    obtain ⟨q,hq,hv⟩ := h.high ht
    refine ⟨q,hq,?_⟩
    rw [← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, rotM_mulVec]
    exact price_rot z hv

lemma hol_srad {x : KV 4} {p : ℝ} : Low p (srad x) → Hol srad (disc p x) :=
  fun hp _ hf hw => (Through.sphere ⟨hf, hw⟩ hp).arc

lemma hol_cylrad {x : KV 4} {p : ℝ} : Low p (cylrad x) → Hol cylrad (disc p x) :=
  fun hp _ hf hw => (Through.cylinder ⟨hf, hw⟩ hp).arc

variable [ArcTheory]

lemma hol_dr {x : KV 4} {p : ℝ} : Low p (srad x) → Hol dr (disc p x) := by
  intro hp F hf hw
  have hs := Through.sphere ⟨hf, hw⟩ hp
  exact (Arc.const 0).ktx ((hs.inv hp).smul hf.ksp)

/-- To compose with arctan the numerator can be arbitrarily large. -/
lemma Through.angle (h : Through w a f) (k : Through w b g) (hb : Low w b) :
    Arc (fun t => K.arctan (f t / g t)) := by
  obtain ⟨q,hq⟩ := exists_exact hb.ne_zero
  have hle := hq.price.le hb
  have hd {t} (ht : t ∈ delta) := k.low hq.low hle ht
  have ha : Arc (fun t => f t / g t) := by
    simp only [div_eq_mul_inv]
    exact h.arc.mul (k.inv hb)
  by_cases he : Price q a
  · have he' {t} (ht : t ∈ delta) : Price 0 (f t / g t) := by
      simpa only [sub_self] using (h.price he hle t ht).div (hd ht)
    exact ha.arctan fun _ ht => (he' ht).sub (he' zero_mem_delta)
  · obtain ⟨s,hs⟩ := exists_exact (Low.of_not he).ne_zero
    have hsw := (hs.price.le (Low.of_not he)).trans hle
    have he' {t} (ht : t ∈ delta) := (h.price hs.price hsw t ht).div (hd ht)
    exact ha.arctan_width
      (.inr ((h.low hs.low hsw zero_mem_delta).div (k.price hq.price hle _ zero_mem_delta)
        (hd zero_mem_delta).ne_zero))
      (fun _ ht => (he' ht).sub (he' zero_mem_delta))

lemma hol_latitude {x : KV 4} {p : ℝ} :
    Low p (cylrad x) → Hol latitude (disc p x) := by
  intro hp F hf hw
  have h : Through p x F := ⟨hf, hw⟩
  exact (h.apply 3).angle (h.cylinder hp) hp

lemma hol_longitude {x : KV 4} {z : K} {p : ℝ} :
    Low p (rot (-z) x 1) → Hol (longitude z) (disc p x) := by
  intro hp F hf hw
  have h : Through p x F := ⟨hf, hw⟩
  have k := h.spin (-z)
  exact (Arc.const z).add ((k.apply 2).angle (k.apply 1) hp)

lemma hol_polarInv {x : KV 4} {z : K} {p : ℝ} :
    Low p (rot (-z) x 1) → Hol (polarInv z) (disc p x) := by
  intro hp F hf hw
  have hc : Low p (cylrad x) := hp.of_abs_le (by
    rw [← cylrad_rot (-z)]
    exact (abs_le_cylrad _).trans (le_abs_self _))
  have hr : Low p (srad x) := hc.of_abs_le (by
    rw [abs_of_nonneg (cylrad_nonneg _)]
    exact (cylrad_le _).trans (le_abs_self _))
  exact arc4 (hf.apply 0) (hol_longitude hp hf hw)
    (hol_srad hr hf hw) (hol_latitude hc hf hw)

end

/-! ### Differentials -/

section
variable {X : Type} [Add X] [SMul K X]

lemma dif4 {a b c d : X → K} {x v : X} {r s t u : K}
    (ha : HasDifZ a x v r) (hb : HasDifZ b x v s)
    (hc : HasDifZ c x v t) (hd : HasDifZ d x v u) :
    HasDifZ (fun t => vec4 (a t) (b t) (c t) (d t)) x v (vec4 r s t u) := by
  rw [hasDifZ_pi_iff]
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

lemma from_eq {f : X → KV 4} {x v : X} {r s : KV 4}
    (h : HasDifZ f x v r) (e : r = s) :
    HasDifZ f x v s := e ▸ h

end

lemma dif_i (q v : KV 4) (i : Fin 4) :
    HasDifZ (fun x => x i) q v (v i) :=
  HasDifZ.id.apply i

section

variable [ElemTheory]

lemma difZ_srad {x : KV 4} (h : 0 < srad x) (v : KV 4) :
    difZ srad x v = dr x ⬝ᵥ v := by
  have hp : HasDifZ (fun y => ksp y ⬝ᵥ ksp y) x v (2 * (ksp x ⬝ᵥ ksp v)) := by
    unfold dotProduct
    rw [two_mul, ← Finset.sum_add_distrib]
    apply HasDifZ.sum
    intro i _
    simpa only [ksp_apply, mul_comm] using
      (dif_i x v i.succ).mul (dif_i x v i.succ)
  have hd : 0 < ksp x ⬝ᵥ ksp x := by rw [← rad_dot]; exact sq_pos_of_pos h
  have e : dr x ⬝ᵥ v = (srad x)⁻¹ * (ksp x ⬝ᵥ ksp v) := by
    rw [dr, ← ktx_ksp v, ktx_dotProduct, ksp_ktx, smul_dotProduct, smul_eq_mul,
      zero_mul, zero_add]
  rw [e]
  unfold srad
  simpa only [mul_div_mul_left _ _ (two_ne_zero' K), div_eq_inv_mul] using
    (hp.sqrt hd).difZ

lemma D_srad {x : KV 4} (h : 0 < srad x) (i : Fin 4) :
    D i srad x = dr x i := by
  change difZ srad x (Pi.single i 1) = _
  rw [difZ_srad h, dotProduct_single, mul_one]

lemma difZ_rot (x : KV 4) (z : K) :
    difZ (fun t => rot t x) z 1 = axis (rot z x) := by
  have ht : HasDifZ (fun t => t) z 1 1 := HasDifZ.id
  apply HasDifZ.difZ
  unfold rot
  refine from_eq (dif4 (.const _) ((ht.cos.mul (.const _)).sub (ht.sin.mul (.const _)))
    ((ht.sin.mul (.const _)).add (ht.cos.mul (.const _))) (.const _)) ?_
  simp only [axis, vec4_1, vec4_2, mul_one, mul_zero, add_zero,
    neg_add, neg_mul, sub_eq_add_neg]

lemma dif_polar (q v : KV 4) :
    HasDifZ polar q v (polarJac q *ᵥ v) := by
  rw [show polar = _ from funext polar_eq]
  have z := dif_i q v 1
  have r := dif_i q v 2
  have y := dif_i q v 3
  refine from_eq (dif4 (dif_i q v 0) (r.mul (y.cos.mul z.cos))
    (r.mul (y.cos.mul z.sin)) (r.mul y.sin)) ?_
  apply ext4 <;>
    simp only [polarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      rows4_0, rows4_1, rows4_2, rows4_3, vec4_0, vec4_1, vec4_2, vec4_3] <;>
    ring

lemma difZ_polar (q v : KV 4) : difZ polar q v = polarJac q *ᵥ v :=
  (dif_polar q v).difZ

end

lemma jac_of {f : KV 4 → KV 4} {M : KMat 4 4} (x : KV 4)
    (h : ∀ v, HasDifZ f x v (M *ᵥ v)) :
    Jac f x = M := by
  apply Matrix.ext
  intro i j
  change difZ (fun y => f y i) x (Pi.single j 1) = _
  rw [((h _).apply i).difZ, Matrix.mulVec, dotProduct_single, mul_one]

lemma jac_linear {f : KV 4 → KV 4} {M : KMat 4 4} (x : KV 4)
    (hf : ∀ y, M *ᵥ y = f y) : Jac f x = M := by
  apply jac_of
  intro v p
  refine ⟨0, fun t _ ht => ?_⟩
  rw [← hf, ← hf x, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_sub_cancel_left, inv_smul_smul₀ ht, sub_self]
  exact .zero

lemma jac_polar [ElemTheory] (q : KV 4) : Jac polar q = polarJac q :=
  jac_of q (dif_polar q)

lemma jac_shiftT (t : K) (x : KV 4) : Jac (shiftT t) x = 1 := by
  apply jac_of
  intro v
  rw [Matrix.one_mulVec, funext (shiftT_eq_add_smul t)]
  exact from_eq (HasDifZ.id.add (.const _)) (add_zero _)

lemma jac_shiftZ (z : K) (q : KV 4) : Jac (shiftZ z) q = 1 := by
  apply jac_of
  intro v
  rw [Matrix.one_mulVec]
  exact from_eq (dif4 (dif_i q v 0) ((dif_i q v 1).add (.const z))
    (dif_i q v 2) (dif_i q v 3)) (by rw [add_zero, vec4_eta])

lemma jac_rot (z : K) (x : KV 4) : Jac (rot z) x = rotM z :=
  jac_linear _ (rotM_mulVec z)

lemma jac_rev (x : KV 4) : Jac rev x = revM :=
  jac_linear _ revM_mulVec

lemma jac_parity (x : KV 4) : Jac parity x = parityM :=
  jac_linear _ parityM_mulVec

end

public theorem provider [ElemTheory] [ArcTheory] : Theory where
  dt_eq := dt_eq
  dt_dotProduct := dt_dotProduct
  dt_zero := dt_zero
  shiftT_eq_add_smul := shiftT_eq_add_smul
  ksp_shiftT := ksp_shiftT
  srad_shiftT := srad_shiftT
  shiftT_add := shiftT_add
  shiftT_zero := shiftT_zero
  shiftZ_add := shiftZ_add
  shiftZ_zero := shiftZ_zero
  rev_rev := rev_rev
  rot_zero := rot_zero
  rot_add := rot_add
  rot_neg_rot := rot_neg_rot
  rot_rot_neg := rot_rot_neg
  rot_injective := rot_injective
  rev_rot := rev_rot
  rev_shiftT := rev_shiftT
  rot_shiftT := rot_shiftT
  rotM_mulVec := rotM_mulVec
  revM_mulVec := revM_mulVec
  rotM_add := rotM_add
  rotM_zero := rotM_zero
  revM_mul_self := revM_mul_self
  transpose_rotM := transpose_rotM
  transpose_revM := transpose_revM
  srad_nonneg := srad_nonneg
  cylrad_nonneg := cylrad_nonneg
  srad_sq := srad_sq
  cylrad_sq := cylrad_sq
  srad_sq' := srad_sq'
  cylrad_le := cylrad_le
  cylrad_shiftT := cylrad_shiftT
  cylrad_rev := cylrad_rev
  srad_rev := srad_rev
  cylrad_rot := cylrad_rot
  srad_rot := srad_rot
  dot_unit := dot_unit
  polar_eq := polar_eq
  polar_zero := polar_zero
  polar_shiftT := polar_shiftT
  polar_shiftZ := polar_shiftZ
  polar_polarRev := polar_polarRev
  polar_shiftZ_period := polar_shiftZ_period
  polarDom_shiftT := polarDom_shiftT
  polarDom_shiftZ := polarDom_shiftZ
  polarDom_polarRev := polarDom_polarRev
  srad_polar := srad_polar
  cos_pos := cos_pos
  cylrad_polar := cylrad_polar
  cylrad_polar_pos := cylrad_polar_pos
  latitude_polar := latitude_polar
  polar_eq_polar_iff := polar_eq_polar_iff
  polar_maps := polar_maps
  longitude_polar := longitude_polar
  polarInv_polar := polarInv_polar
  cylrad_pos_of_target := cylrad_pos_of_target
  srad_pos_of_target := srad_pos_of_target
  polarInv_maps := polarInv_maps
  polar_polarInv := polar_polarInv
  exists_target := exists_target
  exists_polar := exists_polar
  parity_parity := parity_parity
  parity_rot := parity_rot
  parity_shiftT := parity_shiftT
  parityM_mulVec := parityM_mulVec
  transpose_parityM := transpose_parityM
  parityM_mul_self := parityM_mul_self
  srad_parity := srad_parity
  det_rotM := det_rotM
  det_revM := det_revM
  det_parityM := det_parityM
  det_polarJac := det_polarJac
  dr_dot_self := dr_dot_self
  dr_shiftT := dr_shiftT
  dr_rot := dr_rot
  dr_rev := dr_rev
  dr_parity := dr_parity
  price_rotM := price_rotM
  price_dt := price_dt
  price_dr := price_dr
  price_revM := price_revM
  price_parityM := price_parityM
  price_rot := price_rot
  price_srad_iff := price_srad_iff
  price_srad_sub := price_srad_sub
  price_cylrad_sub := price_cylrad_sub
  hol_srad := hol_srad
  hol_dr := hol_dr
  hol_cylrad := hol_cylrad
  hol_latitude := hol_latitude
  hol_longitude := hol_longitude
  hol_polarInv := hol_polarInv
  hol_rot := hol_rot
  hol_rot_const := hol_rot_const
  hol_rotM := hol_rotM
  hol_unit := hol_unit
  hol_polar := hol_polar
  hol_polarJac := hol_polarJac
  hol_rev := @hol_rev
  hol_parity := @hol_parity
  hol_axis := @hol_axis
  hol_shiftT := @hol_shiftT
  hol_shiftZ := @hol_shiftZ
  difZ_srad := difZ_srad
  D_srad := D_srad
  difZ_rot := difZ_rot
  difZ_polar := difZ_polar
  jac_polar := jac_polar
  jac_shiftT := jac_shiftT
  jac_shiftZ := jac_shiftZ
  jac_rot := jac_rot
  jac_rev := jac_rev
  jac_parity := jac_parity
  model_srad := fun _ _ hr => rsrad hr
  model_dr := fun h _ hr => rdr hr (ne_of_gt h)
  model_axis := fun _ _ hr => raxis hr
  model_cylrad := fun _ _ hr => rcylrad hr
  model_rev := fun _ _ hr => rrev hr
  model_rotM := fun _ _ hr => rrotM hr
  model_polar := fun _ _ hr => rpolar hr
  model_polarJac := fun _ _ hr => rpolarJac hr
  model_latitude := fun h _ hr => rlatitude hr (ne_of_gt h)
  model_rot := fun _ _ hr => rrot hr.fst hr.snd
  model_shiftT := fun _ _ hr => rshiftT hr.fst hr.snd
  model_shiftZ := fun _ _ hr => rshiftZ hr.fst hr.snd
  model_unit := fun _ _ hr => runit hr.fst hr.snd
  model_longitude := fun h _ hr => rlongitude hr.fst hr.snd (ne_of_gt h)
  model_polarInv := fun h _ hr =>
    rpolarInv hr.fst hr.snd (ne_of_gt h) (cylrad_pos_of_target h).ne'
  reads_dt := reads_dt
  reads_revM := reads_revM

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.AxK.Dict.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.Dict
