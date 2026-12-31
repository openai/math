module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.RaySilver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFrameIntegral

/-!
# Lorentz motion of the null sheets

For commuting with the cone generators. We use exact boost paths:

* a boost `boost` acting on points of the cylinder;
* a lift `ride` to the sheet parameters;
* exact transformation of the conormal direction, even at the marks.

The boost mixes the sine time-axis with a spatial coordinate in the
ambient null-cone description of the cylinder. At the end we give
an integration-by-parts device, acting jointly on a source on the
sheet and a target on the cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Real Packet Matrix
open scoped ContDiff

/-! ## Ambient Lorentz boost -/

variable {d : ℕ}

def liftT (j : Fin d) (s : ℝ) (t : ℝ) (x : V d) : ℝ :=
  cosh s * t + sinh s * x j

def liftX (j : Fin d) (s : ℝ) (t : ℝ) (x : V d) : V d :=
  x + ((cosh s - 1) * x j + sinh s * t) • Pi.single j 1

theorem lorentz (j : Fin d) (s t u : ℝ) (x y : V d) :
    liftT j s t x * liftT j s u y - liftX j s t x ⬝ᵥ liftX j s u y = t*u - x ⬝ᵥ y := by
  simp only [liftT, liftX, add_dotProduct, dotProduct_add, dotProduct_smul,
    smul_dotProduct, dotProduct_single, single_dotProduct, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul]
  linear_combination (t*u - x j*y j) * cosh_sq s

theorem d_liftT (j : Fin d) (s t : ℝ) (x : V d) :
    HasDerivAt (fun r => liftT j r t x) (liftX j s t x j) s := by
  refine ((hasDerivAt_cosh s).mul_const t |>.add ((hasDerivAt_sinh s).mul_const (x j))).congr_deriv ?_
  simp [liftX]
  ring

theorem d_liftX (j : Fin d) (s t : ℝ) (x : V d) :
    HasDerivAt (fun r => liftX j r t x) (liftT j s t x • Pi.single j 1) s := by
  exact ((((hasDerivAt_cosh s).sub_const 1).mul_const _ |>.add
    ((hasDerivAt_sinh s).mul_const t)).congr_deriv (add_comm _ _) |>.smul_const _).const_add x

private theorem interior (s x : ℝ) (hx : |x| ≤ 1) : 0 < cosh s + sinh s * x := by
  have h : |sinh s| < cosh s :=
    abs_lt.mpr ⟨by simpa using neg_lt_neg (sinh_lt_cosh (-s)), sinh_lt_cosh s⟩
  have : |sinh s * x| < cosh s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans_lt h
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp this).1

/-! ## The cylinder boost -/

variable (i : Fin 3) (s : ℝ) (p : ESU)

def T := liftT i.castSucc s (sin p.1) p.2.1
def Q := liftX i.castSucc s (sin p.1) p.2.1

def D := √(cos p.1 ^ 2 + T i s p ^ 2)

private theorem slit (h : cos p.1 = 0) : 0 < sin p.1 * T i s p := by
  have hx : |sin p.1 * p.2.1 i.castSucc| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (sph.abs_le_one ..)
  convert interior s _ hx using 1
  unfold T liftT
  have ht := sin_sq_add_cos_sq p.1
  rw [h] at ht
  linear_combination cosh s * ht

theorem D_pos : 0 < D i s p := by
  unfold D
  rcases eq_or_ne (cos p.1) 0 with h | h
  · have : T i s p ≠ 0 := right_ne_zero_of_mul (slit i s p h).ne'
    positivity
  · positivity

theorem D_sq : D i s p ^ 2 = cos p.1 ^ 2 + T i s p ^ 2 :=
  sq_sqrt (by positivity)

def A := cos p.1 ^ 2 + sin p.1 * T i s p
def H := cos p.1 * (T i s p - sin p.1)

theorem disc : D i s p ^ 2 = A i s p ^ 2 + H i s p ^ 2 := by
  rw [D_sq]
  unfold A H
  linear_combination -(cos p.1 ^ 2 + T i s p ^ 2) * sin_sq_add_cos_sq p.1

theorem seam : D i s p + A i s p ≠ 0 := by
  intro h
  have ha : A i s p < 0 := by rarith [h, D_pos i s p]
  have hh : H i s p ^ 2 = 0 := by
    linear_combination -disc i s p + (D i s p - A i s p) * h
  rw [sq_eq_zero_iff, H, mul_eq_zero] at hh
  rcases hh with hc | ht
  · exact ha.not_ge (add_nonneg (sq_nonneg _) (slit i s p hc).le)
  · unfold A at ha
    rw [sub_eq_zero.mp ht] at ha
    rarith [ha, sin_sq_add_cos_sq p.1]

private theorem half (D A H : ℝ) (hd : D ≠ 0) (ha : D + A ≠ 0) (he : D^2 = A^2 + H^2) :
    cos (2 * arctan (H/(D+A))) = A/D ∧ sin (2 * arctan (H/(D+A))) = H/D := by
  rw [sin_two_mul, cos_two_mul', sin_arctan, cos_arctan]
  constructor
  · rw [div_pow, div_pow _ (√_), sq_sqrt (by positivity)]
    field_simp
    linear_combination (D+A)*he
  · rw [mul_assoc, div_mul_div_comm, ← sq, sq_sqrt (by positivity)]
    field_simp
    linear_combination H * he

def step := 2 * arctan (H i s p / (D i s p + A i s p))

theorem norm_q : Q i s p ⬝ᵥ Q i s p = D i s p ^ 2 := by
  have h : T i s p * T i s p - Q i s p ⬝ᵥ Q i s p =
      sin p.1 * sin p.1 - p.2.1 ⬝ᵥ p.2.1 := lorentz ..
  rw [p.2.2] at h
  rw [D_sq]
  rarith [h, sin_sq_add_cos_sq p.1]

/-- Boost acting on the cylinder. -/
def boost : ESU :=
  (p.1 + step i s p, ⟨(D i s p)⁻¹ • Q i s p, by
    rw [smul_dotProduct, dotProduct_smul, norm_q, smul_eq_mul, smul_eq_mul]
    field_simp [(D_pos i s p).ne']⟩)

theorem boost_cos : D i s p * cos (boost i s p).1 = cos p.1 := by
  obtain ⟨hc, hs⟩ := half _ _ _ (D_pos i s p).ne' (seam i s p) (disc ..)
  simp only [boost, step, cos_add, hc, hs]
  field_simp [(D_pos i s p).ne']
  unfold A H
  linear_combination cos p.1 * sin_sq_add_cos_sq p.1

theorem boost_sin : D i s p * sin (boost i s p).1 = T i s p := by
  obtain ⟨hc, hs⟩ := half _ _ _ (D_pos i s p).ne' (seam i s p) (disc ..)
  simp only [boost, step, sin_add, hc, hs]
  field_simp [(D_pos i s p).ne']
  unfold A H
  linear_combination T i s p * sin_sq_add_cos_sq p.1

theorem boost_space : D i s p • (boost i s p).2.1 = Q i s p :=
  smul_inv_smul₀ (D_pos i s p).ne' _

theorem D_zero : D i 0 p = 1 := by
  simp [D, T, liftT, cos_sq_add_sin_sq]

theorem boost_zero : boost i 0 p = p := by
  simp [boost, D_zero, Q, liftX, step, H, T, liftT]

section Smooth
variable {d' : ℕ} {M : Mfd d'} {x : M} {k : ℕ∞ω} {v t : M → ℝ} {y : M → ESU}

private theorem cm_lift (j : Fin d) {z : M → V d}
    (hv : CmAt M k v x) (ht : CmAt M k t x) (hz : CmAt M k z x) :
    CmAt M k (fun b => liftT j (v b) (t b) (z b)) x ∧
    CmAt M k (fun b => liftX j (v b) (t b) (z b)) x := by
  have hc := hv.postcomp contDiff_cosh.contDiffAt
  have hs := hv.postcomp contDiff_sinh.contDiffAt
  exact ⟨(hc.mul ht).add (hs.mul (hz.apply j)),
    hz.add ((((hc.sub cmAt_const).mul (hz.apply j)).add (hs.mul ht)).smul cmAt_const)⟩

theorem cd_boost (hv : CmAt M k v x) (hy : CdAt M ESU k y x) :
    CdAt M ESU k (fun b => boost i (v b) (y b)) x ∧
    CmAt M k (fun b => D i (v b) (y b)) x := by
  have hy' := ESU.cdAt_iff_cm_incl.mp hy
  have hc := hy'.fst.postcomp contDiff_cos.contDiffAt
  have hs := hy'.fst.postcomp contDiff_sin.contDiffAt
  obtain ⟨ht, hq⟩ := cm_lift i.castSucc hv hs hy'.snd
  have hn : cos (y x).1 ^ 2 + T i (v x) (y x) ^ 2 ≠ 0 := by
    rw [← D_sq]; exact pow_ne_zero _ (D_pos ..).ne'
  have hd : CmAt M k (fun b => D i (v b) (y b)) x :=
    ((hc.pow 2).add (ht.pow 2)).postcomp (contDiffAt_sqrt hn)
  have ha := (hc.pow 2).add (hs.mul ht)
  have hh := hc.mul (ht.sub hs)
  have hv' := (hh.div (hd.add ha) (seam i (v x) (y x))).postcomp contDiff_arctan.contDiffAt
  exact ⟨ESU.cdAt_iff_cm_incl.mpr ((hy'.fst.add (cmAt_const.mul hv')).prodMk
    ((hd.inv (D_pos ..).ne').smul hq)), hd⟩

end Smooth

private theorem basis_zGrad (j : Fin 4) :
    S3.basisAt p.2 (Leak.zGrad j p) =
      Pi.single j 1 - p.2.1 j • p.2.1 := by
  let q := p.2
  let v := Pi.single j 1 - q.1 j • q.1
  have ho : q.1 ⬝ᵥ v = 0 := by simp [v, dotProduct_sub, dotProduct_smul, q.2]
  have hg : Leak.zGrad j p = (S3.basisMat q)ᵀ *ᵥ v := by
    funext i
    change _ = S3.basisAt q (Pi.single i 1) ⬝ᵥ _
    dsimp only [v]
    rw [dotProduct_sub, dotProduct_single, dotProduct_smul, dotProduct_comm _ q.1,
      S3.dot_basis, smul_zero, sub_zero, mul_one]
    rfl
  rw [hg]
  obtain ⟨u, hu⟩ : ∃ u, sph.frame q *ᵥ u = v :=
    ⟨_, sph.frame_coframe_of_ortho q ho⟩
  change S3.basisAt q _ = v
  rw [← hu, mulVec_mulVec, ← S3.coframe_def, ← S3.sph_frame_mulVec,
    mulVec_mulVec u (S3.frame q), S3.frame_mul_coframe, one_mulVec]

private theorem solve_rate {d t d' t' a : ℝ} (hd : d ≠ 0)
    (hc : d' * cos t + d * (-sin t * t') = 0)
    (hs : d' * sin t + d * (cos t * t') = d * a) :
    t' = cos t * a ∧ d' = d * (sin t * a) := by
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination cos t * hs - sin t * hc - d * t' * sin_sq_add_cos_sq t
  linear_combination cos t * hc + sin t * hs - d' * sin_sq_add_cos_sq t

theorem boost_velocity :
    let y := boost i s p
    let v := Leak.Z (.boost i) y
    HasDerivAt (fun r => (boost i r p).1) (v 0) s ∧
      HasDerivAt (fun r => (boost i r p).2.1) (S3.basisAt y.2 (space v)) s := by
  intro y v
  obtain ⟨hc, hd⟩ := cd_boost i
    ((cmAt_iff_contDiffAt line (x := s) (k := 1)).mpr contDiffAt_id)
    (cdAt_const (y := p))
  have hc' := ESU.cdAt_iff_cm_incl.mp hc
  obtain ⟨d', hd'⟩ : ∃ d', HasDerivAt (fun r => D i r p) d' s :=
    ⟨_, ((cmAt_iff_contDiffAt line).mp hd).differentiableAt one_ne_zero |>.hasDerivAt⟩
  obtain ⟨t', ht⟩ : ∃ t', HasDerivAt (fun r => (boost i r p).1) t' s :=
    ⟨_, ((cmAt_iff_contDiffAt line).mp hc'.fst).differentiableAt one_ne_zero |>.hasDerivAt⟩
  let j := i.castSucc
  obtain ⟨e,f⟩ : t' = cos y.1 * y.2.1 j ∧ d' = D i s p * (sin y.1 * y.2.1 j) := by
    apply solve_rate (D_pos ..).ne'
    · have h := hd'.fun_mul ht.cos
      simp only [boost_cos] at h
      exact h.unique (hasDerivAt_const s _)
    · have h := hd'.fun_mul ht.sin
      simp only [boost_sin] at h
      have hh : HasDerivAt (fun r => T i r p) (Q i s p j) s := d_liftT ..
      rw [← boost_space] at hh
      exact h.unique hh
  refine ⟨ht.congr_deriv e, ?_⟩
  obtain ⟨q', hq⟩ : ∃ q', HasDerivAt (fun r => (boost i r p).2.1) q' s :=
    ⟨_, ((cmAt_iff_contDiffAt line).mp hc'.snd).differentiableAt one_ne_zero |>.hasDerivAt⟩
  have h := hd'.fun_smul hq
  simp only [boost_space] at h
  have hh : HasDerivAt (fun r => Q i r p) (T i s p • Pi.single j 1) s := d_liftX ..
  have he := h.unique hh
  rw [f, ← boost_sin] at he
  apply hq.congr_deriv
  have ve : space v = sin y.1 • Leak.zGrad j y := space_vecT _ _
  rw [ve, S3.basis_smul, basis_zGrad]
  apply smul_right_injective (V 4) (D_pos i s p).ne'
  simpa only [smul_sub, smul_smul] using eq_sub_of_add_eq he

theorem D_shift (z : ℤ) : D i s (ESU.shift (z*(2*π)) p) = D i s p := by
  simp [D, T, ESU.shift]

theorem boost_shift (z : ℤ) :
    boost i s (ESU.shift (z*(2*π)) p) = ESU.shift (z*(2*π)) (boost i s p) := by
  simp [boost, step, H, A, D, T, Q, ESU.shift, add_assoc]
  exact add_comm _ _

/-! ## Riding a sheet -/

def sign (north : Bool) : ℝ := if north then 1 else -1

variable (north : Bool)

def ray (a : BCyl) : ESU := Packet.sheet north a.1 a.2

theorem ray_xyz (a : BCyl) :
    S3.xyz (ray north a).2 = sin a.1 • a.2.1 := by
  cases north <;> simp [ray, Packet.sheet, S3.xyz_polar]
  change -S3.xyz (S3.polar a.1 (-a.2)) = _
  rw [S3.xyz_polar]
  change -(_ • -a.2.1) = _
  rw [smul_neg, neg_neg]

theorem ray_z (a : BCyl) :
    ESU.z (ray north a) = sign north * cos a.1 := by
  cases north <;> simp [ray, Packet.sheet, ESU.z, S3.z_polar, sign]
  rfl

theorem angle_eq (u : S2) :
    (angle north u).1 = sign north • u.1 := by
  cases north <;> simp [angle, sign]
  rfl

def P (u : S2) := liftT i s 1 u.1

theorem P_pos (u : S2) : 0 < P i s u := by
  simpa [P, liftT] using interior s _ (sph.abs_le_one u i)

theorem P_zero (u : S2) : P i 0 u = 1 := by simp [P, liftT]

def steer (u : S2) : S2 :=
  ⟨(P i s u)⁻¹ • liftX i s 1 u.1, by
    have e : liftX i s 1 u.1 ⬝ᵥ liftX i s 1 u.1 = P i s u ^ 2 := by
      unfold P
      rarith [lorentz i s 1 1 u.1 u.1, u.2]
    rw [smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul]
    field_simp [(P_pos i s u).ne']⟩

theorem boost_xyz :
    D i s p • S3.xyz (boost i s p).2 =
      liftX i s (sin p.1) (S3.xyz p.2) := by
  funext j
  have h := congrFun (boost_space i s p) j.castSucc
  refine h.trans ?_
  simp only [Q, liftX, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    Fin.castSucc_inj]
  rfl

theorem boost_z :
    D i s p * ESU.z (boost i s p) = ESU.z p := by
  refine (congrFun (boost_space i s p) (Fin.last 3)).trans ?_
  simp only [Q, liftX, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, mul_zero, add_zero]
  rfl

/-- Boost lifted to the parameters of the null sheet. -/
def ride (a : BCyl) : BCyl :=
  ((boost i s (ray north a)).1, steer i s a.2)

variable (a : BCyl)

theorem steer_eq (u : S2) :
    P i s u • (steer i s u).1 = liftX i s 1 u.1 :=
  smul_inv_smul₀ (P_pos i s u).ne' _

theorem ride_sin :
    D i s (ray north a) * sin (ride i s north a).1 = sin a.1 * P i s a.2 := by
  rw [ride, boost_sin]
  change liftT i s (sin a.1) (S3.xyz (ray north a).2) = _
  rw [ray_xyz]
  simp only [liftT, P, Pi.smul_apply, smul_eq_mul]
  ring

theorem ride_cos :
    D i s (ray north a) * cos (ride i s north a).1 = cos a.1 :=
  boost_cos ..

theorem boost_ray :
    boost i s (ray north a) = ray north (ride i s north a) := by
  have hd := (D_pos i s (ray north a)).ne'
  refine Prod.ext rfl (S3.ext_xyz_z ?_ ?_)
  · apply smul_right_injective (V 3) hd
    dsimp only
    rw [boost_xyz, ray_xyz, ray_xyz, smul_smul, ride_sin, ← smul_smul]
    change liftX i s (sin a.1) _ = _ • _ • (steer i s a.2).1
    rw [steer_eq]
    funext j
    simp only [liftX, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · change ESU.z _ = ESU.z _
    apply mul_left_cancel₀ hd
    rw [boost_z, ray_z, ray_z, mul_left_comm, ride_cos]

theorem ride_zero :
    ride i 0 north a = a := by
  simp [ride, boost_zero, steer, P_zero, liftX, ray, Packet.sheet]

theorem steer_velocity (u : S2) :
    HasDerivAt (fun r => (steer i r u).1)
      (Pi.single i 1 - (steer i s u).1 i • (steer i s u).1) s := by
  have ht : HasDerivAt (fun r => P i r u) (liftX i s 1 u.1 i) s := d_liftT ..
  have hx : HasDerivAt (fun r => liftX i r 1 u.1) (P i s u • Pi.single i 1) s := d_liftX ..
  refine ((ht.inv (P_pos ..).ne').smul hx).congr_deriv ?_
  dsimp only [Pi.inv_apply]
  rw [inv_smul_smul₀ (P_pos ..).ne', ← steer_eq, Pi.smul_apply]
  rw [smul_eq_mul, smul_smul,
    show ∀ x, -(P i s u * x) / P i s u ^ 2 * P i s u = -x from
      fun x => by field_simp [(P_pos i s u).ne'], neg_smul]
  rw [sub_eq_add_neg]

/-- Velocity on sheet parameters, in time and rotation components. -/
def wind (i : Fin 3) (a : BCyl) : V 4 :=
  vecT (cos a.1 * (sin a.1 * a.2.1 i)) (cross3 a.2.1 (Pi.single i 1))

theorem ride_velocity :
    let b := ride i s north a
    HasDerivAt (fun r => (ride i r north a).1) (wind i b 0) s ∧
      HasDerivAt (fun r => (ride i r north a).2.1)
        (cross3 (space (wind i b)) b.2.1) s := by
  intro b
  constructor
  · apply (boost_velocity i s (ray north a)).1.congr_deriv
    rw [boost_ray]
    change cos b.1 * S3.xyz (ray north b).2 i = _
    rw [ray_xyz]
    rfl
  apply (steer_velocity i s a.2).congr_deriv
  rw [wind, space_vecT]
  rw [cross3_swap (cross3 _ _), cross3_cross3, b.2.2, one_smul,
    dotProduct_single, mul_one, neg_sub]
  rfl

section Smooth
variable {M : Mfd d} {x : M} {k : ℕ∞ω} {v : M → ℝ} {z : M → BCyl} {u : M → S2}

theorem cd_angle (hu : CdAt M S2 k u x) :
    CdAt M S2 k (fun b => angle north (u b)) x := by
  cases north
  · exact sph.cdAt_iff_cm_incl.mpr (sph.cdAt_iff_cm_incl.mp hu).neg
  · exact hu

theorem cd_ray (hz : CdAt M BCyl k z x) :
    CdAt M ESU k (fun b => ray north (z b)) x := by
  have h := S3.cdAt_polar ((cdAt_iff_cmAt line).mp hz.fst) (cd_angle north hz.snd)
  cases north
  · exact hz.fst.prodMk (sph.cdAt_iff_cm_incl.mpr (sph.cdAt_iff_cm_incl.mp h).neg)
  · exact hz.fst.prodMk h

theorem cd_steer (hv : CmAt M k v x) (hu : CdAt M S2 k u x) :
    CdAt M S2 k (fun b => steer i (v b) (u b)) x ∧
      CmAt M k (fun b => P i (v b) (u b)) x := by
  have h1 : CmAt M k (fun _ => (1 : ℝ)) x := cmAt_const
  obtain ⟨ht, hx⟩ := cm_lift i hv h1 (sph.cdAt_iff_cm_incl.mp hu)
  exact ⟨sph.cdAt_iff_cm_incl.mpr ((ht.inv (P_pos ..).ne').smul hx), ht⟩

theorem cd_ride (hv : CmAt M k v x) (hz : CdAt M BCyl k z x) :
    CdAt M BCyl k (fun b => ride i (v b) north (z b)) x :=
  (cd_boost i hv (cd_ray north hz)).1.fst.prodMk (cd_steer i hv hz.snd).1

end Smooth

theorem ray_shift (z : ℤ) :
    ray north (BCyl.shift (z*(2*π)) a) = ESU.shift (z*(2*π)) (ray north a) := by
  simp [ray, BCyl.shift, prodTimeShift, ESU.shift, Packet.sheet, S3.polar]

theorem ride_shift (z : ℤ) :
    ride i s north (BCyl.shift (z*(2*π)) a) = BCyl.shift (z*(2*π)) (ride i s north a) := by
  rw [ride, ray_shift, boost_shift]
  rfl

/-! ## The conormal direction -/

def phase (north : Bool) (p : ESU) : ℝ :=
  cos p.1 - sign north * ESU.z p

def conormal (north : Bool) (u : S2) : V 4 :=
  vecT (-1) (angle north u).1

theorem phase_zero : phase north (ray north a) = 0 := by
  rw [phase, ray_z]
  cases north <;> simp [sign, ray, Packet.sheet]

theorem cm_phase {k : ℕ∞ω} : Cm ESU k (phase north) :=
  fun _ => ((ESU.cm_fst _).postcomp contDiff_cos.contDiffAt).sub
    (cmAt_const.mul ESU.cm_z.cmAt)

theorem gradient_phase (j : Fin 4) :
    Ederiv j (phase north) (ray north a) = sin a.1 * conormal north a.2 j := by
  let p := ray north a
  have hc : CmAt ESU 1 (fun p => cos p.1) p :=
    ESU.cm_fst.cmAt.postcomp contDiff_cos.contDiffAt
  have hs : CmAt ESU 1 (fun _ => sign north) p := cmAt_const
  have hz := ESU.cm_z (k := 1) p
  unfold phase
  rw [Ederiv, frD_sub _ hc (hs.mul hz), frD_mul _ hs hz, frD_const, zero_mul, zero_add,
    frD_postcomp _ ESU.cm_fst.cmAt (differentiable_cos _),
    (hasDerivAt_cos _).hasFDerivAt.fderiv]

  change Ederiv j Prod.fst p * -sin a.1 - sign north * Ederiv j ESU.z p = _
  rw [Ederiv_fst, Ederiv_z, conormal, ray_xyz, angle_eq]
  cases j using Fin.cases with
  | zero => simp [vecT_zero]
  | succ j =>
    rw [ite_eq_right (Fin.succ_ne_zero _), vecT_succ, vecT_succ, Pi.neg_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

def df : Mat 4 4 := frJac ESU ESU ESU.frame ESU.coframe (boost i s) p

private theorem phase_transform :
    phase north =
      fun p => D i s p * phase north (boost i s p) := by
  ext p
  unfold phase
  rw [mul_sub, boost_cos, mul_left_comm, boost_z]

private theorem phase_grad_transform (j : Fin 4) :
    sin a.1 * conormal north a.2 j =
      D i s (ray north a) *
        (sin (ride i s north a).1 *
          ((df i s (ray north a))ᵀ *ᵥ conormal north (ride i s north a).2) j) := by
  rw [← gradient_phase, phase_transform i s]
  let p := ray north a
  have hb := cd_boost i (v := fun _ => s) (k := 1) cmAt_const (ESU.reg p)
  have hc := cm_phase (k := 1) north (boost i s p)
  dsimp only [id_eq] at hb
  have hc' := hc.comp _ hb.1
  unfold Function.comp at hc'
  rw [Ederiv, frD_mul _ hb.2 hc',
    frD_comp_of_mat hc hb.1 ESU.isDFrame.frJ.symm j, boost_ray, phase_zero]
  rw [mul_zero, zero_add]
  apply congrArg (D i s p * ·)
  rw [mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Ederiv, gradient_phase, smul_eq_mul, mul_left_comm]
  rfl

open Filter Topology
open scoped Matrix.Norms.Elementwise

/-- The cotangent lift takes the conormal to a positive multiple,
including at the vertices where the gradient calculation vanishes. -/
theorem transport :
    conormal north a.2 =
      P i s a.2 • ((df i s (ray north a))ᵀ *ᵥ conormal north (steer i s a.2)) := by
  obtain ⟨t,u⟩ := a
  have hb : Cd ESU ESU 1 (boost i s) := fun p =>
    (cd_boost i cmAt_const (ESU.reg p)).1
  have hd : Continuous (df i s) :=
    (hb.frJac ESU.isDFrame ESU.isDFrame (r := 0) (by simp)).continuous
  have hr : Cd line ESU 0 (fun t => ray north (t,u)) :=
    fun t => cd_ray north ((reg_line t).prodMk cdAt_const)
  let f (t : ℝ) := P i s u • ((df i s (ray north (t,u)))ᵀ *ᵥ conormal north (steer i s u))
  have hf : Continuous f :=
    (continuous_const (y := P i s u)).smul
      ((hd.comp hr.continuous).matrix_transpose.matrix_mulVec
        (continuous_const (y := conormal north (steer i s u))))
  change conormal north u = f t
  have hn : ∀ᶠ r in 𝓝[≠] t, sin r ≠ 0 := by
    by_cases hz : sin t = 0
    · exact (hasDerivAt_sin t).eventually_ne (fun hc => by
        have h := sin_sq_add_cos_sq t
        simp [hz,hc] at h)
    · exact (continuous_sin.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (hf.continuousAt.continuousWithinAt (s := {t}ᶜ))
  filter_upwards [hn] with r h
  funext j
  apply mul_left_cancel₀ h
  have e := phase_grad_transform i s north (r,u) j
  rw [← mul_assoc, ride_sin, mul_assoc] at e
  exact e

/-! ## The derivative along both flows -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem curve {m : ℕ} {M : Mfd m} {N : Mfd d} {s : ℝ}
    {c : ℝ → M} {e : ℝ → N} (hc : CdAt line M 1 c s) (he : CdAt line N 1 e s)
    {f : M × N → E} (hf : CmAt (M ×ᵐ N) 1 f (c s, e s))
    {x y : E}
    (hx : HasDerivAt (fun r => f (c r, e s)) x s)
    (hy : HasDerivAt (fun r => f (c s, e r)) y s) :
    HasDerivAt (fun r => f (c r, e r)) (x + y) s := by
  have hc' : CdAt (line ×ᵐ line) (M ×ᵐ N) 1 (Prod.map c e) (s,s) :=
    CdAt.prodMap _ hc he
  have h := CmAt.comp (M := line ×ᵐ line) (N := M ×ᵐ N) (p := Prod.map c e) (s,s) hf hc'
  have h' := ((cmAt_iff_contDiffAt _).mp h).differentiableAt one_ne_zero |>.hasFDerivAt
  have hid := hasDerivAt_id' s
  have hk := hasDerivAt_const s s
  rw [hx.unique (h'.comp_hasDerivAt_of_eq s (hid.prodMk hk) rfl),
    hy.unique (h'.comp_hasDerivAt_of_eq s (hk.prodMk hid) rfl),
    ← map_add, show ((1,0) + (0,1) : ℝ × ℝ) = (1,1) from Prod.ext (add_zero _) (zero_add _)]
  exact h'.comp_hasDerivAt_of_eq s (hid.prodMk hid) rfl

private theorem boost_line : CdAt line ESU 1 (fun r => boost i r p) s :=
  (cd_boost i ((cmAt_iff_contDiffAt line).mpr contDiffAt_id) cdAt_const).1

private theorem ride_line : CdAt line BCyl 1 (fun r => ride i r north a) s :=
  cd_ride i north ((cmAt_iff_contDiffAt line).mpr contDiffAt_id) cdAt_const

abbrev Z (i : Fin 3) := Leak.Z (.boost i)

theorem boost_deriv {f : ESU → E} (h : CmAt ESU 1 f (boost i s p)) :
    HasDerivAt (fun r => f (boost i r p))
      (∑ j, Z i (boost i s p) j • Ederiv j f (boost i s p)) s := by
  have hc := boost_line i s p
  obtain ⟨ht, hx⟩ := boost_velocity i s p
  rw [Fin.sum_univ_succ]
  apply curve hc.fst hc.snd h
  · exact (hasDerivAt_Ederiv h).scomp s ht
  · refine (S3.hasDerivAt_basis (h.slice_right S3.reg) hx).congr_deriv ?_
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (Z i _ j.succ • ·) (Ederiv_space h j).symm

theorem ride_deriv {f : BCyl → E} (h : CmAt BCyl 1 f (ride i s north a)) :
    HasDerivAt (fun r => f (ride i r north a))
      (∑ j, wind i (ride i s north a) j • Bderiv j f (ride i s north a)) s := by
  have hc := ride_line i s north a
  obtain ⟨ht, hx⟩ := ride_velocity i s north a
  rw [Fin.sum_univ_succ]
  apply curve hc.fst hc.snd h
  · exact (hasDerivAt_Bderiv h).scomp s ht
  · refine (S2.hasDerivAt_basis (h.slice_right S2.reg) hx).congr_deriv ?_
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (wind i _ j.succ • ·) (Bderiv_space h j).symm

/-- Integration variables of the two-point kernel. -/
abbrev Joint := BCyl ×ᵐ ESU
abbrev frame := prodFrame BCyl.frame ESU.frame
abbrev coframe := prodFrame BCyl.coframe ESU.coframe

theorem isFrame : IsDFrame Joint frame coframe :=
  BCyl.isDFrame.prod ESU.isDFrame

abbrev stepDer (j : Fin (4+4)) (f : Joint → E) := frD Joint frame j f

def both (i : Fin 3) (x : Joint) : V (4+4) :=
  Fin.append (wind i x.1) (Z i x.2)

def motion (i : Fin 3) (north : Bool) (s : ℝ) (x : Joint) : Joint :=
  (ride i s north x.1, boost i s x.2)

def motionDer (i : Fin 3) (f : Joint → E) (x : Joint) :=
  ∑ j, both i x j • stepDer j f x

def motionDiv (i : Fin 3) (x : Joint) : ℝ :=
  ∑ j, stepDer j (fun x => both i x j) x

theorem motion_zero (x : Joint) : motion i north 0 x = x := by
  simp [motion, ride_zero, boost_zero]

theorem motion_deriv (x : Joint)
    {f : Joint → E} (hf : CmAt Joint 1 f (motion i north s x)) :
    HasDerivAt (fun r => f (motion i north r x))
      (motionDer i f (motion i north s x)) s := by
  rw [motionDer, motion, Fin.sum_univ_add]
  apply curve (ride_line i s north x.1) (boost_line i s x.2) hf

  · simp only [both, Fin.append_left, stepDer, frame,
      frD_prod_left _ _ BCyl.isDFrame.reg hf]
    exact ride_deriv i s north x.1 (hf.slice_left BCyl.isDFrame.reg)
  · simp only [both, Fin.append_right, stepDer, frame, frD_prod_right _ _ ESU.reg hf]
    exact boost_deriv i s x.2 (hf.slice_right ESU.reg)

variable {k : ℕ∞ω}

private theorem cm_vecT {M : Mfd d} {a : M → ℝ} {b : M → V 3}
    (ha : Cm M k a) (hb : Cm M k b) :
    Cm M k (fun x => vecT (a x) (b x)) := by
  rw [cm_pi]
  intro j
  cases j using Fin.cases with
  | zero => exact ha
  | succ j => simpa only [vecT_succ] using hb.apply j

theorem cm_Z : Cm ESU k (Z i) := by
  have hz : Cm ESU k (Leak.zGrad i.castSucc) := cm_pi.mpr fun j =>
    ((S3.cm_basisAt (Pi.single j 1)).comp (cd_snd S3.reg)).apply i.castSucc
  have h := ESU.cm_fst (k := k)
  exact cm_vecT ((h.postcomp contDiff_cos).mul (ESU.cm_incl.snd.apply i.castSucc))
    ((h.postcomp contDiff_sin).smul hz)

theorem cm_wind : Cm BCyl k (wind i) := by
  have h : Cm BCyl k Prod.fst := (cd_fst reg_line).cm
  have hn : Cm BCyl k (fun x => x.2.1) := sph.cm_incl.comp (cd_snd S2.reg)
  exact cm_vecT ((h.postcomp contDiff_cos).mul ((h.postcomp contDiff_sin).mul (hn.apply i)))
    (hn.postcomp (cross3L.flip _).contDiff)

theorem cm_both : Cm Joint k (both i) := by
  rw [cm_pi]
  intro j
  cases j using Fin.addCases with
  | left j =>
    simp only [both, Fin.append_left]
    exact ((cm_wind i).comp (cd_fst BCyl.isDFrame.reg)).apply j
  | right j =>
    simp only [both, Fin.append_right]
    exact ((cm_Z i).comp (cd_snd ESU.reg)).apply j

theorem cm_motionDer {f : Joint → E} (hf : Cm Joint (k+1) f) :
    Cm Joint k (motionDer i f) :=
  Cm.sum fun j _ => ((cm_both i).apply j).smul (hf.frD isFrame j le_rfl)

theorem cm_motionDiv : Cm Joint k (motionDiv i) :=
  Cm.sum fun j _ => ((cm_both i).apply j).frD isFrame j le_rfl

theorem motionDiv_eq (x : Joint) :
    motionDiv i x =
      (∑ j, Bderiv j (fun a => wind i a j) x.1) +
        ∑ j, Ederiv j (fun p => Z i p j) x.2 := by
  obtain ⟨a,p⟩ := x
  rw [motionDiv, Fin.sum_univ_add]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [stepDer, frame, frD_prod_left _ _ BCyl.isDFrame.reg ((cm_both i).apply _ _)]
    simp only [both, Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [stepDer, frame, frD_prod_right _ _ ESU.reg ((cm_both i).apply _ _)]
    simp only [both, Fin.append_right]

/-! ## Joint integration by parts -/

open MeasureTheory Set

/-- A box of fixed size in source and observation time. -/
def times (t : ℝ) : Set ℝ := Icc (t-16) (t+16)

def baseBox (t : ℝ) : Set BCyl := times t ×ˢ univ

def viewBox (t : ℝ) : Set ESU := times t ×ˢ univ

def box (t : ℝ) : Set Joint := baseBox t ×ˢ viewBox t

def baseVol (t : ℝ) : Measure BCyl := (volume.restrict (times t)).prod area2

def viewVol (t : ℝ) : Measure ESU := (volume.restrict (times t)).prod area3

def boxVol (t : ℝ) : Measure Joint := (baseVol t).prod (viewVol t)

variable (t : ℝ)

theorem compact_times : IsCompact (times t) := isCompact_Icc
theorem compact_base : IsCompact (baseBox t) := (compact_times t).prod isCompact_univ
theorem compact_view : IsCompact (viewBox t) := (compact_times t).prod isCompact_univ
theorem compact_box : IsCompact (box t) := (compact_base t).prod (compact_view t)

instance : IsFiniteMeasure (volume.restrict (times t)) := by unfold times; infer_instance
instance : IsFiniteMeasure (baseVol t) := by unfold baseVol; infer_instance
instance : IsFiniteMeasure (viewVol t) := by unfold viewVol; infer_instance
instance : IsFiniteMeasure (boxVol t) := by unfold boxVol; infer_instance

theorem baseVol_eq :
    baseVol t = (volume.prod area2).restrict (baseBox t) := by
  rw [baseBox, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

theorem viewVol_eq :
    viewVol t = (volume.prod area3).restrict (viewBox t) := by
  rw [viewBox, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

theorem boxVol_eq :
    boxVol t = ((volume.prod area2).prod (volume.prod area3)).restrict (box t) := by
  rw [box, ← Measure.prod_restrict, ← baseVol_eq, ← viewVol_eq]
  rfl

theorem ae_box : ∀ᵐ x ∂boxVol t, x ∈ box t := by
  rw [boxVol_eq]
  exact ae_restrict_mem (compact_box t).measurableSet

theorem mass : (boxVol t) univ = (boxVol 0) univ := by
  simp [boxVol_eq, box, baseBox, viewBox, Measure.prod_prod, times]

omit [NormedSpace ℝ E] in
theorem integrable_box {f : Joint → E} (hf : Continuous f) : Integrable f (boxVol t) := by
  rw [boxVol_eq]
  exact hf.continuousOn.integrableOn_compact (compact_box t)

/-- Times at the edges of the box. -/
def rim := ({t-16, t+16} : Set ℝ)

/-- Faces of the box in either variable. -/
def face : Set Joint := {x ∈ box t | x.1.1 ∈ rim t ∨ x.2.1 ∈ rim t}

theorem rim_times : rim t ⊆ times t := by
  rintro r (rfl|h)
  · exact left_mem_Icc.mpr (by linarith)
  · rw [mem_singleton_iff.mp h]
    exact right_mem_Icc.mpr (by linarith)

variable [CompleteSpace E]

private theorem slice_time {f f' : ℝ → E} (hc : Continuous f')
    (hd : ∀ r, HasDerivAt f (f' r) r) (h : ∀ r ∈ rim t, f r = 0) :
    ∫ r in times t, f' r = 0 := by
  rw [times, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable ..),
    h _ (by simp [rim]), h _ (by simp [rim]), sub_self]

private theorem base_deriv {f : BCyl → E} (hc : Cm BCyl 1 f)
    (h : ∀ a : BCyl, a.1 ∈ rim t → f a = 0) (j : Fin 4) :
    ∫ a, Bderiv j f a ∂baseVol t = 0 := by
  have hd : Continuous (Bderiv j f) :=
    (hc.frD BCyl.isDFrame j (r := 0) (by simp)).continuous
  have hi : Integrable (Bderiv j f) (baseVol t) := by
    rw [baseVol_eq]
    exact hd.continuousOn.integrableOn_compact (compact_base t)
  unfold baseVol at *
  cases j using Fin.cases with
  | zero =>
    rw [integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with u
    exact slice_time t (hd.comp (continuous_id.prodMk continuous_const))
      (fun _ => hasDerivAt_Bderiv (hc _)) (fun x => h (x,u))
  | succ j =>
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with r
    simp_rw [Bderiv_space (hc _)]
    exact integral_Rderiv_eq_zero (fun u => (hc (r,u)).slice_right S2.reg) _

private theorem view_deriv {f : ESU → E} (hc : Cm ESU 1 f)
    (h : ∀ a : ESU, a.1 ∈ rim t → f a = 0) (j : Fin 4) :
    ∫ a, Ederiv j f a ∂viewVol t = 0 := by
  have hd : Continuous (Ederiv j f) :=
    (hc.frD ESU.isDFrame j (r := 0) (by simp)).continuous
  have hi : Integrable (Ederiv j f) (viewVol t) := by
    rw [viewVol_eq]
    exact hd.continuousOn.integrableOn_compact (compact_view t)
  unfold viewVol at *
  cases j using Fin.cases with
  | zero =>
    rw [integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with u
    exact slice_time t (hd.comp (continuous_id.prodMk continuous_const))
      (fun _ => hasDerivAt_Ederiv (hc _)) (fun x => h (x,u))
  | succ j =>
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with r
    simp_rw [Ederiv_space (hc _)]
    exact integral_Qderiv_eq_zero (fun u => (hc (r,u)).slice_right S3.reg) _

private theorem stepDer_zero {f : Joint → E} (hc : Cm Joint 1 f)
    (h : ∀ x ∈ face t, f x = 0) (j : Fin (4+4)) :
    ∫ x, stepDer j f x ∂boxVol t = 0 := by
  have hi : Integrable (stepDer j f) (boxVol t) :=
    integrable_box t (hc.frD isFrame j (r := 0) (by simp)).continuous
  unfold boxVol at *
  cases j using Fin.addCases with
  | left j =>
    rw [integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    rw [viewVol_eq]
    filter_upwards [ae_restrict_mem (compact_view t).measurableSet] with p hp
    simp only [stepDer, frame, frD_prod_left _ _ BCyl.isDFrame.reg (hc _)]
    exact base_deriv t (fun a => (hc (a,p)).slice_left BCyl.isDFrame.reg)
      (fun a ha => h _ ⟨⟨⟨rim_times t ha,trivial⟩,hp⟩,.inl ha⟩) j
  | right j =>
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    rw [baseVol_eq]
    filter_upwards [ae_restrict_mem (compact_base t).measurableSet] with a ha
    simp only [stepDer, frame, frD_prod_right _ _ ESU.reg (hc _)]
    exact view_deriv t (fun p => (hc (a,p)).slice_right ESU.reg)
      (fun p hp => h _ ⟨⟨ha,⟨rim_times t hp,trivial⟩⟩,.inr hp⟩) j

/-- Integration by parts along a joint boost. -/
theorem motionDer_integral {f : Joint → E} (hc : Cm Joint 1 f)
    (h : ∀ x ∈ face t, f x = 0) :
    ∫ x, motionDiv i x • f x + motionDer i f x ∂boxVol t = 0 := by
  let g (j : Fin (4+4)) (x : Joint) := both i x j • f x
  have hg (j) : Cm Joint 1 (g j) := ((cm_both i).apply j).smul hc
  have eq x : motionDiv i x • f x + motionDer i f x = ∑ j, stepDer j (g j) x := by
    rw [motionDiv, motionDer, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (frD_smul frame ((cm_both i).apply j x) (hc x) j).symm
  simp_rw [eq]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ => stepDer_zero t (hg j)
      (fun x hx => by dsimp only [g]; rw [h x hx, smul_zero]) j
  · exact fun j _ => integrable_box t
      ((hg j).frD isFrame j (r := 0) (by simp)).continuous

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Gold
