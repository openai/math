module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Twist

Three of the identities of Orbit:

* `twist_covariant` (`Match.twist_push` for the more precise law)
* `twist_conserved`
* `Placed.twist_iff`

For conservation in vacuum we write the twist pair explicitly using the
pair of Komar potentials (up to normalization). In an adapted chart
the resulting divergence identity immediately says all its derivatives
vanish. This version does not require nondegeneracy of the fiber metric.
Then when nondegenerate, we use the frame of horizontal lifts to express
it instead by the exterior derivative of the connection form. Thus (in
the applications) if one has an axis where the twist pair must vanish,
the metric will be block diagonal after shifting the time and longitude
coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Orbit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped TensorRing.Gen

open Filter Cal EE.Spot
open scoped Matrix

section Calculus

section Det

variable {F : Type} [Field F]

def unit (i : Fin 4) : Pt F := Pi.single i 1

theorem unit_apply (i j : Fin 4) : unit i j = if j = i then (1:F) else 0 :=
  Pi.single_apply i 1 j

def eps (a b : Pt F) (i j : Fin 4) : F :=
  detRows a b (unit i) (unit j)

private theorem dr_expand (a b c d : Pt F) :
    detRows a b c d = ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) * a (σ 0) * b (σ 1) * c (σ 2) * d (σ 3) := by
  rw [detRows, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Fin.prod_univ_four, mul_assoc]
  rfl

private theorem dr_push (J : Ten F) (a b c d : Pt F) :
    detRows (J *ᵥ a) (J *ᵥ b) (J *ᵥ c) (J *ᵥ d) = detRows a b c d * J.det := by
  rw [detRows, detRows, ← Matrix.det_transpose J, ← Matrix.det_mul]
  apply congrArg
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  fin_cases i
  · exact dotProduct_comm (J j) a
  · exact dotProduct_comm (J j) b
  · exact dotProduct_comm (J j) c
  · exact dotProduct_comm (J j) d

private theorem dr_self (a c d : Pt F) : detRows a a c d = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 1) rfl

private theorem dr_rear (a b c : Pt F) : detRows a b c c = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (2 : Fin 4) ≠ 3) rfl

variable [CharZero F]

theorem eps_skew (a b : Pt F) (i j : Fin 4) : eps a b i j = -eps a b j i := by
  let c : Pt F := unit i
  let d : Pt F := unit j
  have : detRows a b (c+d) (c+d) - detRows a b c c - detRows a b d d =
      detRows a b c d + detRows a b d c := by
    simp only [dr_expand, Pi.add_apply]
    tensor_ring
  rw [dr_rear, dr_rear, dr_rear, sub_zero, sub_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

private theorem dr_top (B : BlockMat F) (Y : Fin 2 → Pt F) (c d : Pt F) :
    detRows (∑ k, B 0 k • Y k) (∑ k, B 1 k • Y k) c d =
      B.det * detRows (Y 0) (Y 1) c d := by
  have : detRows (∑ k, B 0 k • Y k) (∑ k, B 1 k • Y k) c d =
      B.det * detRows (Y 0) (Y 1) c d +
      B 0 1 * B 1 0 * detRows (Y 0 + Y 1) (Y 0 + Y 1) c d +
      (B 0 0 - B 0 1) * B 1 0 * detRows (Y 0) (Y 0) c d +
      B 0 1 * (B 1 1 - B 1 0) * detRows (Y 1) (Y 1) c d := by
    simp only [dr_expand, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.det_fin_two]
    tensor_ring
  simpa only [dr_self, mul_zero, add_zero] using this

theorem eps_push (J : Ten F) (B : BlockMat F) (X Y : Fin 2 → Pt F)
    (hx : ∀ k, J *ᵥ X k = ∑ l, B k l • Y l) (i j : Fin 4) :
    eps (X 0) (X 1) i j * J.det =
      B.det * ∑ k, ∑ l, eps (Y 0) (Y 1) k l * J k i * J l j := by
  rw [eps, ← dr_push, hx, hx, dr_top]
  congr 1
  simp only [eps, dr_expand, Matrix.mulVec, dotProduct, unit_apply]
  tensor_ring

omit [CharZero F] in
private theorem det_small {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) F)
    (h : ∀ j, A 0 j = if j = 0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  simp [h]

omit [CharZero F] in
theorem eps_coord (i j : Fin 4) :
    eps (unit 0) (unit 1) i j =
      (if i = 2 then 1 else 0) * (if j = 3 then 1 else 0) -
      (if i = 3 then 1 else 0) * (if j = 2 then (1:F) else 0) := by
  rw [eps, detRows, det_small, det_small, Matrix.det_fin_two]
  · change unit i 2 * unit j 3 - unit i 3 * unit j 2 = _
    simp only [unit_apply, eq_comm (a := i), eq_comm (a := j)]
  · exact fun k => (unit_apply 1 k.succ).trans (by
      rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl]
      simp only [Fin.succ_inj])
  · exact unit_apply 0

end Det

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F]
  {g h : MetricField F} {x : Pt F}

def exterior (g : MetricField F) (X : Pt F → Pt F) (x : Pt F) : Ten F :=
  jacForm g X x - (jacForm g X x)ᵀ

def flux (g : MetricField F) (X : Pt F → Pt F) (x : Pt F) : Ten F :=
  (g x)⁻¹ * exterior g X x * (g x)⁻¹

theorem twist_flux (hg : IsMetricAt g x) (X : DuoField F) (a) :
    twist g X x a = vol g x / 2 *
      ∑ i, ∑ j, eps (X 0 x) (X 1 x) i j * flux g (X a) x i j := by
  change _ * ∑ i, ∑ j, eps (X 0 x) (X 1 x) i j * _ = _
  simp only [flux, exterior, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  tensor_ring! [eps_skew (X 0 x) (X 1 x), hg.isSymm.inv.apply]

theorem twist_generators (hg : IsMetricAt g x) (a) :
    twist g generators x a = vol g x * flux g (generators a) x 2 3 := by
  change _ * ∑ i, ∑ j, eps (unit 0) (unit 1) i j * _ = _
  simp only [eps_coord, flux, exterior, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply]
  tensor_ring! [hg.isSymm.inv.apply]

theorem mulVec_zero_iff {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    {b : Matrix I I F} {v : I → F} (hb : b.det ≠ 0) :
    b *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ hb.isUnit,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · rintro rfl
    exact Matrix.mulVec_zero _

structure Match (g : MetricField F) (X : DuoField F) (h : MetricField F) (Y : DuoField F)
    (f : Pt F → Pt F) (r : F) (B : BlockMat F) (x : Pt F) : Prop where
  here : IsMetricAt g x
  there : IsMetricAt h (f x)
  hereX : ∀ i, niceV (X i) x
  thereY : ∀ i, niceV (Y i) (f x)
  nice : niceV f x
  det : (Jac f x).det ≠ 0
  r_ne : r ≠ 0
  B_det : B.det ≠ 0
  fits : ∀ᶠ y in hood x,
    g y = r • ((Jac f y)ᵀ * h (f y) * Jac f y) ∧
    ∀ i, Jac f y *ᵥ X i y = ∑ j, B i j • Y j (f y)

variable [Laws F F]

namespace Match

variable {X Y : DuoField F} {r : F} {B : BlockMat F} {f : Pt F → Pt F}
  (hm : Match g X h Y f r B x)
include hm

omit hm [LinearOrder F] [IsStrictOrderedRing F] [City F] in
private theorem dv_sum (W : DuoField F) (c : Two F) (hw : ∀ i, niceV (W i) x) (i) :
    dv (fun y => ∑ b, c b • W b y) x i = ∑ b, c b • dv (W b) x i := by
  ext j
  simp only [dv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [D_sum (fun b => (nice_const (c b)).mul (hw b j))]
  exact Finset.sum_congr rfl fun b _ => D_const_mul _ (hw b j) i

omit [City F] in
theorem exterior_pull (a) :
    exterior g (X a) x = ∑ b,
      (r * B a b) • ((Jac f x)ᵀ * exterior h (Y b) (f x) * Jac f x) := by
  let K := fun b z => h z *ᵥ Y b z
  let W := fun b y => (Jac f y)ᵀ *ᵥ K b (f y)
  let c : Two F := fun b => r * B a b
  have hk : ∀ b, niceV (K b) (f x) := fun b => hm.there.nice.mulVec (hm.thereY b)
  have hw : ∀ b, niceV (W b) x :=
    fun b => hm.nice.jac.transpose.mulVec ((hk b).comp hm.nice)
  have eq : (fun y => g y *ᵥ X a y) =ᶠ[hood x] fun y => ∑ b, c b • W b y := by
    filter_upwards [hm.fits] with y hy
    simp only [hy.1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy.2, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Finset.smul_sum, smul_smul, W, K, c]
  ext i j
  change dv (fun y => g y *ᵥ X a y) x i j - dv (fun y => g y *ᵥ X a y) x j i = _
  rw [dv_congr (hm.here.nice.mulVec (hm.hereX a)) eq, dv_sum W c hw, dv_sum W c hw,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, ← mul_sub]
  congr 1
  have dw (l) : dv (W b) x l =
      (dm (fun y => (Jac f y)ᵀ) x l *ᵥ K b (f x)) +
      (Jac f x)ᵀ *ᵥ ∑ m, Jac f x m l • dv (K b) (f x) m := by
    rw [dv_mulVec hm.nice.jac.transpose ((hk b).comp hm.nice) l,
      dv_comp (hk b) hm.nice]
    rfl
  have Bsym (i j k) : dm (fun y => (Jac f y)ᵀ) x i j k =
      dm (fun y => (Jac f y)ᵀ) x j i k := D_comm (hm.nice k) i j
  have A (i j) : exterior h (Y b) (f x) i j = dv (K b) (f x) i j - dv (K b) (f x) j i := rfl
  simp only [dw, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, A]
  tensor_ring [Bsym]

omit [Laws F F] in
private theorem inv_push :
    Jac f x * (g x)⁻¹ * (Jac f x)ᵀ = r⁻¹ • (h (f x))⁻¹ := by
  let : Invertible r := invertibleOfNonzero hm.r_ne
  have dj := hm.det.isUnit
  have dj' : IsUnit (Jac f x)ᵀ.det := by rwa [Matrix.det_transpose]
  rw [(hood_self hm.fits).1, Matrix.inv_smul _ _, invOf_eq_inv, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc (Jac f x),
    Matrix.mul_nonsing_inv _ dj, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ dj',
    Matrix.mul_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  exact (dj'.mul hm.there.det_ne.isUnit).mul dj

theorem flux_push (a) :
    Jac f x * flux g (X a) x * (Jac f x)ᵀ =
      ∑ b, (B a b / r) • flux h (Y b) (f x) := by
  simp only [flux, hm.exterior_pull, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  let T := Jac f x * (g x)⁻¹ * (Jac f x)ᵀ
  calc
    _ = (r * B a b) • (T * exterior h (Y b) (f x) * T) := by
      simp only [T, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      unfold T
      rw [hm.inv_push, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul]
      congr 1
      tensor_ring [show r * r⁻¹ = 1 from mul_inv_cancel₀ hm.r_ne]

theorem twist_push :
    ((Jac f x).det * vol h (f x)) • twist g X x =
      (vol g x * B.det / r) • (B *ᵥ twist h Y (f x)) := by
  ext a
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
    twist_flux hm.here, twist_flux hm.there]
  have e := eps_push _ _ (fun a => X a x) (fun a => Y a (f x)) (hood_self hm.fits).2
  have d (k l) :
      ∑ i, ∑ j, Jac f x k i * Jac f x l j * flux g (X a) x i j =
        ∑ b, B a b / r * flux h (Y b) (f x) k l := by
    have hd := congrArg (fun M => M k l) (hm.flux_push a)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at hd
    rw [← hd]
    tensor_ring
  tensor_ring [e, d]

theorem twist_iff : twist g X x = 0 ↔ twist h Y (f x) = 0 := by
  rw [← smul_eq_zero_iff_right (mul_ne_zero hm.det hm.there.vol_ne), hm.twist_push,
    smul_eq_zero_iff_right (div_ne_zero (mul_ne_zero hm.here.vol_ne hm.B_det) hm.r_ne)]
  exact mulVec_zero_iff hm.B_det

end Match

theorem twist_covariant {X Y : DuoField F} {f : Pt F → Pt F}
    (nf : niceV f x) (df : (Jac f x).det ≠ 0)
    (hg : IsMetricAt g x) (hh : IsMetricAt h (f x))
    (nx : ∀ i, niceV (X i) x) (ny : ∀ i, niceV (Y i) (f x))
    (he : Correspond g X h Y f x) :
    twist g X x = 0 ↔ twist h Y (f x) = 0 := by
  obtain ⟨r, B, hr, hB, hp⟩ := he
  exact (show Match g X h Y f r B x from ⟨hg, hh, nx, ny, nf, df, hr, hB, hp⟩).twist_iff

/-! ### Conservation in a chart with translation action -/

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_generator (a : Fin 2) (x : Pt F) : niceV (generators a) x :=
  niceV.const _

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem dv_generator (a : Fin 2) (x : Pt F) : dv (generators a) x = 0 :=
  dv_const _ _

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Streets F] in
theorem exterior_generator (g : MetricField F) (a : Fin 2) (x : Pt F) (i j : Fin 4) :
    exterior g (generators a) x i j =
      dm g x i j (fib a) - dm g x j i (fib a) := by
  simp only [exterior, Matrix.sub_apply, Matrix.transpose_apply, jacForm,
    generators, Matrix.mulVec_single_one]
  rfl

theorem Adapted.eventually (hg : Adapted g x) :
    ∀ᶠ y in hood x, Adapted g y := by
  filter_upwards [hg.toIsMetricAt.eventually, hood_hood hg.stationary] with y ha hb
  exact ⟨ha, hb⟩

omit [Laws F F] in
theorem Adapted.station (hg : Adapted g x) (a) :
    dm g x (fib a) = 0 :=
  hood_self hg.stationary a

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem Adapted.ddm_zero (hg : Adapted g x) (a i) :
    ddm g x (fib a) i = 0 := by
  rw [ddm_comm hg.nice, ddm,
    dm_congr (nice_dm hg.nice _) (g := fun _ => 0)
      (hg.stationary.mono fun _ h => h a), dm_const, Pi.zero_apply]

def charge (g : MetricField F) (X : Pt F → Pt F) (x : Pt F) : Ten F :=
  vol g x • flux g X x

variable {X : Pt F → Pt F}

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_exterior (hg : IsMetricAt g x) (hx : niceV X x) :
    niceM (exterior g X) x := by
  have hn : niceM (jacForm g X) x := (hg.nice.mulVec hx).jac.transpose
  exact hn.sub hn.transpose

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_flux (hg : IsMetricAt g x) (hx : niceV X x) : niceM (flux g X) x := by
  have hi := hg.nice.inv hg.det_ne
  exact (hi.mul (nice_exterior hg hx)).mul hi

theorem nice_charge (hg : IsMetricAt g x) (hx : niceV X x) : niceM (charge g X) x :=
  fun i j => hg.nice_vol.mul (nice_flux hg hx i j)

omit [Laws F F] in
theorem flux_skew (hg : IsMetricAt g x) (i j) : flux g X x i j = -flux g X x j i := by
  simp only [flux, exterior, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  tensor_ring! [hg.isSymm.inv.apply]

theorem dm_charge_skew (hg : IsMetricAt g x) (hx : niceV X x) (i j k) :
    dm (charge g X) x i j k = -dm (charge g X) x i k j := by
  have hn := nice_charge hg hx
  have he : (fun y => charge g X y j k) =ᶠ[hood x] fun y => -charge g X y k j := by
    filter_upwards [hg.eventually] with y hy
    simp only [charge, Matrix.smul_apply, smul_eq_mul]
    rw [flux_skew hy, mul_neg]
  exact (D_congr (hn j k) he i).trans (D_neg (hn k j) i)

variable [Algebra ℚ F]

theorem Adapted.dm_charge (hg : Adapted g x) (a b) :
    dm (charge g (generators a)) x (fib b) = 0 := by
  have hv : D (fib b) (vol g) x = 0 := by
    rw [hg.toIsMetricAt.isVolumeAt.D_eq, hg.station]
    simp [EE.linVol, EE.pair]
  have hi := hg.nice.inv hg.det_ne
  have ei : dm (fun y => (g y)⁻¹) x (fib b) = 0 := by
    rw [dm_inv hg.nice hg.det_ne, hg.station]
    simp [EE.linInv, EE.raise]
  have he := nice_exterior hg.toIsMetricAt (nice_generator a x)
  have ee : dm (exterior g (generators a)) x (fib b) = 0 := by
    ext i j
    rw [dm_apply]
    simp only [exterior_generator, Matrix.zero_apply]
    rw [D_sub (nice_dm hg.nice i j _) (nice_dm hg.nice j i _)]
    change ddm g x _ _ _ _ - ddm g x _ _ _ _ = _
    rw [hg.ddm_zero, hg.ddm_zero, Matrix.zero_apply, Matrix.zero_apply, sub_self]
  unfold charge
  rw [dm_smul hg.toIsMetricAt.nice_vol (nice_flux hg.toIsMetricAt (nice_generator a x)), hv]
  unfold flux
  rw [dm_mul (hi.mul he) hi, dm_mul hi he, ee, ei]
  simp

omit [Streets F] [Spots F F] [City F] [Laws F F] in
theorem half_eq : (EE.half:F) = 1 / 2 :=
  (eq_div_iff (by norm_num : (2:F) ≠ 0)).mpr ((mul_comm ..).trans EE.two_mul_half)

omit [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Streets F] [Spots F F]
  [Laws F F] in
theorem generators_apply (a : Fin 2) (x : Pt F) (i) :
    generators a x i = if i = fib a then 1 else 0 :=
  unit_apply _ _

private theorem komar_charge (hg : IsMetricAt g x) (a) :
    komar (vol g) g (generators a) x = (-2:F) • charge g (generators a) x := by
  have dg (i j k) : dm g x i j k = dm g x i k j :=
    (dm_isSymm hg.nice hg.eventually_isSymm i).apply k j
  ext i j
  simp only [komar, EE.komar, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, nablaVec, EE.nablaVec, dv_generator,
    Pi.zero_apply, zero_add, generators_apply, christ, EE.christ, half_eq, charge, flux,
    exterior_generator]
  tensor_ring! [dg, hg.isSymm.inv.apply]

private theorem Adapted.boundary_zero (hg : Adapted g x) (a) :
    boundary (vol g) g (lieCov (generators a) g) x = 0 := by
  have he : lieCov (generators a) g =ᶠ[hood x] fun _ => 0 := by
    filter_upwards [hg.stationary] with y hy
    ext i j
    simp [lieCov, EE.lieCov, dv_generator, generators_apply, hy]
  rw [← (boundary_linear _ _).congr (niceM.const _) he.symm, (boundary_linear _ _).zero]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
private theorem no_density {Λ : F} (he : ricci g x = Λ • g x) :
    ∃ Λ' : F, density Λ' (vol g) g x = 0 := by
  refine ⟨EE.half * scalar g x - Λ, ?_⟩
  have e : einstein (EE.half * scalar g x - Λ) g x = 0 := by
    change ricci g x + (EE.half * scalar g x - Λ - EE.half * scalar g x) • g x = 0
    rw [he, ← add_smul]
    ring_nf
    simp
  unfold density EE.density
  unfold einstein at e
  rw [e]
  simp [EE.raise]

omit [Streets F] [Spots F F] [City F] [Laws F F] [Algebra ℚ F] in
private theorem two_vertical {a : Fin 2} {Q : Fin 4 → Ten F}
    (s : ∀ i j k, Q i j k = -Q i k j)
    (st : ∀ b, Q (fib b) = 0)
    (div : ∀ j, j ≠ fib a → ∑ i, Q i i j = 0)
    (i) : Q i 2 3 = 0 := by
  have h0 : Q 0 = 0 := st 0
  have h1 : Q 1 = 0 := st 1
  have d2 := div 2 (by fin_cases a <;> decide)
  have d3 := div 3 (by fin_cases a <;> decide)
  simp only [Fin.sum_univ_four, h0, h1, Matrix.zero_apply, zero_add] at d2 d3
  have c2 : Q 2 2 3 = 0 := by linarith only [d3, s 3 3 3]
  have c3 : Q 3 2 3 = 0 := by linarith only [d2, s 2 2 2, s 3 2 3]
  fin_cases i
  · exact congrArg (fun m => m 2 3) h0
  · exact congrArg (fun m => m 2 3) h1
  · exact c2
  · exact c3

theorem twist_conserved [EE.Theory] (hg : Adapted g x) {Λ : F}
    (hr : ricci g x = Λ • g x) (i a) :
    D i (fun y => twist g generators y a) x = 0 := by
  let X := generators (F := F) a
  have hn := nice_generator a x
  have hc := nice_charge hg.toIsMetricAt hn
  have eq : komar (vol g) g X =ᶠ[hood x] fun y => (-2:F) • charge g X y := by
    filter_upwards [hg.toIsMetricAt.eventually] with y hy
    exact komar_charge hy _
  obtain ⟨Λ', hd⟩ := no_density hr
  have div (j : Fin 4) (hj : j ≠ fib a) :
      ∑ i, dm (charge g X) x i i j = 0 := by
    have ns : niceM (fun y => (-2:F) • charge g (generators a) y) x :=
      fun i j => (nice_const _).mul (hc i j)
    have h := hg.toIsMetricAt.boundary_lie Λ' hg.toIsMetricAt.isVolumeAt hn j
    rw [hg.boundary_zero, hd, Matrix.zero_mulVec, generators_apply, ite_eq_right hj,
      ← dm_congr ns eq.symm, dm_const_smul _ hc] at h
    simp only [Pi.zero_apply, mul_zero, sub_zero, zero_add, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have tw : (fun y => twist g generators y a) =ᶠ[hood x] fun y => charge g X y 2 3 := by
    filter_upwards [hg.toIsMetricAt.eventually] with y hy
    exact twist_generators hy _
  rw [← D_congr (hc 2 3) tw.symm]
  exact two_vertical (dm_charge_skew hg.toIsMetricAt hn) (hg.dm_charge a) div i

end Calculus

/-! ### Four-by-four block matrices -/

def cases4 {motive : Fin 4 → Sort*}
    (fiber : ∀ i, motive (fib i)) (base : ∀ i, motive (bas i)) (i) : motive i :=
  Fin.addCases (m := 2) (n := 2) (motive := motive) fiber base i

def combine {α : Type} (a b : Fin 2 → α) (i : Fin 4) : α :=
  cases4 (motive := fun _ => α) a b i

theorem combine_fib {α : Type} (a b : Fin 2 → α) (i) :
    combine a b (fib i) = a i :=
  @Fin.addCases_left 2 2 (fun _ => α) a b i

theorem combine_bas {α : Type} (a b : Fin 2 → α) (i) :
    combine a b (bas i) = b i :=
  @Fin.addCases_right 2 2 (fun _ => α) a b i

theorem fib_inj : Function.Injective fib := by decide
theorem bas_inj : Function.Injective bas := by decide
theorem fib_ne_bas : ∀ i j, fib i ≠ bas j := by decide

theorem sum4 {M : Type} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ i, f i = ∑ i, f (fib i) + ∑ i, f (bas i) :=
  Fin.sum_univ_add (a := 2) (b := 2) f

section Block

variable {F : Type}

def block (a b c d : BlockMat F) : Ten F :=
  Matrix.of fun i j => combine (fun k => combine (a k) (b k) j)
    (fun k => combine (c k) (d k) j) i

variable (a b c d : BlockMat F)

theorem block_ff : (block a b c d).submatrix fib fib = a := by
  ext; simp only [block, Matrix.submatrix_apply, Matrix.of_apply, combine_fib]

theorem block_fb : (block a b c d).submatrix fib bas = b := by
  ext; simp only [block, Matrix.submatrix_apply, Matrix.of_apply, combine_fib, combine_bas]

theorem block_bf : (block a b c d).submatrix bas fib = c := by
  ext; simp only [block, Matrix.submatrix_apply, Matrix.of_apply, combine_fib, combine_bas]

theorem block_bb : (block a b c d).submatrix bas bas = d := by
  ext; simp only [block, Matrix.submatrix_apply, Matrix.of_apply, combine_bas]

theorem block_ext {m n : Ten F}
    (a : m.submatrix fib fib = n.submatrix fib fib) (b : m.submatrix fib bas = n.submatrix fib bas)
    (c : m.submatrix bas fib = n.submatrix bas fib) (d : m.submatrix bas bas = n.submatrix bas bas) :
    m = n := by
  ext i j
  cases i using cases4 <;> cases j using cases4 <;> rename_i i j
  · exact congrArg (fun m => m i j) a
  · exact congrArg (fun m => m i j) b
  · exact congrArg (fun m => m i j) c
  · exact congrArg (fun m => m i j) d

theorem block_eta (m : Ten F) :
    block (m.submatrix fib fib) (m.submatrix fib bas)
      (m.submatrix bas fib) (m.submatrix bas bas) = m :=
  block_ext (block_ff ..) (block_fb ..) (block_bf ..) (block_bb ..)

theorem transpose_block : (block a b c d)ᵀ = block aᵀ cᵀ bᵀ dᵀ := by
  apply block_ext <;> simp only [← Matrix.transpose_submatrix,
    block_ff, block_fb, block_bf, block_bb]

variable [Field F]

theorem block_one : block (1 : BlockMat F) 0 0 1 = 1 := by
  apply block_ext
  · rw [block_ff, Matrix.submatrix_one _ fib_inj]
  · rw [block_fb]
    ext
    simp only [Matrix.zero_apply, Matrix.submatrix_apply, Matrix.one_apply, ite_eq_right (fib_ne_bas _ _)]
  · rw [block_bf]
    ext
    simp only [Matrix.zero_apply, Matrix.submatrix_apply, Matrix.one_apply,
      ite_eq_right (fib_ne_bas _ _).symm]
  · rw [block_bb, Matrix.submatrix_one _ bas_inj]

theorem split_mul {I J M N : Type} (m : Matrix I (Fin 4) F) (n : Matrix (Fin 4) J F)
    (r : M → I) (c : N → J) :
    (m * n).submatrix r c = m.submatrix r fib * n.submatrix fib c +
      m.submatrix r bas * n.submatrix bas c := by
  ext i j
  exact sum4 (fun k => m (r i) k * n k (c j))

theorem block_mul (e f g h : BlockMat F) :
    block a b c d * block e f g h =
      block (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply block_ext <;> simp only [split_mul, block_ff, block_fb, block_bf, block_bb]

/-- The matrix for a change of frame, by a vertical shift depending on
the horizontal input. -/
def shear (P : BlockMat F) : Ten F := block 1 P 0 1

theorem shear_mul (P Q : BlockMat F) : shear P * shear Q = shear (Q+P) := by
  simp [shear, block_mul]

theorem shear_unit (P : BlockMat F) : IsUnit (shear P).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨⟨shear P, shear (-P), ?_, ?_⟩, rfl⟩
  · rw [shear_mul, neg_add_cancel, shear, block_one]
  · rw [shear_mul, add_neg_cancel, shear, block_one]

def frame (m : Ten F) : Ten F := shear (-slide m)

/-- Matrix after setting the mixed term to zero while preserving
the fiber and base metrics. -/
def splitForm (m : Ten F) : Ten F := block (gram m) 0 0 (base m)

theorem slide_eq {m : Ten F} (hd : (gram m).det ≠ 0) :
    gram m * slide m = mixed m := by
  rw [slide, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.one_mul]

theorem mul_frame {m : Ten F} (hs : m.IsSymm) (hd : (gram m).det ≠ 0) :
    m * frame m = block (gram m) 0 (mixed m)ᵀ (base m) := by
  conv_lhs => lhs; rw [← block_eta m]
  change block (gram m) (mixed m) _ _ * _ = _
  have : m.submatrix bas fib = (mixed m)ᵀ := by
    rw [mixed, Matrix.transpose_submatrix, hs.eq]
  simp only [this, frame, shear, block_mul, mul_one, mul_zero, add_zero, mul_neg, slide_eq hd,
    neg_add_cancel]
  rw [base, neg_add_eq_sub]

theorem frame_pull {m : Ten F} (hs : m.IsSymm) (hd : (gram m).det ≠ 0) :
    (frame m)ᵀ * m * frame m = splitForm m := by
  have hx : (slide m)ᵀ * gram m = (mixed m)ᵀ := by
    have := hs.submatrix fib
    change (gram m).IsSymm at this
    rw [← slide_eq hd, Matrix.transpose_mul, this.eq]
  rw [Matrix.mul_assoc, mul_frame hs hd]
  simp [frame, shear, transpose_block, block_mul, hx, splitForm]

end Block

namespace Placed

variable {F : Type} [Field F] [LinearOrder F] [Streets F] [Spots F F]
  {g : MetricField F} {x : Pt F} (hg : Placed g x)
include hg

theorem nice_gram : niceM (gram ∘ g) x :=
  fun i j => hg.nice (fib i) (fib j)

theorem nice_mixed : niceM (mixed ∘ g) x :=
  fun i j => hg.nice (fib i) (bas j)

theorem gram_ne : (gram (g x)).det ≠ 0 := hg.gram_neg.ne
theorem base_ne : (base (g x)).det ≠ 0 := hg.base_pos.ne'

variable [Laws F F]

theorem nice_slide : niceM (slide ∘ g) x :=
  (hg.nice_gram.inv hg.gram_ne).mul hg.nice_mixed

theorem nice_base : niceM (base ∘ g) x :=
  niceM.sub (fun i j => hg.nice (bas i) (bas j))
    (hg.nice_mixed.transpose.mul hg.nice_slide)

variable [IsStrictOrderedRing F] [City F]

theorem eventually : ∀ᶠ y in hood x, Placed g y := by
  filter_upwards [hg.toAdapted.eventually,
    hg.nice_gram.det.neg.eventually_pos (neg_pos.mpr hg.gram_neg),
    hg.nice_base.det.eventually_pos hg.base_pos,
    (hg.nice_base 1 1).eventually_pos hg.ss] with y h p q r
  exact ⟨h, neg_pos.mp p, q, r⟩

theorem mixed_deriv (i) :
    dm (mixed ∘ g) x i =
      dm (gram ∘ g) x i * slide (g x) + gram (g x) * dm (slide ∘ g) x i := by
  rw [dm_congr hg.nice_mixed (hg.eventually.mono fun _ h => (slide_eq h.gram_ne).symm)]
  exact dm_mul hg.nice_gram hg.nice_slide _

theorem horizontal (a i j) :
    EE.pull (frame (g x)) (jacForm g (generators a) x) (bas i) (bas j) =
      (gram (g x) * dm (slide ∘ g) x (bas i)) a j := by
  have e (k l) : jacForm g (generators a) x k l = dm g x k (fib a) l := by
    simp only [jacForm, generators, Matrix.mulVec_single_one]
    exact (dm_isSymm hg.nice hg.eventually_isSymm k).apply (fib a) l
  have row (l) :
      ((frame (g x))ᵀ * jacForm g (generators a) x) (bas i) l =
        dm g x (bas i) (fib a) l := by
    rw [Matrix.mul_apply, sum4]
    simp [e, hg.station, frame, shear, block, combine_bas, Matrix.one_apply]
  have foot :
      dm g x (bas i) (fib a) (bas j) =
        (dm (gram ∘ g) x (bas i) * slide (g x)) a j +
        (gram (g x) * dm (slide ∘ g) x (bas i)) a j :=
    congrArg (fun m => m a j) (hg.mixed_deriv (bas i))
  rw [EE.pull, Matrix.mul_apply, sum4]
  simp only [row]
  simp only [frame, shear, block, Matrix.of_apply, combine_bas, combine_fib, Matrix.one_apply,
    Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [foot]
  exact neg_add_cancel_left _ _

omit [Laws F F] in
theorem lower_flux (X) :
    (EE.pull (frame (g x)) (exterior g X x)).submatrix bas bas =
      (base (g x))ᵀ * (flux g X x).submatrix bas bas * base (g x) := by
  have hx : exterior g X x = (g x)ᵀ * flux g X x * g x := by
    rw [flux, hg.toIsMetricAt.isSymm.eq, Matrix.mul_assoc, Matrix.mul_assoc _ _ (g x),
        Matrix.nonsing_inv_mul _ hg.det_ne.isUnit, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hg.det_ne.isUnit, Matrix.one_mul]
  rw [EE.pull, hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
    Matrix.mul_assoc _ (g x) _, mul_frame hg.toIsMetricAt.isSymm hg.gram_ne]
  simp [split_mul, transpose_block, block_bf, block_fb, block_bb]

omit hg [Streets F] [Spots F F] [City F] [Laws F F] in
private theorem lower2 (b h : BlockMat F) (hs : ∀ i j, h i j = -h j i) :
    (bᵀ * h * b) 0 1 = b.det * h 0 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.det_fin_two]
  tensor_ring [hs]

theorem shape_twist (a) :
    (base (g x)).det * twist g generators x a =
      vol g x * (gram (g x) *ᵥ fun k =>
        dm (slide ∘ g) x 2 k 1 - dm (slide ∘ g) x 3 k 0) a := by
  rw [twist_generators hg.toIsMetricAt, mul_left_comm]
  congr 1
  calc
    _ = ((base (g x))ᵀ * (flux g (generators a) x).submatrix bas bas * base (g x)) 0 1 :=
      (lower2 _ _ (fun i j => flux_skew hg.toIsMetricAt (bas i) (bas j))).symm
    _ = EE.pull (frame (g x)) (jacForm g (generators a) x) (bas 0) (bas 1) -
        EE.pull (frame (g x)) (jacForm g (generators a) x) (bas 1) (bas 0) := by
      rw [← hg.lower_flux]
      simp only [EE.pull, exterior, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.transpose_apply]
      tensor_ring!
    _ = _ := by
      rw [hg.horizontal, hg.horizontal]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rfl

theorem twist_iff : twist g generators x = 0 ↔ Circular g x := by
  rw [← smul_eq_zero_iff_right hg.base_ne]
  let c := fun k => dm (slide ∘ g) x 2 k 1 - dm (slide ∘ g) x 3 k 0
  have he : (base (g x)).det • twist g generators x = vol g x • (gram (g x) *ᵥ c) :=
    funext hg.shape_twist
  rw [he, smul_eq_zero_iff_right hg.toIsMetricAt.vol_ne, mulVec_zero_iff hg.gram_ne,
    funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

end Placed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Orbit
