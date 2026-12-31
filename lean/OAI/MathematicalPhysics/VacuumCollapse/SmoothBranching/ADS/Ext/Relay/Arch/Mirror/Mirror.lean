module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Retracing the meridian

A circularity calculation. At a point of zero twist, any trajectory
has a mirror partner, instantaneously. We prove this as a Hamiltonian
transformation on a horizontal distribution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror

set_option autoImplicit false
@[expose] public section
noncomputable section

open ZoomCalc DSL Geod AxK Matrix Filter

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring
set_option linter.unusedSectionVars false

variable [Zoom]

abbrev Pair := KV 2

def M (x : K4) : KMat 4 2 :=
  of fun i j => if j = 0 then dt i else axis x i

def rotator (a : Pair) := rotM (a 1)

def act (a : Pair) (x : K4) : K4 := rotator a *ᵥ x + (a 0) • dt

variable [AxK.Theory] [ArcTheory]

theorem M_apply (x : K4) (a : Pair) :
    M x *ᵥ a = a 0 • dt + a 1 • axis x := by
  ext i
  simp [M, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem holM {x : K4} : HolAt M x := by
  rw [holAt_matrix_iffZ]
  intro i j
  unfold M
  by_cases h : j = 0
  · simp only [of_apply, ite_eq_left h]; exact .const _
  · simp only [of_apply, ite_eq_right h]; exact hol_axis.atZ_of_univ.apply i

theorem rotator_dt (a : Pair) : rotator a *ᵥ dt = dt := by
  rw [rotator, rotM_mulVec]
  simp [dt, rot, vec4]

theorem rotator_axis (a : Pair) (x : K4) :
    rotator a *ᵥ axis x = axis (rotator a *ᵥ x) := by
  rw [rotator, rotM_mulVec, rotM_mulVec]
  simp [axis, rot, vec4, sub_eq_add_neg, add_comm]

theorem ortho (a : Pair) : (rotator a)ᵀ * rotator a = 1 := by
  rw [rotator, transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

@[simp] theorem rotator_zero : rotator 0 = 1 := rotM_zero

theorem act_eq (a : Pair) (x : K4) :
    act a x = shiftT (a 0) (rot (a 1) x) := by
  rw [act, rotator, rotM_mulVec, shiftT_eq_add_smul]

@[simp] theorem act_zero (x : K4) : act 0 x = x := by simp [act]

theorem equiv_M (a : Pair) (x : K4) :
    M (act a x) = rotator a * M x := by
  have e : axis (act a x) = axis (rotator a *ᵥ x) := by simp [act, axis, dt, vec4]
  rw [ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, M_apply, M_apply, mulVec_add, mulVec_smul, mulVec_smul,
    rotator_axis, rotator_dt, e]

theorem holRot {a : Pair} : HolAt rotator a :=
  ((hol_rotM _).at_disc mem_disc_self).comp (HolAt.id.apply 1)

/-- Derivative of the rotation matrix, on a vector. -/
theorem diff_rotator (a b : Pair) (x : K4) :
    difZ rotator a b *ᵥ x = (b 1) • (rotator a *ᵥ axis x) := by
  have h : HolAt (fun t => rot t x) (a 1) := by
    simp_rw [← rotM_mulVec]
    exact ((hol_rotM _).at_disc mem_disc_self).mulVecZ (.const x)
  have l := (holRot.hasDifZ b (x := a)).mulVecZ (.const x)
  rw [mulVec_zero, add_zero] at l
  have r := ((HasDifZ.id (x := a) (v := b)).apply 1).comp h
  rw [h.difZ_eq_smul, difZ_rot] at r
  rw [rotator_axis, rotator, rotM_mulVec]
  apply l.uniq
  simpa only [rotator, rotM_mulVec] using r

theorem act_diff {T : Type} [Add T] [SMul K T] {a : T → Pair} {x : T → K4}
    {t v : T} {b : Pair} {u : K4}
    (ha : HasDifZ a t v b) (hx : HasDifZ x t v u) :
    HasDifZ (fun p => act (a p) (x p)) t v (rotator (a t) *ᵥ (u + M (x t) *ᵥ b)) := by
  refine (((ha.comp holRot).mulVecZ hx).add
    ((ha.apply 0).smul (.const dt))).congr_value ?_
  rw [diff_rotator, M_apply, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
    rotator_dt, smul_zero, add_zero]
  abel

def axialLin : K4 →ₗ[K] K4 where
  toFun := axis
  map_add' x y := by
    funext i
    fin_cases i <;> simp [axis, vec4, add_comm]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [axis, vec4]

theorem M_has (x v : K4) (a : Pair) :
    HasDifZ (fun y => M y *ᵥ a) x v (a 1 • axis v) := by
  simp_rw [M_apply]
  have h := (HasDifZ.id (x := x) (v := v)).linear axialLin
  simpa only [zero_add] using!
    (HasDifZ.const (a 0 • dt)).add (h.const_smul (a 1))

def dual (g : Background K) (x : K4) : KMat 2 4 := (M x)ᵀ * g x
def gram (g : Background K) (x : K4) := dual g x * M x

/-- Mechanical connection of the two symmetries. -/
def form (g : Background K) (x : K4) := (gram g x)⁻¹ * dual g x

/-- Hypotheses through a neighborhood; no twist condition yet. -/
structure Point (g : Background K) (x : K4) : Prop where
  regular : (g x).det ≠ 0
  symm : (g x).IsSymm
  gram_ne : (gram g x).det ≠ 0
  hol_after (a : Pair) : HolAt g (act a x)
  equiv (a : Pair) : g (act a x) = rotator a * g x * (rotator a)ᵀ

namespace Point

variable {g : Background K} {x : K4}

theorem hol (p : Point g x) : HolAt g x := by simpa using p.hol_after 0

theorem dual_hol (p : Point g x) : HolAt (dual g) x :=
  holM.transposeZ.matMulZ p.hol

theorem gram_hol (p : Point g x) : HolAt (gram g) x :=
  p.dual_hol.matMulZ holM

theorem form_hol (p : Point g x) : HolAt (form g) x :=
  (p.gram_hol.matrix_invZ p.gram_ne).matMulZ p.dual_hol

theorem form_M (p : Point g x) : form g x * M x = 1 := by
  rw [form, Matrix.mul_assoc]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.gram_ne)

theorem gram_form (p : Point g x) : gram g x * form g x = dual g x := by
  rw [form, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.gram_ne),
    Matrix.one_mul]

theorem form_act (p : Point g x) (a : Pair) :
    form g (act a x) * rotator a = form g x := by
  have d : dual g (act a x) * rotator a = dual g x := by
    rw [dual, equiv_M, transpose_mul, p.equiv]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc (rotator a * g x),
      ortho, Matrix.mul_one, ← Matrix.mul_assoc _ (rotator a), ortho, Matrix.one_mul]
    rfl
  have e : gram g (act a x) = gram g x := by
    rw [gram, equiv_M, ← Matrix.mul_assoc, d]
    rfl
  rw [form, e, Matrix.mul_assoc, d]
  rfl

/-- Form derivative in vertical direction. -/
theorem form_vert (p : Point g x) (a : Pair) (v : K4) :
    difZ (form g) x (M x *ᵥ a) *ᵥ v + form g x *ᵥ (a 1 • axis v) = 0 := by
  have d := act_diff (HasDifZ.id (x := 0) (v := a)) (.const x)
  rw [rotator_zero, one_mulVec, zero_add] at d
  have h : HolAt (form g) (act 0 x) := by rw [act_zero]; exact p.form_hol
  have e := (d.comp h).mulVecZ ((holRot.hasDifZ _).mulVecZ (.const v))
  rw [act_zero, mulVec_zero, add_zero, diff_rotator, rotator_zero,
    one_mulVec, one_mulVec] at e
  apply e.uniq
  simp_rw [mulVec_mulVec, p.form_act]
  exact .const _

end Point

structure Clear (g : Background K) (x : K4) : Prop where
  point : Point g x
  near : ∀ᶠ y in nhdsZ x, Point g y
  twist (u v : K4) : dual g x *ᵥ u = 0 → dual g x *ᵥ v = 0 →
    difZ (dual g) x u *ᵥ v = difZ (dual g) x v *ᵥ u

variable {g : Background K} {x : K4}

namespace Clear

theorem vert (p : Clear g x) (a : Pair) (v : K4) :
    difZ (form g) x v *ᵥ (M x *ᵥ a) = difZ (form g) x (M x *ᵥ a) *ᵥ v := by
  apply add_right_cancel (b := form g x *ᵥ (a 1 • axis v))
  rw [p.point.form_vert]
  apply ((p.point.form_hol.hasDifZ v).mulVecZ (M_has x v a)).uniq
  refine (HasDifZ.const a).congr ?_
  filter_upwards [p.near] with y hy
  rw [mulVec_mulVec, hy.form_M, one_mulVec]

theorem lower (p : Clear g x) (u v : K4) (v₀ : form g x *ᵥ v = 0) :
    gram g x *ᵥ (difZ (form g) x u *ᵥ v) = difZ (dual g) x u *ᵥ v := by
  have d := (p.point.gram_hol.hasDifZ u).matMulZ (p.point.form_hol.hasDifZ u)
  have e := d.uniq ((p.point.dual_hol.hasDifZ u).congr
    (p.near.mono fun y hy => hy.gram_form.symm))
  rw [← e, add_mulVec, ← mulVec_mulVec, v₀, mulVec_zero, zero_add,
    mulVec_mulVec]

theorem horizontal (p : Clear g x) (u v : K4)
    (hu : form g x *ᵥ u = 0) (hv : form g x *ᵥ v = 0) :
    difZ (form g) x u *ᵥ v = difZ (form g) x v *ᵥ u := by
  have d (w) (hw : form g x *ᵥ w = 0) : dual g x *ᵥ w = 0 := by
    rw [← p.point.gram_form, ← mulVec_mulVec, hw, mulVec_zero]
  have e := p.twist u v (d u hu) (d v hv)
  rw [← p.lower u v hv, ← p.lower v u hu] at e
  have e := congrArg ((gram g x)⁻¹ *ᵥ ·) e
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.point.gram_ne), Matrix.one_mul] using e

theorem closed (p : Clear g x) (u v : K4) :
    difZ (form g) x u *ᵥ v = difZ (form g) x v *ᵥ u := by
  have d (w) : form g x *ᵥ (w - M x *ᵥ (form g x *ᵥ w)) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, p.point.form_M, one_mulVec, sub_self]
  have e := p.horizontal _ _ (d u) (d v)
  rw [p.point.form_hol.difZ_dir_sub, sub_mulVec, ← p.vert,
    mulVec_sub (difZ _ _ (_ - _)), sub_left_inj,
    p.point.form_hol.difZ_dir_sub, sub_mulVec, mulVec_sub, p.vert, sub_left_inj] at e
  exact e

end Clear

/-! ## The lifted transformation -/

def slope (g : Background K) (x : K4) := (-2 : K) • form g x

def reflectM (g : Background K) (x : K4) := 1 + M x * slope g x

abbrev Bundle := Phase K × Pair

def reflected (g : Background K) (z : Bundle) : Phase K :=
  (act z.2 z.1.1, rotator z.2 *ᵥ ((reflectM g z.1.1)ᵀ *ᵥ z.1.2))

def push (z : Bundle) (v : K4) (a : Pair) :=
  rotator z.2 *ᵥ (v + M z.1.1 *ᵥ a)

variable {z : Bundle}

namespace Point

theorem slope_hol (p : Point g x) : HolAt (slope g) x :=
  (HolAt.const _).smul p.form_hol

theorem refl_hol (p : Point g x) : HolAt (reflectM g) x :=
  (HolAt.const _).add (holM.matMulZ p.slope_hol)

theorem reflected_hol (p : Point g z.1.1) : HolAt (reflected g) z := by
  have h := HolAt.id (x := z)
  have r := holRot.comp h.snd
  exact ((r.mulVecZ h.fst.fst).add ((h.snd.apply 0).smul (.const dt))).pair
    (r.mulVecZ
      ((p.refl_hol.comp (f := fun z : Bundle => z.1.1) h.fst.fst).transposeZ.mulVecZ h.fst.snd))

theorem push_fst (p : Point g z.1.1) (v : Bundle) :
    (difZ (reflected g) z v).1 = push z v.1.1 v.2 :=
  by
    have i := HasDifZ.id (x := z) (v := v)
    have d := act_diff i.snd i.fst.fst
    exact (p.reflected_hol.hasDifZ v).fst.uniq d

theorem adjoint (p : Point g x) :
    g x * reflectM g x = (reflectM g x)ᵀ * g x := by
  have e : (gram g x).IsSymm := by
    unfold Matrix.IsSymm gram dual
    rw [transpose_mul, transpose_mul, transpose_transpose, p.symm, Matrix.mul_assoc]
  simp only [reflectM, transpose_add, transpose_one, Matrix.mul_add, Matrix.add_mul,
    slope, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [form, dual, transpose_mul, e.inv.eq, p.symm.eq, transpose_transpose, Matrix.mul_assoc]

theorem reflect_apply (p : Point g x) (v : K4) (a : Pair) :
    reflectM g x *ᵥ (v + M x *ᵥ a) = v - M x *ᵥ (a - slope g x *ᵥ v) := by
  have e : slope g x *ᵥ (M x *ᵥ a) = (-2 : K) • a := by
    rw [mulVec_mulVec, slope, Matrix.smul_mul, p.form_M, smul_mulVec, one_mulVec]
  rw [reflectM, add_mulVec, one_mulVec, ← mulVec_mulVec,
    mulVec_add (slope g x), e, mulVec_add, mulVec_smul, mulVec_sub, neg_smul, two_smul K]
  abel

theorem push_pair (p : Point g z.1.1) (v : K4) (a : Pair) :
    (reflected g z).2 ⬝ᵥ push z v a =
    z.1.2 ⬝ᵥ (v - M z.1.1 *ᵥ (a - slope g z.1.1 *ᵥ v)) := by
  unfold reflected push
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ortho, one_mulVec,
    mulVec_transpose, ← dotProduct_mulVec, p.reflect_apply]

theorem regular_after (p : Point g x) (a : Pair) : (g (act a x)).det ≠ 0 := by
  rw [p.equiv, det_mul, det_transpose, det_mul, rotator, det_rotM, one_mul, mul_one]
  exact p.regular

theorem symm_after (p : Point g x) (a : Pair) : (g (act a x)).IsSymm := by
  unfold Matrix.IsSymm
  rw [p.equiv, transpose_mul, transpose_mul, transpose_transpose, p.symm, Matrix.mul_assoc]

theorem velocity (p : Point g z.1.1) :
    Geod.vel g (reflected g z) =
    push z (Geod.vel g z.1) (slope g z.1.1 *ᵥ Geod.vel g z.1) := by
  let v := Geod.vel g z.1
  have e : g z.1.1 *ᵥ v = -z.1.2 := by
    unfold v
    rw [Geod.vel, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.regular), one_mulVec]
  let w := push z v (slope g z.1.1 *ᵥ v)
  have ew : w = rotator z.2 *ᵥ (reflectM g z.1.1 *ᵥ v) := by
    rw [reflectM, add_mulVec, one_mulVec, ← mulVec_mulVec]; rfl
  have i : g (reflected g z).1 *ᵥ w = -(reflected g z).2 := by
    unfold reflected
    rw [p.equiv, ew, mulVec_mulVec, Matrix.mul_assoc _ _ (rotator z.2), ortho,
      Matrix.mul_one, ← mulVec_mulVec, mulVec_mulVec _ (g _), p.adjoint,
      ← mulVec_mulVec, e, mulVec_neg, mulVec_neg]
  have h : IsUnit (g (reflected g z).1).det :=
    isUnit_iff_ne_zero.mpr (p.regular_after _)
  rw [Geod.vel, ← mulVec_neg, ← i, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]

theorem energy_eq (p : Point g z.1.1) : energy g (reflected g z) = energy g z.1 := by
  rw [energy, energy, p.velocity, p.push_pair, sub_self, mulVec_zero, sub_zero]

end Point

def hor (g : Background K) (x : K4) (v : Phase K) : Bundle :=
  (v, slope g x *ᵥ v.1)

namespace Clear

theorem near_bundle (p : Clear g z.1.1) : ∀ᶠ y in nhdsZ z, Point g y.1.1 :=
  (HolAt.id (x := z)).fst.fst.contAtZ.tendsto.eventually p.near

theorem slope_closed (p : Clear g x) (u v : K4) :
    difZ (slope g) x u *ᵥ v = difZ (slope g) x v *ᵥ u := by
  unfold slope
  rw [p.point.form_hol.difZ_const_smul, p.point.form_hol.difZ_const_smul,
    smul_mulVec, smul_mulVec, p.closed]

/-- Differentiate the pullback of p dx on the bundle, holding both variations
fixed. Evaluated when the second direction is horizontal. -/
theorem cov (p : Clear g z.1.1) (v w : Bundle) (hw : w.2 = slope g z.1.1 *ᵥ w.1.1) :
    (difZ (reflected g) z v).2 ⬝ᵥ (difZ (reflected g) z w).1 +
      (reflected g z).2 ⬝ᵥ (difZ (fun y => difZ (reflected g) y w) z v).1 =
    v.1.2 ⬝ᵥ w.1.1 +
      z.1.2 ⬝ᵥ (M z.1.1 *ᵥ (difZ (slope g) z.1.1 v.1.1 *ᵥ w.1.1)) := by
  have q := p.point.reflected_hol
  have d := HasDifZ.id (x := z) (v := v)
  apply ((q.hasDifZ v).snd.dotZ (((q.holAt_difZ_const w).hasDifZ v).fst)).uniq
  have e := d.fst.snd.dotZ ((HasDifZ.const w.1.1).sub ((d.fst.fst.comp holM).mulVecZ
    ((HasDifZ.const w.2).sub ((d.fst.fst.comp p.point.slope_hol).mulVecZ (.const w.1.1)))))
  rw [show w.2 - slope g z.1.1 *ᵥ w.1.1 = 0 from sub_eq_zero.mpr hw] at e
  simp only [mulVec_zero, sub_zero, add_zero, zero_sub, mulVec_neg, zero_add, neg_neg] at e
  apply e.congr
  filter_upwards [p.near_bundle] with y hy
  rw [hy.push_fst, hy.push_pair]

theorem wr_eq (p : Clear g z.1.1) (u v : Phase K) :
    wr (difZ (reflected g) z (hor g z.1.1 u))
      (difZ (reflected g) z (hor g z.1.1 v)) = wr u v := by
  let U := hor g z.1.1 u
  let V := hor g z.1.1 v
  have h := congrArg₂ (· - ·) (p.cov U V rfl) (p.cov V U rfl)
  rw [p.point.reflected_hol.difZ_comm, p.slope_closed, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub] at h
  exact h

theorem wr_ext {v w : Phase K} (h : ∀ u, wr u v = wr u w) : v = w := by
  ext i
  · simpa [wr] using h (0,Pi.single i 1)
  · simpa [wr] using h (Pi.single i 1,0)

theorem surj (p : Clear g z.1.1) : Function.Surjective
    (fun v => difZ (reflected g) z (hor g z.1.1 v)) := by
  let H : Phase K →ₗ[K] Bundle :=
    { toFun := hor g z.1.1
      map_add' := by intros; unfold hor; rw [Prod.fst_add, mulVec_add]; rfl
      map_smul' := by intros; unfold hor; rw [Prod.smul_fst, mulVec_smul]; rfl }
  apply LinearMap.surjective_of_injective (f := p.point.reflected_hol.difZLinear.comp H)
  intro v w e
  refine wr_ext fun u => ?_
  rw [← p.wr_eq u v, ← p.wr_eq u w]
  exact congrArg _ e

theorem Hamilton [ActionAPI] (p : Clear g z.1.1) :
    difZ (reflected g) z (hor g z.1.1 (ham g z.1)) = ham g (reflected g z) := by
  obtain ⟨h, d⟩ := energy_deriv p.point.hol p.point.symm p.point.regular
  obtain ⟨h', d'⟩ := energy_deriv (z := reflected g z) (p.point.hol_after _)
    (p.point.symm_after _) (p.point.regular_after _)
  refine wr_ext fun u => ?_
  obtain ⟨v, rfl⟩ := p.surj u
  rw [p.wr_eq, ← d, ← d']
  apply ((HasDifZ.id (x := z) (v := hor g z.1.1 v)).fst.comp h).uniq
  exact ((p.point.reflected_hol.hasDifZ _).comp h').congr
    (p.near_bundle.mono fun y hy => hy.energy_eq)

end Clear

/-! ## Transforming trajectories -/

section
variable [IntegrationTheory] [GenericTheory] [SolveTheory] [TransferTheory] [FilterTheory]
variable [ActionAPI]

theorem ham_lifts {U : Set K4} (hg : Breathes g U) {I : Set K} {z : K → Phase K}
    (hz : LiftsOn z I) (h : ∀ t ∈ I, (z t).1 ∈ U) (hn : ∀ t ∈ I, (g (z t).1).det ≠ 0) :
    LiftsOn (fun t => ham g (z t)) I := by
  have hv := lifts_vel hz (hg.lifts.comp hz.fst h) hn
  refine hv.pair (.pi fun i => ?_)
  have hd := (hg.lifts_dif (Pi.single i 1)).comp hz.fst h
  exact (lifts_bil hd hv hv).neg.div (.const _) (fun _ _ => two_ne_zero)

theorem M_lifts {I : Set K} {X : K → K4} (h : LiftsOn X I) :
    LiftsOn (fun t => M (X t)) I := by
  refine .matrix fun i j => ?_
  unfold M
  by_cases e : j = 0
  · simp only [of_apply, ite_eq_left e]; exact .const _
  · simp only [of_apply, ite_eq_right e]; exact (model_axis.lifts.comp h (by simp)).apply i

theorem transpose_lifts {I : Set K} {m n} {A : K → KMat m n} (h : LiftsOn A I) :
    LiftsOn (fun t => (A t)ᵀ) I :=
  h.linear (transposeLinearEquiv _ _ _ _).toLinearMap

/-- Through any segment with pointwise mirror hypotheses, evolve the horizontal
offset. The mirror launch therefore evolves to the reflected endpoint with
this offset. Both paths are assumed to exist. -/
theorem mirror {U : Set K4} (hg : Breathes g U) {z : Phase K} {s : K}
    (hz : Reaches g z s) (hz' : Reaches g (reflected g (z, 0)) s)
    (hU : ∀ t ∈ Set.uIcc 0 s, ∀ a, act a (sail g z t).1 ∈ U)
    (hc : ∀ t ∈ Set.uIcc 0 s, Clear g (sail g z t).1) :
    ∃ a, reflected g (sail g z s, a) = sail g (reflected g (z, 0)) s := by
  let I := Set.uIcc 0 s
  let y := sail g z
  have hl : LiftsOn y I := hz.flow.lifts
  have hm := M_lifts hl.fst
  have hsl : LiftsOn (fun t => slope g (y t).1) I := by
    have hl' := hg.lifts.comp hl.fst (fun t ht => by simpa using hU t ht 0)
    have hd := (transpose_lifts hm).matMul hl'
    exact (LiftsOn.const _).smul
      ((lifts_inv (hd.matMul hm) (fun t ht => (hc t ht).point.gram_ne)).matMul hd)
  let b := fun t => slope g (y t).1 *ᵥ (ham g (y t)).1
  have hb : LiftsOn b I := hsl.mulVec hz.flow.lifts_rhs.fst
  let B := fun t => integralZ (boxZ 0 t) b
  let a := fun t => B t - B 0
  let c := fun t => reflected g (y t, a t)
  refine ⟨a s, hz'.flow.unique (z := c) (.refl _) ?_ (by simp [c,y,a])⟩
  have ha : LiftsOn a I := by
    refine (liftsOn_boxZ (f := fun _ => b) (.const 0) .id ?_).sub (.const _)
    apply hb.comp LiftsOn.id.snd
    intro p hp
    apply Set.uIcc_subset_uIcc_left hp.1
    simpa only [boxZ_set_k] using hp.2
  have k : LiftsOn c I := by
    have hr := model_rotM.lifts.comp (ha.apply 1) (by simp)
    have hJ : LiftsOn (fun t => reflectM g (y t).1) I :=
      (LiftsOn.const _).add (hm.matMul hsl)
    exact ((hr.mulVec hl.fst).add ((ha.apply 0).smul (.const dt))).pair
      (hr.mulVec ((transpose_lifts hJ).mulVec hl.snd))
  refine SolvesZ.of_hasDifZ k
    (ham_lifts hg k (fun t ht => hU t ht _) (fun t ht => (hc t ht).point.regular_after _))
    fun t ht => ?_
  have d : HasDifZ a t 1 (b t) := by
    have h := hasDifZ_primitive hb (Set.uIcc_subset_uIcc_left ht.mem) ht
    simpa only [sub_zero] using h.sub (.const (B 0))
  exact (((hz.flow.toSolvesZ.hasDifZ ht).pair d).comp
    ((hc t ht.mem).point.reflected_hol (z := (y t,a t)))).congr_value
      ((hc t ht.mem).Hamilton (z := (y t,a t)))

end

/-! ## Recognizing circularity -/

def radial (x : K4) : K4 := vec4 0 (x 1) (x 2) 0
def north : K4 := vec4 0 0 0 1

theorem span_aux (x p : K4) (hx : cylrad x ≠ 0) (hp : (M x)ᵀ *ᵥ p = 0) :
    ∃ s t : K, p = s • radial x + t • north := by
  have h0 := congrFun hp 0
  have h1 := congrFun hp 1
  simp [mulVec, M, dotProduct, Fin.sum_univ_four, dt, axis, vec4] at h0 h1
  let a := (p 1 * x 1 + p 2 * x 2)
  refine ⟨a / cylrad x ^ 2, p 3, ?_⟩
  ext i
  fin_cases i <;> simp [radial, north, vec4, h0]
  · rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hx), cylrad_sq]
    dsimp [a]
    linear_combination - x 2 * h1
  · rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hx), cylrad_sq]
    dsimp [a]
    linear_combination x 1 * h1

def volRows (x u v : K4) : Mat4 K :=
  Matrix.of fun i =>
    bif i.val == 0 then dt else bif i.val == 1 then axis x else bif i.val == 2 then u else v

theorem volRows_det (x u v : K4) :
    (volRows x u v).det =
    (u ⬝ᵥ north) * (v ⬝ᵥ radial x) - (u ⬝ᵥ radial x) * (v ⬝ᵥ north) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [show volRows x u v 0 = dt from rfl, show dt 0 = 1 from rfl,
    show dt 1 = 0 from rfl, show dt 2 = 0 from rfl, show dt 3 = 0 from rfl, Fin.val_zero,
    pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  rw [det_fin_three]
  change
    -x 2 * u 2 * v 3 - -x 2 * u 3 * v 2 - x 1 * u 1 * v 3 + x 1 * u 3 * v 1 +
      0 * u 1 * v 2 - 0 * u 2 * v 1 = _
  simp [north, radial, vec4, dotProduct, Fin.sum_univ_four]
  ring

theorem contract (x : K4) (A : Mat4 K) :
    (∑ i, ∑ j, (volRows x (Pi.single i 1) (Pi.single j 1)).det * A i j) =
    north ⬝ᵥ A *ᵥ radial x - radial x ⬝ᵥ A *ᵥ north := by
  simp only [volRows_det, single_dotProduct, one_mul]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [_root_.sub_mul, _root_.mul_assoc, mul_comm _ (A ..), _root_.mul_assoc, mul_comm _ (A ..)]

theorem horizontal_pair (x : K4) (hx : cylrad x ≠ 0) (A : Mat4 K)
    (h : north ⬝ᵥ A *ᵥ radial x = radial x ⬝ᵥ A *ᵥ north)
    (u v : K4) (hu : (M x)ᵀ *ᵥ u = 0) (hv : (M x)ᵀ *ᵥ v = 0) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  obtain ⟨s,t,rfl⟩ := span_aux _ _ hx hu
  obtain ⟨r,w,rfl⟩ := span_aux _ _ hx hv
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h]
  ring

def conjugate (g : Background K) (x : K4) (J : Mat4 K) := (g x)⁻¹ * J * (g x)⁻¹

theorem horizontal_dual (p : Point g x) (hx : cylrad x ≠ 0) (J : Mat4 K)
    (h : north ⬝ᵥ conjugate g x J *ᵥ radial x = radial x ⬝ᵥ conjugate g x J *ᵥ north)
    (u v : K4) (hu : dual g x *ᵥ u = 0) (hv : dual g x *ᵥ v = 0) :
    u ⬝ᵥ J *ᵥ v = v ⬝ᵥ J *ᵥ u := by
  have he := horizontal_pair x hx _ h (g x *ᵥ u) (g x *ᵥ v)
    (by rw [mulVec_mulVec]; exact hu) (by rw [mulVec_mulVec]; exact hv)
  have e (a b : K4) :
      (g x *ᵥ a) ⬝ᵥ conjugate g x J *ᵥ g x *ᵥ b = a ⬝ᵥ J *ᵥ b := by
    have hi := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.regular)
    rw [conjugate, mulVec_mulVec, Matrix.mul_assoc, hi, Matrix.mul_one,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      p.symm.inv, hi, one_mulVec]
  rwa [← e, ← e v]

def generator (a : Fin 2) (x : K4) : K4 :=
  bif a.val == 0 then dt else axis x

def lowJac (g : Background K) (x : K4) (a : Fin 2) : Mat4 K :=
  (Cal.Jac (fun y => g y *ᵥ generator a y) x)ᵀ

theorem dual_eq (p : Point g x) (a : Fin 2) (j : Fin 4) :
    dual g x a j = (g x *ᵥ generator a x) j := by
  have e (i : Fin 4) : M x i a = generator a x i := by
    fin_cases a <;> simp [M, generator]
  unfold dual mulVec dotProduct
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_apply, e, mul_comm, p.symm.apply j i]

theorem dual_Jac [Cal.ZoomTheory] (p : Point g x)
    (h : ∀ᶠ y in nhdsZ x, Point g y) (a : Fin 2) (u v : K4) :
    (difZ (dual g) x u *ᵥ v) a = u ⬝ᵥ lowJac g x a *ᵥ v := by
  rw [dotProduct_mulVec]
  suffices (difZ (dual g) x u) a = u ᵥ* lowJac g x a from
    congrArg (· ⬝ᵥ v) this
  ext j
  rw [← ((p.dual_hol.hasDifZ u).entryZ a j).difZ,
    Cal.difZ_eq_sum_D (Cal.nice_zoom.mpr (p.dual_hol.entryZ a j))]
  unfold vecMul dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 1
  exact difZ_congr (h.mono fun _ hy => dual_eq hy a j) (Pi.single i 1)

/-- Pointwise criterion. The premise is the twist contraction divided
by the volume factor. -/
theorem clear [Cal.ZoomTheory] (p : Point g x)
    (h : ∀ᶠ y in nhdsZ x, Point g y) (hx : cylrad x ≠ 0)
    (twist : ∀ a : Fin 2, (∑ i, ∑ j,
      (volRows x (Pi.single i 1) (Pi.single j 1)).det *
        conjugate g x (lowJac g x a) i j) = 0) :
    Clear g x := by
  refine ⟨p, h, fun u v hu hv => ?_⟩
  ext a
  rw [dual_Jac p h, dual_Jac p h]
  apply horizontal_dual p hx _ _ u v hu hv
  rw [← sub_eq_zero, ← contract]
  exact twist a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Mirror
