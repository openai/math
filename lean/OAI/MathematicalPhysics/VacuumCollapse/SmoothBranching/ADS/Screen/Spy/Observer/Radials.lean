module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Nook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Schwarzschild ingredients for tomography

Radial directions and annular bounds on metric coefficients
(ordinary, not price bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Filter Matrix

variable [Zoom] {w : ℝ} {x : KV 4}

/-- Schwarzschild radial coefficient and its speed. -/
def lapse (x : KV 4) := 1 - 2 * (srad x)⁻¹
def speed (x : KV 4) := K.sqrt (lapse x)

def outward (x : KV 4) := speed x • dr x
def unitForm (x : KV 4) := (speed x)⁻¹ • dr x

/-- Two-component stretch, orthogonally radial. -/
def loom (n : KV 4) (a b : K) : KMat 4 4 :=
  1 + (a-1) • vecMulVec dt dt + (b-1) • vecMulVec n n

def spatial : KMat 4 4 := 1 - vecMulVec dt dt

def plane (n : KV 4) : KMat 4 4 := spatial - vecMulVec n n

def Beyond (x : KV 4) : Prop := x ∈ extAF 0

theorem beyond [AFTheory] (hw : 0 ≤ w) (hx : x ∈ extAF w) : Beyond x := extAF_mono hw hx

theorem Beyond.eventually [AFTheory] (hx : Beyond x) : ∀ᶠ y in nhdsZ x, Beyond y :=
  extAF_mem le_rfl hx

namespace Beyond

theorem large (hx : Beyond x) : 5/2 < srad x := by
  rcases hx with h|h
  · exact lt_of_lt_of_le (by norm_num) h
  have g := (Shadows.ofNat 3).add h.shadows
  rw [add_sub_cancel, add_zero] at g
  exact (((Shadows.ofNat 5).div (Shadows.ofNat 2) (by norm_num)).lt g (by norm_num))

theorem pos (hx : Beyond x) : 0 < srad x := (by norm_num : (0:K) < 5/2).trans hx.large

theorem limited_inv (hx : Beyond x) : Limited (srad x)⁻¹ :=
  Limited.one.of_le (inv_nonneg.mpr hx.pos.le) (inv_le_one_of_one_le₀ (by linarith [hx.large]))

theorem lapse_lower (hx : Beyond x) : 5⁻¹ < lapse x := by
  unfold lapse
  have := hx.pos
  field_simp
  linarith [hx.large]

theorem lapse_pos (hx : Beyond x) : 0 < lapse x := lt_trans (by norm_num) hx.lapse_lower

theorem speed_pos (hx : Beyond x) : 0 < speed x := K.sqrt_pos.mpr hx.lapse_pos

theorem speed_sq (hx : Beyond x) : speed x ^ 2 = lapse x := K.sq_sqrt hx.lapse_pos.le

theorem limited_lapse (hx : Beyond x) : Limited (lapse x) :=
  Limited.one.sub ((Shadows.ofNat 2).limited.mul hx.limited_inv)

theorem limited_inv_lapse (hx : Beyond x) : Limited (lapse x)⁻¹ :=
  (Shadows.ofNat 5).limited.of_le (inv_nonneg.mpr hx.lapse_pos.le) (by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by norm_num) hx.lapse_lower.le)

theorem limited_speed (hx : Beyond x) : Limited (speed x) :=
  let ⟨_, h⟩ := hx.limited_lapse
  h.sqrt.limited

theorem limited_inv_speed (hx : Beyond x) : Limited (speed x)⁻¹ := by
  have := hx.speed_pos.ne'
  rw [show (speed x)⁻¹ = speed x * (lapse x)⁻¹ by rw [← hx.speed_sq]; field_simp]
  exact hx.limited_speed.mul hx.limited_inv_lapse

end Beyond

theorem vmv (u v w : KV 4) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  exact funext fun _ => mul_comm _ _

theorem adj (v : KV 4) (A : KMat 4 4) (w : KV 4) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec, mulVec_transpose]

theorem dr_zero (x : KV 4) : dr x 0 = 0 := ktx_zero ..

theorem spatial_symm : spatial.IsSymm := isSymm_one.sub (transpose_vecMulVec ..)

theorem plane_symm (n : KV 4) : (plane n).IsSymm := spatial_symm.sub (transpose_vecMulVec ..)

theorem loom_symm (n : KV 4) (a b : K) : (loom n a b).IsSymm := by
  simp only [loom, Matrix.IsSymm, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]

section
variable [AxK.Theory]

theorem spatial_vec (v : KV 4) : spatial *ᵥ v = v - (v 0) • dt := by
  rw [spatial, sub_mulVec, one_mulVec, vmv, dt_dotProduct]

theorem spatial_ktx (v : KV 4) : spatial *ᵥ v = ktx 0 (ksp v) := by
  rw [spatial_vec, dt_eq]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ksp]

theorem dr_eq (x : KV 4) : dr x = (srad x)⁻¹ • (spatial *ᵥ x) := by
  rw [spatial_ktx]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [dr]

theorem plane_vec (n v : KV 4) :
    plane n *ᵥ v = v - (v 0) • dt - (n ⬝ᵥ v) • n := by
  rw [plane, sub_mulVec, spatial_vec, vmv]

theorem loom_vec (n : KV 4) (a b : K) (v : KV 4) :
    loom n a b *ᵥ v = v + ((a-1)*v 0) • dt + ((b-1)*(n ⬝ᵥ v)) • n := by
  simp only [loom, add_mulVec, smul_mulVec, one_mulVec, vmv, dt_dotProduct, smul_smul]

theorem loom_dt (x : KV 4) (a b : K) : loom (dr x) a b *ᵥ dt = a • dt := by
  rw [loom_vec, dt_zero, dotProduct_comm, dt_dotProduct, dr_zero, mul_zero]
  module

namespace Beyond

theorem unit (hx : Beyond x) : dr x ⬝ᵥ dr x = 1 := dr_dot_self hx.pos

theorem spatial_x (hx : Beyond x) : spatial *ᵥ x = srad x • dr x := by
  rw [dr_eq, smul_smul, mul_inv_cancel₀ hx.pos.ne', one_smul]

theorem plane_dr (hx : Beyond x) : plane (dr x) *ᵥ dr x = 0 := by
  rw [plane_vec, hx.unit, dr_zero, zero_smul, sub_zero, one_smul, sub_self]

theorem loom_dr (hx : Beyond x) (a b : K) : loom (dr x) a b *ᵥ dr x = b • dr x := by
  rw [loom_vec, hx.unit, dr_zero, mul_zero, zero_smul]
  module

theorem loom_mul (hx : Beyond x) (a b c d : K) :
    loom (dr x) a b * loom (dr x) c d = loom (dr x) (a*c) (b*d) := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, loom_vec _ c d, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
    loom_dt, hx.loom_dr, loom_vec, loom_vec]
  module

end Beyond

theorem keta_eq : keta 4 = (1 : KMat 4 4) - (2 : K) • vecMulVec dt dt := by
  ext i j
  rw [dt_eq, keta, diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  simp only [Fin.val_eq_zero_iff]
  by_cases h : i = 0
  · subst i
    by_cases g : j = 0
    · subst j; norm_num
    · simp [g, Ne.symm g]
  · simp [h]

namespace Beyond

theorem schwarz_loom (hx : Beyond x) :
    schwarzPilot.g x = loom (dr x) (-lapse x) (lapse x)⁻¹ := by
  change schwarzFar 1 _ _ = _
  unfold schwarzFar KerrK.square
  change keta 4 + _ + (_:K) • vecMulVec (dr x) (dr x) = _
  rw [keta_eq, loom, mul_one]
  congr 1
  · unfold lapse
    module
  · congr 1
    change _ / lapse x = _
    have := hx.lapse_pos.ne'
    field_simp
    unfold lapse
    ring

theorem inv_schwarz_loom (hx : Beyond x) :
    (schwarzPilot.g x)⁻¹ = loom (dr x) (-(lapse x)⁻¹) (lapse x) := by
  apply inv_eq_right_inv
  rw [hx.schwarz_loom, hx.loom_mul, neg_mul_neg, mul_inv_cancel₀ hx.lapse_pos.ne',
    inv_mul_cancel₀ hx.lapse_pos.ne']
  simp [loom]

theorem schwarz_dr (hx : Beyond x) :
    schwarzPilot.g x *ᵥ dr x = (lapse x)⁻¹ • dr x := by rw [hx.schwarz_loom, hx.loom_dr]

theorem inv_schwarz_dr (hx : Beyond x) :
    (schwarzPilot.g x)⁻¹ *ᵥ dr x = lapse x • dr x := by rw [hx.inv_schwarz_loom, hx.loom_dr]

theorem schwarz_outward (hx : Beyond x) : schwarzPilot.g x *ᵥ outward x = unitForm x := by
  rw [outward, mulVec_smul, hx.schwarz_dr, smul_smul, ← hx.speed_sq, unitForm]
  congr 1
  field_simp

theorem outward_unit (hx : Beyond x) : unitForm x ⬝ᵥ outward x = 1 := by
  rw [outward, unitForm, smul_dotProduct, dotProduct_smul, hx.unit, smul_smul,
    inv_mul_cancel₀ hx.speed_pos.ne', one_smul]

variable [AFTheory]

theorem hol_r (hx : Beyond x) : HolAt srad x := ⟨_, hol_srad (srad_low le_rfl hx)⟩

theorem hol_dr (hx : Beyond x) : HolAt dr x := ⟨_, AxK.hol_dr (srad_low le_rfl hx)⟩

variable [ArcTheory]

theorem dif_dr (hx : Beyond x) (v : KV 4) :
    difZ dr x v = (srad x)⁻¹ • (plane (dr x) *ᵥ v) := by
  have e : (fun y => spatial.mulVecLin y) =ᶠ[nhdsZ x] (fun y => srad y • dr y) :=
    hx.eventually.mono fun _ hy => hy.spatial_x
  have d := difZ_congr e v
  rw [hx.hol_r.difZ_smul hx.hol_dr, HolAt.id.difZ_linear spatial.mulVecLin, difZ_id,
    difZ_srad hx.pos, mulVecLin_apply] at d
  rw [plane, sub_mulVec, d, vmv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hx.pos.ne',
    one_smul]

variable [ElemTheory]

private def sf (r : K) := K.sqrt (1-2*r⁻¹)

omit [AxK.Theory] [AFTheory] in
private theorem hol_sf (hx : Beyond x) : HolAt sf (srad x) := by
  obtain ⟨p, h⟩ := exists_low hx.lapse_pos.ne'
  exact HolAt.comp (f := fun r : K => 1-2*r⁻¹) (g := K.sqrt)
    ⟨p, hol_sqrt h⟩
    ((HolAt.const 1).sub ((HolAt.const 2).mul (HolAt.id.inv hx.pos.ne')))

theorem hol_speed (hx : Beyond x) : HolAt speed x := hx.hol_sf.comp hx.hol_r

theorem hol_outward (hx : Beyond x) : HolAt outward x := hx.hol_speed.smul hx.hol_dr

theorem hol_unitForm (hx : Beyond x) : HolAt unitForm x :=
  (hx.hol_speed.inv hx.speed_pos.ne').smul hx.hol_dr

theorem dif_speed (hx : Beyond x) (v : KV 4) :
    difZ speed x v = (dr x ⬝ᵥ v) * difZ speed x (dr x) := by
  change difZ (fun y => sf (srad y)) x v = _ * difZ (fun y => sf (srad y)) _ _
  rw [hx.hol_sf.difZ_comp hx.hol_r, hx.hol_sf.difZ_comp hx.hol_r, difZ_srad hx.pos,
    difZ_srad hx.pos, hx.unit]
  exact hx.hol_sf.difZ_eq_smul _

theorem dif_outward (hx : Beyond x) (v : KV 4) :
    difZ outward x v =
      ((dr x ⬝ᵥ v) * difZ speed x (dr x)) • dr x +
      (speed x * (srad x)⁻¹) • (plane (dr x) *ᵥ v) := by
  unfold outward
  rw [hx.hol_speed.difZ_smul hx.hol_dr, hx.dif_speed, hx.dif_dr, smul_smul]

theorem unitForm_symm (hx : Beyond x) (u v : KV 4) :
    difZ unitForm x u ⬝ᵥ v = difZ unitForm x v ⬝ᵥ u := by
  unfold unitForm
  simp only [(hx.hol_speed.inv hx.speed_pos.ne').difZ_smul hx.hol_dr,
    hx.hol_speed.difZ_inv hx.speed_pos.ne', add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hx.dif_dr, hx.dif_dr, hx.dif_speed u, hx.dif_speed v, smul_dotProduct, smul_dotProduct,
    dotProduct_comm (plane _ *ᵥ u), adj, (plane_symm _).eq, smul_eq_mul]
  ring

end Beyond
end

/-! ### Ordinary bounds -/

section
variable {ι κ : Type}

omit [Zoom] in
theorem limited_sum {A R : Type} [Reps A R] [TopologicalSpace R] [ShadowReps A R]
    [AddCommGroup A] [AddCommGroup R] [RepsGroup A R] [IsTopologicalAddGroup R]
    {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, Limited (f i)) : Limited (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem limited_basis [DecidableEq ι] (i : ι) : Limited (Pi.single i (1:K) : ι → K) := by
  refine limited_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  exact .zero

theorem limited_vmv {u : ι → K} {v : κ → K} (hu : Limited u) (hv : Limited v) :
    Limited (vecMulVec u v) :=
  limited_matrix_iff.mpr fun i j => (limited_pi_iff.mp hu i).mul (limited_pi_iff.mp hv j)

variable [Fintype ι] {u v : ι → K}

theorem limited_dot (hu : Limited u) (hv : Limited v) : Limited (u ⬝ᵥ v) :=
  limited_sum fun i _ => (limited_pi_iff.mp hu i).mul (limited_pi_iff.mp hv i)

theorem limited_vec {A : Matrix κ ι K} (hA : Limited A) (hv : Limited v) :
    Limited (A *ᵥ v) :=
  limited_pi_iff.mpr fun i => limited_dot (limited_pi_iff.mpr (limited_matrix_iff.mp hA i)) hv

theorem limited_unit (h : u ⬝ᵥ u = 1) : Limited u := by
  refine limited_pi_iff.mpr fun i => Limited.one.of_abs_le (sq_le_sq.mp ?_)
  rw [one_pow, ← h, sq]
  exact Finset.single_le_sum (f := fun i => u i * u i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

end

section
variable [AxK.Theory]

theorem limited_dt : Limited dt := by rw [dt_eq]; exact limited_basis _

theorem limited_spatial : Limited spatial :=
  Limited.one.sub (limited_vmv limited_dt limited_dt)

theorem limited_loom {n : KV 4} {a b : K} (hn : Limited n) (ha : Limited a) (hb : Limited b) :
    Limited (loom n a b) :=
  (Limited.one.add ((ha.sub .one).smul (limited_vmv limited_dt limited_dt))).add
    ((hb.sub .one).smul (limited_vmv hn hn))

namespace Beyond

theorem limited_dr (hx : Beyond x) : Limited (dr x) := limited_unit hx.unit

theorem limited_plane (hx : Beyond x) : Limited (plane (dr x)) :=
  limited_spatial.sub (limited_vmv hx.limited_dr hx.limited_dr)

theorem limited_inv_g (hx : Beyond x) : Limited (schwarzPilot.g x)⁻¹ := by
  rw [hx.inv_schwarz_loom]
  exact limited_loom hx.limited_dr hx.limited_inv_lapse.neg hx.limited_lapse

end Beyond
end

/-- A differential algebra on the outer region, closed under radius-scaled derivatives. -/
inductive Tidy : (KV 4 → K) → Prop
| const {c} : Limited c → Tidy (fun _ => c)
| zed : Tidy (fun x => (srad x)⁻¹)
| angle (i) : Tidy (fun x => dr x i)
| add {f g} : Tidy f → Tidy g → Tidy (fun x => f x + g x)
| mul {f g} : Tidy f → Tidy g → Tidy (fun x => f x * g x)
| inv {f} : Tidy f → (∀ x, Beyond x → f x ≠ 0 ∧ Limited (f x)⁻¹) →
    Tidy (fun x => (f x)⁻¹)
| congr {f g} : Tidy f → (∀ x, Beyond x → f x = g x) → Tidy g

namespace Tidy

variable {f g : KV 4 → K}

theorem neg (hf : Tidy f) : Tidy (fun x => -f x) :=
  ((const (Limited.one.neg)).mul hf).congr fun _ _ => neg_one_mul _

theorem sub (hf : Tidy f) (hg : Tidy g) : Tidy (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

variable [AxK.Theory]

theorem limited (hf : Tidy f) (hx : Beyond x) : Limited (f x) := by
  induction hf with
  | const h => exact h
  | zed => exact hx.limited_inv
  | angle i => exact limited_pi_iff.mp hx.limited_dr i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h => exact (h x hx).2
  | congr _ e a => rw [← e x hx]; exact a

theorem schwarz (i j) : Tidy (fun x => schwarzPilot.g x i j) := by
  have one : Tidy (fun _ => 1) := .const .one
  have l : Tidy lapse := one.sub ((const (Shadows.ofNat 2).limited).mul zed)
  have u : Tidy (fun x => (lapse x)⁻¹) :=
    l.inv fun _ hx => ⟨hx.lapse_pos.ne', hx.limited_inv_lapse⟩
  have idt := limited_matrix_iff.mp (Limited.one (A := KMat 4 4)) i j
  have vm := limited_matrix_iff.mp (limited_vmv limited_dt limited_dt) i j
  refine (((const idt).add ((l.neg.sub one).mul (const vm))).add
    ((u.sub one).mul ((angle i).mul (angle j)))).congr fun x hx => ?_
  rw [hx.schwarz_loom]; rfl

variable [AFTheory] [ArcTheory]

theorem hol (hf : Tidy f) (hx : Beyond x) : HolAt f x := by
  induction hf with
  | const => exact .const _
  | zed => exact hx.hol_r.inv hx.pos.ne'
  | angle i => exact hx.hol_dr.apply i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h a => exact a.inv (h x hx).1
  | congr _ e a => exact a.congr (hx.eventually.mono fun y => e y)

theorem dif (hf : Tidy f) (i : Fin 4) :
    Tidy (fun x => srad x * difZ f x (Pi.single i 1)) := by
  induction hf with
  | const => simp only [difZ_const, mul_zero]; exact .const .zero
  | zed =>
    refine (zed.mul (angle i).neg).congr fun x hx => ?_
    have := hx.pos.ne'
    rw [hx.hol_r.difZ_inv this, difZ_srad hx.pos, dotProduct_single]
    field_simp
  | angle j =>
    have h := limited_matrix_iff.mp limited_spatial j i
    refine ((const h).sub ((angle j).mul (angle i))).congr fun x hx => ?_
    rw [hx.hol_dr.difZ_apply, hx.dif_dr, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hx.pos.ne', Matrix.mulVec_single_one]
    rfl
  | add h g a b =>
    refine (a.add b).congr fun x hx => ?_
    rw [(h.hol hx).difZ_add (g.hol hx), mul_add]
  | mul h g a b =>
    refine ((a.mul g).add (h.mul b)).congr fun x hx => ?_
    rw [(h.hol hx).difZ_mul (g.hol hx)]
    ring
  | inv h e a =>
    have u := h.inv e
    refine (a.neg.mul (u.mul u)).congr fun x hx => ?_
    rw [(h.hol hx).difZ_inv (e x hx).1]
    ring
  | congr _ e a =>
    refine a.congr fun x hx => ?_
    rw [difZ_congr (hx.eventually.mono fun y => e y)]

theorem dif2 (hf : Tidy f) (i j : Fin 4) :
    Tidy (fun x => srad x ^ 2 * difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1)) := by
  have h := hf.dif j
  refine ((h.dif i).sub ((angle i).mul h)).congr fun x hx => ?_
  rw [hx.hol_r.difZ_mul ((hf.hol hx).holAt_difZ_const _), difZ_srad hx.pos, dotProduct_single]
  ring

end Tidy

namespace Beyond
open Ext.EE.Spot

variable [AxK.Theory]

theorem limited_g (hx : Beyond x) : Limited (schwarzPilot.g x) :=
  limited_matrix_iff.mpr fun i j => (Tidy.schwarz i j).limited hx

variable [AFTheory] [ArcTheory]

theorem limited_dm (hx : Beyond x) :
    Limited (srad x • dm schwarzPilot.g x) :=
  limited_pi_iff.mpr fun i => limited_matrix_iff.mpr fun j k =>
    ((Tidy.schwarz j k).dif i).limited hx

theorem limited_ddm (hx : Beyond x) :
    Limited (srad x ^ 2 • ddm schwarzPilot.g x) :=
  limited_pi_iff.mpr fun i => limited_pi_iff.mpr fun j => limited_matrix_iff.mpr fun k l =>
    ((Tidy.schwarz k l).dif2 i j).limited hx

end Beyond

/-! ### Lie derivative in the normal slot -/

variable {X Y : Vec} {g : Ten}

theorem dif_mulVec [ArcTheory] (hg : HolAt g x) (hX : HolAt X x) (v : KV 4) :
    difZ (fun y => g y *ᵥ X y) x v = (difZ g x v) *ᵥ X x + g x *ᵥ difZ X x v :=
  hg.difZ_bilinear hX (mulVecBilin K K) v

theorem dif_dot [ArcTheory] (hX : HolAt X x) (hY : HolAt Y x) (v : KV 4) :
    difZ (fun y => X y ⬝ᵥ Y y) x v = difZ X x v ⬝ᵥ Y x + X x ⬝ᵥ difZ Y x v :=
  hX.difZ_bilinear hY (dotProductBilin K K) v

theorem jac_vec [Cal.ZoomTheory] (hX : HolAt X x) (v : KV 4) :
    Cal.Jac X x *ᵥ v = difZ X x v := by
  ext i
  rw [Cal.difZ_eq_sum_D (Cal.nice_zoom.mpr hX), Finset.sum_apply]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  change Cal.Jac X x i j * v j = v j * _
  rw [jac_col (Cal.niceV_zoom.mpr hX)]
  exact mul_comm ..

namespace Beyond

theorem hol_g [AxK.Theory] [AFTheory] [ArcTheory] (hx : Beyond x) : HolAt schwarzPilot.g x :=
  Cal.niceM_zoom.mp (fun i j => (Tidy.schwarz i j).hol hx)

variable [AxK.Theory] [AFTheory] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

/-- Lie variation in one normal slot: differential of normal projection
plus lowered bracket with outward unit normal. -/
theorem lie_normal (hx : Beyond x) (hX : HolAt X x) (v : KV 4) :
    v ⬝ᵥ (L schwarzPilot X x *ᵥ outward x) =
      difZ (fun y => unitForm y ⬝ᵥ X y) x v +
      v ⬝ᵥ (schwarzPilot.g x *ᵥ (difZ X x (outward x) - difZ outward x (X x))) := by
  have e : (fun y => schwarzPilot.g y *ᵥ outward y) =ᶠ[nhdsZ x] unitForm :=
    hx.eventually.mono fun _ hy => hy.schwarz_outward
  have h := difZ_congr e (X x)
  rw [dif_mulVec hx.hol_g hx.hol_outward] at h
  rw [L, lie_eval (Cal.niceM_zoom.mpr hx.hol_g), add_mulVec, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, hx.schwarz_outward, jac_vec hX,
    dotProduct_add, dotProduct_add, adj _ (Cal.Jac X x)ᵀ, transpose_transpose, jac_vec hX,
    dif_dot hx.hol_unitForm hX, hx.unitForm_symm, ← h, dotProduct_comm (_ + _),
    dotProduct_comm (unitForm x), dotProduct_add, mulVec_sub, dotProduct_sub]
  abel

variable {a : KV 4 → K}

theorem lie_normal_normal (hx : Beyond x) (ha : HolAt a x) :
    outward x ⬝ᵥ (L schwarzPilot (fun y => a y • outward y) x *ᵥ outward x) =
      2 * difZ a x (outward x) := by
  have e : (fun y => unitForm y ⬝ᵥ (a y • outward y)) =ᶠ[nhdsZ x] a := by
    filter_upwards [hx.eventually] with y hy
    rw [dotProduct_smul, hy.outward_unit, smul_eq_mul, mul_one]
  rw [hx.lie_normal (ha.smul hx.hol_outward), difZ_congr e, ha.difZ_smul hx.hol_outward,
    hx.hol_outward.difZ_dir_smul, add_sub_cancel_right, mulVec_smul, hx.schwarz_outward,
    dotProduct_smul, dotProduct_comm, hx.outward_unit, smul_eq_mul, mul_one, two_mul]

/-- The normal gauge nulls the double-normal component. -/
theorem normal_step (hx : Beyond x) {h : Ten} (ha : HolAt a x)
    (hd : difZ a x (dr x) = 2⁻¹ * speed x * (dr x ⬝ᵥ (h x *ᵥ dr x))) :
    dr x ⬝ᵥ ((h x - L schwarzPilot (fun y => a y • outward y) x) *ᵥ dr x) = 0 := by
  have t := hx.lie_normal_normal ha
  rw [outward, mulVec_smul, smul_dotProduct, dotProduct_smul, ha.difZ_dir_smul, hd] at t
  simp only [smul_eq_mul] at t
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.speed_pos.ne')
  rw [sub_mulVec, dotProduct_sub]
  linear_combination -t

end Beyond

def shear (a : KV 4 → K) (B : Vec) (x : KV 4) :=
  a x • dt + srad x • (plane (dr x) *ᵥ B x)

theorem plane_hol (n : KV 4) : HolAt plane n :=
  Cal.niceM_zoom.mp (fun i j =>
    (HolAt.const (spatial i j)).sub ((HolAt.id.apply i).mul (HolAt.id.apply j)))

namespace Beyond

variable [AxK.Theory] {a : KV 4 → K} {B : Vec}

theorem normal_plane (hx : Beyond x) (v) : dr x ⬝ᵥ (plane (dr x) *ᵥ v) = 0 := by
  rw [adj, (plane_symm _).eq, hx.plane_dr, zero_dotProduct]

theorem normal_shear (hx : Beyond x) : dr x ⬝ᵥ shear a B x = 0 := by
  rw [shear, dotProduct_add, dotProduct_smul, dotProduct_smul, hx.normal_plane, dotProduct_comm,
    dt_dotProduct, dr_zero, smul_zero, smul_zero, add_zero]

theorem plane_time (x : KV 4) (v) : (plane (dr x) *ᵥ v) 0 = 0 := by
  rw [plane_vec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, dt_zero, smul_eq_mul,
    mul_one, Pi.smul_apply, dr_zero, smul_zero, sub_zero, sub_self]

theorem plane_shear (hx : Beyond x) :
    plane (dr x) *ᵥ shear a B x = srad x • (plane (dr x) *ᵥ B x) := by
  rw [plane_vec, hx.normal_shear, zero_smul, sub_zero, shear, Pi.add_apply, Pi.smul_apply,
    dt_zero, smul_eq_mul, mul_one, Pi.smul_apply, plane_time, smul_zero, add_zero,
    add_sub_cancel_left]

variable [AFTheory] [ArcTheory]

theorem dif_plane_dr (hx : Beyond x) :
    difZ (fun y => plane (dr y)) x (dr x) = 0 := by
  rw [(plane_hol _).difZ_comp hx.hol_dr, hx.dif_dr, hx.plane_dr, smul_zero, difZ_dir_zero]

theorem hol_shear (hx : Beyond x) (ha : HolAt a x) (hB : HolAt B x) : HolAt (shear a B) x :=
  (ha.smul (.const _)).add
    (hx.hol_r.smul (((plane_hol _).comp hx.hol_dr).bilinear hB (mulVecBilin K K)))

theorem dif_shear (hx : Beyond x) (ha : HolAt a x) (hB : HolAt B x)
    (v : KV 4) (hv : dr x ⬝ᵥ v = 0) (ha' : difZ a x (dr x) = v 0)
    (hB' : difZ B x (dr x) = (srad x)⁻¹ • v) :
    difZ (shear a B) x (dr x) = v + plane (dr x) *ᵥ B x := by
  have hp := (plane_hol _).comp hx.hol_dr
  have hg : HolAt (fun y => plane (dr y) *ᵥ B y) x := hp.bilinear hB (mulVecBilin K K)
  unfold shear
  rw [(ha.smul (.const _)).difZ_add (hx.hol_r.smul hg), ha.difZ_smul (.const _), ha',
    difZ_const, smul_zero, add_zero, hx.hol_r.difZ_smul hg, dif_mulVec hp hB, hx.dif_plane_dr,
    zero_mulVec, zero_add, hB', mulVec_smul, smul_smul, mul_inv_cancel₀ hx.pos.ne', one_smul,
    difZ_srad hx.pos, hx.unit, one_smul, plane_vec _ v, hv, zero_smul]
  abel

variable [ElemTheory] [Cal.ZoomTheory]

theorem shear_slot (hx : Beyond x) (ha : HolAt a x) (hB : HolAt B x)
    (v : KV 4) (hv : dr x ⬝ᵥ v = 0) (ha' : difZ a x (dr x) = v 0)
    (hB' : difZ B x (dr x) = (srad x)⁻¹ • v) :
    L schwarzPilot (shear a B) x *ᵥ dr x = schwarzPilot.g x *ᵥ v := by
  have hs := hx.hol_shear ha hB
  have e : (fun y => unitForm y ⬝ᵥ shear a B y) =ᶠ[nhdsZ x] (fun _ => 0) := by
    filter_upwards [hx.eventually] with y hy
    rw [unitForm, smul_dotProduct, hy.normal_shear, smul_zero]
  ext i
  have h := hx.lie_normal hs (Pi.single i 1)
  rw [difZ_congr e, difZ_const, zero_add, hx.dif_outward, hx.normal_shear, zero_mul, zero_smul,
    zero_add, hx.plane_shear, smul_smul, mul_assoc, inv_mul_cancel₀ hx.pos.ne', mul_one,
    outward, hs.difZ_dir_smul, hx.dif_shear ha hB v hv ha' hB', ← smul_sub, add_sub_cancel_right,
    mulVec_smul, mulVec_smul, single_dotProduct, single_dotProduct, one_mul, one_mul] at h
  exact mul_left_cancel₀ hx.speed_pos.ne' h

/-- The shear gauge now nulls all components in one normal slot. -/
theorem shear_step (hx : Beyond x) (ha : HolAt a x) (hB : HolAt B x)
    (g : KMat 4 4) (hz : dr x ⬝ᵥ (g *ᵥ dr x) = 0)
    (v : KV 4) (hv : v = (schwarzPilot.g x)⁻¹ *ᵥ g *ᵥ dr x)
    (ha' : difZ a x (dr x) = v 0)
    (hB' : difZ B x (dr x) = (srad x)⁻¹ • v) :
    (g - L schwarzPilot (shear a B) x) *ᵥ dr x = 0 := by
  have h : dr x ⬝ᵥ v = 0 := by
    rw [hv, adj, hx.inv_schwarz_loom, (loom_symm ..).eq, hx.loom_dr, smul_dotProduct, hz, smul_zero]
  rw [sub_mulVec, hx.shear_slot ha hB v h ha' hB', hv, mulVec_mulVec _ (schwarzPilot.g x),
    hx.inv_schwarz_loom, hx.schwarz_loom, hx.loom_mul, neg_mul_neg, mul_inv_cancel₀ hx.lapse_pos.ne',
    inv_mul_cancel₀ hx.lapse_pos.ne']
  simp [loom]

end Beyond

section
variable [AxK.Theory]

theorem parity_ext (hx : x ∈ extAF w) : parity x ∈ extAF w := by
  change _ ≤ srad _ ∨ High _ _
  rw [srad_parity]
  exact hx

theorem parity_dot (u v : KV 4) : parity u ⬝ᵥ parity v = u ⬝ᵥ v := by
  rw [← parityM_mulVec v, adj, transpose_parityM, parityM_mulVec, parity_parity]

omit [AxK.Theory] in
theorem parity_time (u : KV 4) : parity u 0 = u 0 := ktx_zero ..

theorem parity_dt : parity dt = dt := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact parity_time _
  · simp [parity, ksp, dt_eq]

theorem parity_smul (a : K) (v : KV 4) : parity (a • v) = a • parity v := by
  rw [← parityM_mulVec, mulVec_smul, parityM_mulVec]

theorem parity_add (u v : KV 4) : parity (u+v) = parity u + parity v := by
  simp only [← parityM_mulVec, mulVec_add]

theorem parity_sub (u v : KV 4) : parity (u-v) = parity u - parity v := by
  simp only [← parityM_mulVec, mulVec_sub]

theorem parity_vec {h : Ten} (he : EvenAt h x) (v : KV 4) :
    h (parity x) *ᵥ parity v = parity (h x *ᵥ v) := by
  rw [he, ← mulVec_mulVec, parityM_mulVec, parity_parity, ← mulVec_mulVec, parityM_mulVec]

theorem plane_parity (n v : KV 4) :
    plane (parity n) *ᵥ parity v = parity (plane n *ᵥ v) := by
  simp only [plane_vec, parity_time, parity_dot, parity_sub, parity_smul, parity_dt]

theorem loom_parity (n : KV 4) (a b : K) (v : KV 4) :
    loom (parity n) a b *ᵥ parity v = parity (loom n a b *ᵥ v) := by
  simp only [loom_vec, parity_time, parity_dot, parity_add, parity_smul, parity_dt]

theorem lapse_parity (x : KV 4) : lapse (parity x) = lapse x := by
  simp only [lapse, srad_parity]

theorem speed_parity (x : KV 4) : speed (parity x) = speed x := by
  simp only [speed, lapse_parity]

theorem outward_parity (x : KV 4) : outward (parity x) = parity (outward x) := by
  simp only [outward, dr_parity, speed_parity, parity_smul]

theorem Beyond.inv_parity (hx : Beyond x) (v : KV 4) :
    (schwarzPilot.g (parity x))⁻¹ *ᵥ parity v = parity ((schwarzPilot.g x)⁻¹ *ᵥ v) := by
  have hy : Beyond (parity x) := parity_ext hx
  rw [hy.inv_schwarz_loom, hx.inv_schwarz_loom, dr_parity, lapse_parity, loom_parity]

theorem shear_parity {a : KV 4 → K} {B : Vec} (ha : a (parity x) = a x)
    (hB : B (parity x) = parity (B x)) :
    shear a B (parity x) = parity (shear a B x) := by
  simp only [shear, ha, hB, dr_parity, srad_parity, plane_parity, parity_add, parity_smul, parity_dt]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
