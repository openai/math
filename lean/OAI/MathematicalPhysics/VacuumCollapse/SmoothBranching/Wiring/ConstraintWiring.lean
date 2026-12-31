module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Current for extending constraint adjoint solutions

Algebra for the spacetime wiring argument, cf. Zd1. We use two linear wave
operators, for extending the one-form $v$ and for testing by a metric variation $h$.
Their lower-order coefficients are `A` and `B`, respectively. If the first wave
is homogeneous and the second has forcing $f$, in vacuum, the divergence of
`current` is the DeWitt pairing of $f$ and minus the symmetrized covariant
gradient of $v$. The gauge is chosen so that this identity simply uses the
divergence of the linearized Einstein tensor.

For a given slice adjoint solution we choose Cauchy data (`initial`, `velocity`)
to force the flux integral on the slice to vanish, for compact spatial variations.
This follows by varying the constraint identity. The testing argument itself
is treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wiring

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open _root_.Matrix WJ EAlg _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

/-! ### Both waves -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear wave operator. -/
@[expose] public def op (g : X → Mat 4 4) (a : X → Jet1 E →L[ℝ] E)
    (u : X → E) (x : X) :=
  wavePrincipal (g x)⁻¹ u x + a x (j1 u x)

private def drop (a : X → Jet1 E →L[ℝ] F) (i : Ix) (x : X) : Jet1 E →L[ℝ] F :=
  pd i a x + (a x).comp (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ _ _)).prod 0)

private theorem drop_apply (a : X → Jet1 E →L[ℝ] F) (i x v) :
    drop a i x v = pd i a x v + a x (v.2 i, 0) := rfl

private theorem pd_split {a : X → Jet1 E →L[ℝ] F} {x : X} {u : X → E}
    (ha : ContDiffAt ℝ 1 a x) (hu : ContDiffAt ℝ 2 u x) (i) :
    pd i (fun y => a y (j1 u y)) x =
      drop a i x (j1 u x) + a x (0, fun j => pd i (pd j u) x) := by
  have d := j1_diff hu
  rw [pd_clm_apply (ha.differentiableAt (by decide)) d, drop_apply, add_assoc, ← map_add]
  congr 2
  refine Prod.ext ?_ ?_
  · rw [← pd_fst d, Prod.fst_add, add_zero]
    rfl
  rw [← pd_snd d, Prod.snd_add, zero_add]
  exact funext fun j => (pd_apply d.snd j).symm

end

public def L (g : G) (i : Ix) := (-2 : ℝ) • lorenz g (Pi.single i 1)

/-- Flux used in the one-form extension equation. -/
public def P (g : X → G) (i : Ix) (x : X) : Jet1 X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => L (g x) i *ᵥ killing (j1 g x) v
    map_add' := by
      intro v w
      simp only [killing, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add,
        Finset.sum_add_distrib]
      rw [add_sub_add_comm, mulVec_add]
    map_smul' := by
      intro r v
      simp only [killing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul,
        ← Finset.smul_sum, ← smul_sub, RingHom.id_apply] }

/-- Gauge operator for metric variations. -/
public def C (g : X → G) (x : X) : Jet1 G →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => -(∑ i, q i *ᵥ dewitt (g x) *ᵥ v.2 i)
    map_add' := by
      intro v w
      simp only [Prod.snd_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib, neg_add]
    map_smul' := by
      intro r v
      simp only [Prod.smul_snd, Pi.smul_apply, mulVec_smul, ← Finset.smul_sum,
        RingHom.id_apply, smul_neg] }

private theorem P_apply (g i x v) :
    P g i x v = L (g x) i *ᵥ killing (j1 g x) v := rfl

private theorem C_apply (g x v) :
    C g x v = -(∑ i, q i *ᵥ dewitt (g x) *ᵥ v.2 i) := rfl

/-- Lower coefficient for extending one-forms. -/
public def A (g : X → G) (x : X) : Jet1 X →L[ℝ] X :=
  ∑ i, drop (P g i) i x

/-- Lower coefficient for test variations. -/
public def B (Λ : ℝ) (g : X → G) (x : X) : Jet1 G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => (dewitt (g x))⁻¹ *ᵥ (
      (∑ j, (L (g x) j)ᵀ *ᵥ drop (C g) j x w) -
      fderiv ℝ (ein Λ) (j2 g x) (w, 0))
    map_add' := by
      intro v w
      simp only [show ((v + w, 0) : Jet2 G) = (v, 0) + (w, 0) from Prod.ext rfl (zero_add _).symm,
        map_add, mulVec_add,
        Finset.sum_add_distrib]
      rw [add_sub_add_comm, mulVec_add]
    map_smul' := by
      intro r w
      simp only [show ((r • w, 0) : Jet2 G) = r • (w, 0) from Prod.ext rfl (smul_zero _).symm,
        map_smul, mulVec_smul, ← Finset.smul_sum, ← smul_sub, RingHom.id_apply] }

private theorem B_apply (Λ g x w) :
    B Λ g x w = (dewitt (g x))⁻¹ *ᵥ (
      (∑ j, (L (g x) j)ᵀ *ᵥ drop (C g) j x w) -
      fderiv ℝ (ein Λ) (j2 g x) (w, 0)) := rfl

variable {n : ℕ∞ω} {Λ : ℝ} {x : X} {g : X → G}

section

variable (hd : (mat (g x)).det ≠ 0)
include hd

public theorem P_cd (hg : ContDiffAt ℝ (n + 1) g x) (i) :
    ContDiffAt ℝ n (P g i) x := by
  refine PDE.Ein.cd_of_eval fun v => ?_
  simp only [P_apply, L]
  smooth_at [killing_cd, lorenz_cd]
  · exact le_self_add
  · exact hd
  · exact j1_cd hg le_rfl
  · exact hd

private theorem C_cd (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (C g) x := by
  refine PDE.Ein.cd_of_eval fun v => ?_
  simp only [C_apply]
  smooth_at [dewitt_cd]
  exact hd

public theorem A_cd (hg : ContDiffAt ℝ (n + 1 + 1) g x) :
    ContDiffAt ℝ n (A g) x := by
  refine PDE.Ein.cd_of_eval fun v => ?_
  have := P_cd hd hg
  simp only [A, _root_.sum_apply, drop_apply]
  smooth_at
  exact le_self_add

public theorem coeff_cd (hg : ContDiffAt ℝ (n + 1 + 1) g x) :
    ContDiffAt ℝ n (fun y => fderiv ℝ (ein Λ) (j2 g y)) x := by
  have h : ContDiffAt ℝ (n + 1) (ein Λ) (j2 g x) :=
    ein_cd contDiffAt_const contDiffAt_id hd
  exact (h.fderiv_right le_rfl).comp x (j2_cd hg (by rw [add_assoc]; exact le_rfl))

public theorem B_cd (hg : ContDiffAt ℝ (n + 1 + 1) g x) :
    ContDiffAt ℝ n (B Λ g) x := by
  refine PDE.Ein.cd_of_eval fun v => ?_
  have hf := coeff_cd (Λ := Λ) hd hg
  have := C_cd hd hg
  simp only [B_apply, drop_apply, L]
  smooth_at [dewitt_cd, lorenz_cd]
  · exact le_self_add.trans le_self_add
  · exact hd
  · exact dewitt_det hd
  · exact le_self_add

end

/-! ### Divergence of $P$ -/

private def M (g : G) (i j : Ix) :=
  lorenz g (Pi.single i 1) * symGauge (Pi.single j 1)

private theorem P_vert (g x i d) :
    P g i x (0, d) = ∑ j, M (g x) i j *ᵥ d j := by
  simp only [P_apply, L, killing, mulVec_zero, zero_sub, mulVec_neg, mulVec_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [q, transpose_smul, transpose_transpose, smul_mulVec, mulVec_smul, smul_smul, M,
    ← mulVec_mulVec]
  norm_num

public theorem P_diag (hd : (mat (g x)).det ≠ 0) (i w) :
    P g i x (0, Pi.single i w) = (mat (g x))⁻¹ i i • w := by
  rw [P_vert, Finset.sum_eq_single i, Pi.single_eq_same, M, lorenz_symGauge hd,
    smul_mulVec, one_mulVec]
  · simp [quadChar]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, mulVec_zero]
  · simp

private theorem polar {g : G} (hd : (mat g).det ≠ 0) (i j) :
    M g i j + M g j i = ((mat g)⁻¹ i j + (mat g)⁻¹ j i) • 1 := by
  have h := lorenz_symGauge hd (Pi.single i 1 + Pi.single j 1)
  rw [lorenz_add, symGauge_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    lorenz_symGauge hd, lorenz_symGauge hd] at h
  simp [quadChar, add_dotProduct, mulVec_add] at h
  simp only [add_smul] at h ⊢
  unfold M
  linear_combination (norm := abel) h

public theorem divP {v : X → X} (hd : (mat (g x)).det ≠ 0)
    (hg : ContDiffAt ℝ 2 g x) (hv : ContDiffAt ℝ 2 v x) :
    ∑ i, pd i (fun y => P g i y (j1 v y)) x =
      op (fun y => mat (g y)) (A g) v x := by
  simp only [pd_split (P_cd (n := 1) hd hg _) hv, P_vert, Finset.sum_add_distrib, op, A,
    _root_.sum_apply, wavePrincipal]
  rw [add_comm]
  congr 1
  apply smul_right_injective _ (show (1 : ℝ) + 1 ≠ 0 by norm_num)
  beta_reduce
  rw [add_smul, add_smul, one_smul, one_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pd_comm hv j i, ← add_mulVec, polar hd, smul_mulVec, one_mulVec, add_smul]

/-! ### Correction to the field equation -/

private theorem coeff {g : G} (hd : (mat g).det ≠ 0) (i j) :
    einA g i j - (L g j)ᵀ * (q i * dewitt g) =
      (mat g)⁻¹ i j • dewitt g := by
  rw [einA, dewitt_symGauge hd, L, q, Matrix.smul_mul, Matrix.smul_mul, transpose_symGauge_dewitt,
    transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]
  module

/-- Variation of the densitized Einstein tensor. -/
@[expose] public def E (Λ : ℝ) (g h : X → G) (x : X) :=
  fderiv ℝ (ein Λ) (j2 g x) (j2 h x)

private theorem correct {h : X → G} (hd : (mat (g x)).det ≠ 0)
    (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 2 h x) :
    (∑ j, (L (g x) j)ᵀ *ᵥ pd j (fun y => C g y (j1 h y)) x) - E Λ g h x =
      dewitt (g x) *ᵥ op (fun y => mat (g y)) (B Λ g) h x := by
  have high :
      (∑ i, ∑ j, einA (g x) i j *ᵥ pd i (pd j h) x) +
        ∑ j, (L (g x) j)ᵀ *ᵥ C g x (0, fun i => pd j (pd i h) x) =
        dewitt (g x) *ᵥ wavePrincipal (mat (g x))⁻¹ h x := by
    simp only [C_apply, mulVec_neg, Finset.sum_neg_distrib, wavePrincipal, mulVec_sum]
    conv_lhs => rhs; arg 1; rw [Finset.sum_comm]
    simp only [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pd_comm hh j i, mulVec_mulVec _ (q i), mulVec_mulVec, ← sub_mulVec,
      coeff hd, smul_mulVec, mulVec_smul]
  rw [op, mulVec_add, B_apply, mv_inv (dewitt_det hd), ← high, E]
  simp only [pd_split (C_cd hd hg) hh, mulVec_add,
        Finset.sum_add_distrib]
  rw [show j2 h x = (j1 h x, 0) + (0, fun i j => pd i (pd j h) x) from
    Prod.ext (add_zero _).symm (zero_add _).symm, map_add,
    fderiv_ein_hess _ (j2 g x) hd, show (j2 g x).1.1 = g x from rfl]
  abel

/-- Linearized Einstein current with gauge correction. -/
@[expose] public def current (Λ : ℝ) (g : X → G) (v : X → X) (h : X → G) (i : Ix) (x : X) :=
  v x ⬝ᵥ (q i *ᵥ E Λ g h x) + P g i x (j1 v x) ⬝ᵥ C g x (j1 h x)

public theorem div_current [GeometryAPI] {v : X → X} {h : X → G}
    (hd : (mat (g x)).det ≠ 0)
    (hg : ContDiffAt ℝ 3 g x) (hv : ContDiffAt ℝ 2 v x) (hh : ContDiffAt ℝ 3 h x)
    (he : ein Λ (j2 g x) = 0)
    (ha : op (fun y => mat (g y)) (A g) v x = 0) :
    (∀ i, ContDiffAt ℝ 1 (current Λ g v h i) x) ∧
    ∑ i, pd i (current Λ g v h i) x =
      killing (j1 g x) (j1 v x) ⬝ᵥ
        (dewitt (g x) *ᵥ op (fun y => mat (g y)) (B Λ g) h x) := by
  have gv := hv.of_le (show 1 ≤ 2 from by decide)
  have gg := hg.of_le (show 2 ≤ 3 from by decide)
  have gh := hh.of_le (show 2 ≤ 3 from by decide)
  have gP (i) := (P_cd (n := 1) hd gg i).clm_apply (j1_cd hv le_rfl)
  have gC := (C_cd (n := 1) hd (gg.of_le (by decide))).clm_apply (j1_cd gh le_rfl)
  have gE : ContDiffAt ℝ 1 (E Λ g h) x :=
    (coeff_cd hd hg).clm_apply (j2_cd hh le_rfl)
  have gq (i) : ContDiffAt ℝ 1 (fun y => q i *ᵥ E Λ g h y) x := by smooth_at
  refine ⟨fun i => (gv.dotProduct (gq i)).add ((gP i).dotProduct gC), ?_⟩
  have dif {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
      (a : ContDiffAt ℝ 1 f x) := a.differentiableAt (by decide)
  have dq (i) : pd i (fun y => q i *ᵥ E Λ g h y) x = q i *ᵥ pd i (E Λ g h) x :=
    pd_clm_comp (q i).mulVecLin.toContinuousLinearMap (dif gE)
  have de : ∑ i, q i *ᵥ pd i (E Λ g h) x = -(chr (j1 g x) *ᵥ E Λ g h x) := by
    have := dvg_fderiv_ein hg hh hd Λ
    rw [he, mulVec_zero, add_zero, dvg] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [← correct hd (gg.of_le (by decide)) gh]
  unfold current
  simp only [pd_fun_add (dif (gv.dotProduct (gq _))) (dif ((gP _).dotProduct gC)),
    pd_dotProduct (dif gv) (dif (gq _)), pd_dotProduct (dif (gP _)) (dif gC), dq,
    Finset.sum_add_distrib]
  rw [← dotProduct_sum, de, ← sum_dotProduct (v := C g x (j1 h x)), divP hd gg hv, ha]

  rw [zero_dotProduct, zero_add, dotProduct_sub, sub_eq_neg_add]
  congr 1
  · simp only [killing, dotProduct_neg, dot_mv, ← sum_dotProduct, sub_dotProduct, neg_sub]
    rfl
  · simp only [P_apply, mv_dot, dotProduct_sum]

/-! ### Slice current -/

open Coord Constraint

local notation "Y" => V 3

private def b (p : G) (y : ℝ × Y) : X :=
  let m := mat p
  let h := sliceMetric m
  (-2 * h.det * y.1) • sliceNormal m + tx 0 (h⁻¹ *ᵥ y.2)

public def initial (p : G) (y : ℝ × Y) : X :=
  (-sliceLapse (mat p) / dvol p) • (mat p *ᵥ b p y)

section

variable {p : G} (hs : Sliced (mat p))
include hs

public theorem initial_zero {y} (h : initial p y = 0) : y = 0 := by
  have hd := hs.sliceMetric_posDef.det_ne
  have ha : b p y = 0 :=
    mv_inj hs.det_ne (by
      rw [mulVec_zero]
      exact (smul_eq_zero.mp h).resolve_left
        (div_ne_zero (neg_ne_zero.mpr hs.lapse_pos.ne') (dvol_pos hs.det_ne).ne'))
  have hz := congrFun ha 0
  have hs' : y.1 = 0 := by simpa [b, hs.sliceNormal_zero, hs.lapse_pos.ne', hd] using hz
  have hv := congrArg sp ha
  simp only [b, hs', mul_zero, zero_smul, zero_add, sp_tx, sp_zero] at hv
  exact Prod.ext hs' (by rw [← mv_inv hd y.2, hv, mulVec_zero]; rfl)

private theorem charge (u : G) (y) :
    initial p y ⬝ᵥ (q 0 *ᵥ raise p *ᵥ u) =
      bil (mat u) (sliceNormal (mat p)) (b p y) := by
  have dot (X' : X) (t : G) : X' ⬝ᵥ (q 0 *ᵥ t) = (dualMat t *ᵥ X') 0 := by
    rw [dotProduct_comm, show q 0 *ᵥ t = dualMat t 0 from funext (q_mulVec 0 t)]
    rfl
  rw [dot, dualMat_raise, initial, smul_mulVec, mulVec_smul, smul_smul,
    mul_div_cancel₀ _ (dvol_pos hs.det_ne).ne', ← mulVec_mulVec,
    inv_mv hs.det_ne, ← mulVec_mulVec]
  have e : (mat p)⁻¹.col 0 = (mat p)⁻¹ 0 :=
    funext fun i => hs.isSymm.inv.apply _ _
  rw [bil, sliceNormal_eq, e, smul_dotProduct]
  rfl

end

public theorem initial_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : F → G} {y : F → ℝ × Y} {z : F} (hp : ContDiffAt ℝ n p z)
    (hy : ContDiffAt ℝ n y z) (hs : Sliced (mat (p z))) :
    ContDiffAt ℝ n (fun x => initial (p x) (y x)) z := by
  simp only [initial, b]
  smooth_at [ContDiffAt.sliceLapse, ContDiffAt.sliceMetric, ContDiffAt.sliceNormal, dvol_cd]
  · exact hs
  · exact hs.det_ne
  · exact (dvol_pos hs.det_ne).ne'
  · exact hs.sliceMetric_posDef.det_ne

private def couple (y z : ℝ × Y) := y.1 * z.1 + y.2 ⬝ᵥ z.2

private theorem split (u m : Mat 4 4) (Λ) (n v : X) :
    bil (u + Λ • m) n v = bil u n v + Λ * bil m n v := by
  rw [bil, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rfl

private theorem sp_test {u : Mat 4 4} (hu : u.IsSymm) (n : X) {f : Y}
    (hf : ∀ i, f i = bil u n (Pi.single i.succ 1))
    {m : Mat 3 3} (hm : m.IsSymm) (v : Y) :
    bil u n (tx 0 (m *ᵥ v)) = v ⬝ᵥ (m *ᵥ f) := by
  simp only [bil_eq_dot hu, dotProduct_single_one] at hf ⊢
  rw [dot_mv, hm.eq, dotProduct_comm _ f]
  simp [dotProduct, Fin.sum_univ_succ, hf]

@[expose] public def data (g : X → G) (t : ℝ) :=
  sliceData (fun z => mat (g z)) t

variable {t : ℝ} {z : Y}

private theorem flux [SecondAPI] [CurvatureAPI] [GeometryAPI]
    (hg : ContDiffAt ℝ 2 g (tx t z)) (hs : Sliced (mat (g (tx t z)))) (y) :
    initial (g (tx t z)) y ⬝ᵥ (q 0 *ᵥ ein Λ (j2 g (tx t z))) =
      couple y (Res Λ (data g t) z) := by
  have hm := mat_isMetricAt hg hs.det_ne
  have hu : (einstein _ _).IsSymm := hm.isSymm_ricci.sub (hm.isSymm.smul _)
  obtain ⟨hh, hf⟩ := slice_gc (h := fst (data g t)) (k := snd (data g t)) hm hs
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  rw [ein_einstein hg hs.det_ne, charge hs, map_add, mat_ten_of_isSymm hu, map_smul,
    b, bil_add_right, bil_smul_right, split, hs.sliceNormal_unit, split, hs.bil_sliceNormal,
    tx_zero, sp_test hu _ hf hs.sliceMetric_posDef.isSymm.inv]
  simp only [couple, Res, hh, show fst (data g t) z = sliceMetric (mat (g (tx t z))) from rfl]
  ring

private def family (g h : X → G) (t s : ℝ) :=
  data (g + s • h) t

private def state (w : Jet1 G) : Mat 3 3 × Mat 3 3 :=
  (sliceMetric (mat w.1), of fun i j => -bil (mat w.1) (sliceNormal (mat w.1))
    (fun a => chr w a (ix i.succ j.succ)))

private theorem state_eq [SecondAPI] (hg : DifferentiableAt ℝ g (tx t z)) :
    data g t z = state (j1 g (tx t z)) := by
  simp only [data, sliceData, second, acc_tx, state, chr_j1 hg]
  rfl

private theorem state_cd {w : Jet1 G} (hs : Sliced (mat w.1)) :
    ContDiffAt ℝ 3 state w := by
  unfold state bil
  smooth_at [ContDiffAt.sliceMetric, ContDiffAt.sliceNormal, chr_cd]
  · exact hs
  · exact hs.det_ne

variable {h : X → G}

private theorem both [SecondAPI]
    (hg : ContDiffAt ℝ 4 g (tx t z)) (hs : Sliced (mat (g (tx t z))))
    (hh : ContDiffAt ℝ 4 h (tx t z)) :
    ContDiffAt ℝ 3 (Function.uncurry (family g h t)) (0, z) ∧
    ∀ᶠ w in 𝓝 ((0 : ℝ), z), (family g h t w.1).ValidAt w.2 := by
  let f (w : ℝ × Y) := j1 g (tx t w.2) + w.1 • j1 h (tx t w.2)
  have hj : ContDiffAt ℝ 3 f (0, z) := by
    have := j1_cd (m := 3) hg le_rfl
    have := j1_cd (m := 3) hh le_rfl
    unfold f
    smooth_at
  have hs' : Sliced (mat (f (0, z)).1) := by simpa [f]
  have ht : Tendsto (fun w : ℝ × Y => tx t w.2) (𝓝 (0, z)) (𝓝 (tx t z)) := by
    exact (by smooth_at : ContDiffAt ℝ 1 (fun w : ℝ × Y => tx t w.2) (0, z)).continuousAt
  have he := ht.eventually ((hg.eventually (by decide)).and (hh.eventually (by decide)))
  have plus {x} {s : ℝ} (hg : ContDiffAt ℝ 4 g x) (hh : ContDiffAt ℝ 4 h x) :
      ContDiffAt ℝ 1 (g + s • h) x := by smooth_at; decide
  constructor
  · apply ((state_cd hs').comp _ hj).congr_of_eventuallyEq
    filter_upwards [he] with w ⟨a, b⟩
    change data _ t w.2 = _
    rw [state_eq ((plus a b).differentiableAt (by decide)),
      j1_line (a.differentiableAt (by decide)) (b.differentiableAt (by decide))]
    rfl
  · have hm : ContinuousAt (fun w => mat (f w).1) (0, z) :=
      mat.continuous.continuousAt.comp hj.fst.continuousAt
    filter_upwards [he, hm.eventually_sliced hs' (.of_forall fun _ => isSymm_mat _)]
      with w ⟨a, b⟩ hw
    exact validAt_sliceData (mat_isMetricAt (plus a b) hw.det_ne) hw

private theorem varied [SecondAPI] [CurvatureAPI] [GeometryAPI]
    (hg : ContDiffAt ℝ 2 g (tx t z)) (hs : Sliced (mat (g (tx t z))))
    (he : ein Λ (j2 g (tx t z)) = 0)
    (hh : ContDiffAt ℝ 2 h (tx t z)) (y) :
    HasDerivAt (fun s => couple y (Res Λ (family g h t s) z))
      (initial (g (tx t z)) y ⬝ᵥ (q 0 *ᵥ E Λ g h (tx t z))) 0 := by
  have hj : Varies (fun s : ℝ => j2 (g + s • h) (tx t z)) (j2 g (tx t z)) (j2 h (tx t z)) := by
    simp only [j2_line hg hh]
    exact Varies.line _ _
  have ec : ContDiffAt ℝ 1 (ein Λ) (j2 g (tx t z)) :=
    ein_cd contDiffAt_const contDiffAt_id hs.det_ne
  have ic : ContDiffAt ℝ 1 (fun p => initial p y) (g (tx t z)) :=
    initial_cd contDiffAt_id contDiffAt_const hs
  have hv := (hj.fst.fst.map (ic.differentiableAt (by decide))).dot
    ((Varies.const (q 0)).mv (hj.map (ec.differentiableAt (by decide))))
  simp only [he, mulVec_zero, dotProduct_zero, zero_add] at hv
  apply hv.deriv.congr_of_eventuallyEq
  filter_upwards [((hj.fst.fst.clm mat).tendsto.eventually_sliced hs
    (.of_forall fun _ => isSymm_mat _))] with s hs'
  have hh' : ContDiffAt ℝ 2 (g + s • h) (tx t z) := by smooth_at
  exact (flux hh' hs' y).symm

open MeasureTheory

public theorem initial_integral [SecondAPI] [CurvatureAPI] [GeometryAPI] [Change.API]
    {v : X → X} {y : Source} {U : Set Y} (ho : IsOpen U)
    (hy : AdjKernel Λ (data g t) y U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ 4 g (tx t z))
    (hs : ∀ z ∈ U, Sliced (mat (g (tx t z))))
    (he : ∀ z ∈ U, ein Λ (j2 g (tx t z)) = 0)
    (hv : ∀ z ∈ U,
       v (tx t z) = initial (g (tx t z)) (y z) ∧ P g 0 (tx t z) (j1 v (tx t z)) = 0)
    (hh : ∀ z ∈ U, ContDiffAt ℝ 4 h (tx t z))
    (hc : ∃ K ⊆ U, IsCompact K ∧ ∀ z ∈ U, z ∉ K → h =ᶠ[𝓝 (tx t z)] 0) :
    ∫ z in U, current Λ g v h 0 (tx t z) = 0 := by
  have hboth z hz := both (hg z hz) (hs z hz) (hh z hz)
  have var : Adj.Variation U (data g t) (family g h t) := by
    refine ⟨fun z hz => (hboth z hz).1, fun z _ => by simp [family],
      fun z hz => (hboth z hz).2.mono fun _ w => ⟨w.pos, w.symm⟩, ?_⟩
    obtain ⟨K, hk, hc, hv⟩ := hc
    refine ⟨K, hc, hk, fun z hz hk => .of_forall fun s => ?_⟩
    unfold family data
    apply sliceData_congr
    filter_upwards [hv z hz hk] with x hx
    simp [hx]
  rw [← Adj.variation_zero hy ho var]
  refine integral_congr_ae ((ae_restrict_mem ho.measurableSet).mono fun z hz => ?_)
  change current _ _ _ _ _ _ = Adj.pair _ _ z
  rw [current, (hv z hz).1, (hv z hz).2, zero_dotProduct, add_zero]
  apply (varied ((hg z hz).of_le (by decide)) (hs z hz) (he z hz)
    ((hh z hz).of_le (by decide)) (y z)).unique
  have a := Varies.mk rfl (var.hasDerivAt (Λ := Λ) ho hz)
  have d := (a.fst.const_mul (y z).1).add ((Varies.const (y z).2).dot a.snd)
  rw [zero_dotProduct, zero_add] at d
  exact d.deriv

/-! ### Second Cauchy datum -/

private def cutJet (d : Y → X) (z : Y) : Jet1 X :=
  (d z, Fin.cons 0 fun i => pd i d z)

/-- Given the desired value, time derivative ensuring $P_0=0$. -/
public def velocity (g : X → G) (t : ℝ) (d : Y → X) (z : Y) : X :=
  -(((mat (g (tx t z)))⁻¹ 0 0)⁻¹ • P g 0 (tx t z) (cutJet d z))

variable {d : Y → X} (hs : Sliced (mat (g (tx t z))))
include hs

public theorem velocity_cd (hg : ContDiffAt ℝ (n + 1) g (tx t z))
    (hd : ContDiffAt ℝ (n + 1) d z) : ContDiffAt ℝ n (velocity g t d) z := by
  have hP := P_cd hs.det_ne hg 0
  have hc : ContDiffAt ℝ n (cutJet d) z := by
    refine (hd.of_le le_self_add).prodMk (contDiffAt_pi.mpr fun i => ?_)
    cases i using Fin.cases
    · simp only [Fin.cons_zero]
      exact contDiffAt_const
    · simp only [Fin.cons_succ]
      smooth_at
  unfold velocity
  smooth_at
  · exact le_self_add
  · exact hs.det_ne
  · exact hs.inv_neg.ne

public theorem velocity_good {v : X → X} (hv : DifferentiableAt ℝ v (tx t z))
    (hd : (fun y => v (tx t y)) =ᶠ[𝓝 z] d)
    (hw : pd 0 v (tx t z) = velocity g t d z) :
    P g 0 (tx t z) (j1 v (tx t z)) = 0 := by
  have a : j1 v (tx t z) = cutJet d z + (0, Pi.single 0 (velocity g t d z)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, add_zero]
      exact hd.eq_of_nhds
    funext i
    change pd i v (tx t z) = (Fin.cons (α := fun _ => X) 0 (fun j => pd j d z) i) + _
    dsimp only
    cases i using Fin.cases
    · rw [hw, Fin.cons_zero, Pi.single_eq_same, zero_add]
    · rw [← pd_tx_right hv, Fin.cons_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero]
      unfold pd
      rw [hd.fderiv_eq]
  rw [a, map_add, P_diag hs.det_ne, velocity, smul_neg, smul_smul,
    mul_inv_cancel₀ hs.inv_neg.ne, one_smul, add_neg_cancel]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wiring
