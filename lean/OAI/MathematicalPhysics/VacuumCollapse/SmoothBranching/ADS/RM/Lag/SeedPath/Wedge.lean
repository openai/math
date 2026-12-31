module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomLag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat exterior calculus for rank-one perturbations

We write the positive-degree Cartan homotopy equations using only
exterior identities in dimension four. Pull back to flat coordinates,
letting the lag vary affinely; the pullback is the constant-lag pullback
plus a wedge of the path homotopy term. The homotopy equation is the
condition that this answer commute with exterior differentiation.

Here we prove that flat-calculus step in general.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Elementwise Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {P O E F : Type}
  [NormedAddCommGroup O] [NormedSpace ℝ O]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

/-- Probe with lag varying affinely. -/
def probe (l : ℝ) (ξ x : V 4) := l - ξ ⬝ᵥ x

theorem probe_zero (l ξ) : probe l ξ 0 = l := by simp [probe]

theorem cd_probe (l ξ) : ContDiff ℝ ∞ (probe l ξ) :=
  contDiff_const.sub ((dotProductBilin ℝ ℝ ξ).toContinuousLinearMap.contDiff)

/-- Chain rule along the probe. -/
theorem probe_chain {l ξ x} {a : V 4 × ℝ → E}
    (h : DifferentiableAt ℝ a (x, probe l ξ x)) (v : V 4) :
    fderiv ℝ (fun y => a (y, probe l ξ y)) x v
      = fderiv ℝ (fun y => a (y, probe l ξ x)) x v
        - (ξ ⬝ᵥ v) • deriv (fun r => a (x, r)) (probe l ξ x) := by
  let L := (dotProductBilin ℝ ℝ ξ).toContinuousLinearMap
  have hP : HasFDerivAt (probe l ξ) (-L) x := L.hasFDerivAt.const_sub l
  have h1 := (h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hP)).fderiv
  have h2 := (h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hasFDerivAt_const (probe l ξ x) x))).fderiv
  have h3 := (h.hasFDerivAt.comp (probe l ξ x)
    ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))).hasDerivAt.deriv
  simp only [Function.comp_def, id_eq] at h1 h2 h3
  rw [h1, h2, h3]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_smul, ← map_sub]
  congr 1
  change (v, -(ξ ⬝ᵥ v)) = (v, (0 : ℝ)) - (ξ ⬝ᵥ v) • (0, 1)
  simp

/-- Constant coefficient exterior derivative. -/
structure Wedge (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  w : V 4 →L[ℝ] E →L[ℝ] F

namespace Wedge
variable (D : Wedge E F)

def alt : (V 4 →L[ℝ] E) →L[ℝ] F :=
  ∑ i, (D.w (ESU.leg i)).comp (ContinuousLinearMap.apply ℝ E (ESU.leg i))

/-- Exterior derivative at zero. -/
def d (a : V 4 → E) := D.alt (fderiv ℝ a 0)

theorem d_eq (a) : D.d a = ∑ i, D.w (ESU.leg i) (fderiv ℝ a 0 (ESU.leg i)) := by
  rw [d, alt, sum_apply]; rfl

theorem d_add {a b} (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0) :
    D.d (fun x => a x + b x) = D.d a + D.d b := by
  rw [d, d, d, fderiv_fun_add ha hb, map_add]

theorem probe_d {l} {a : V 4 × ℝ → E} (h : DifferentiableAt ℝ a (0, l)) (ξ) :
    D.d (fun x => a (x, probe l ξ x)) =
      D.d (fun x => a (x, l)) - D.w ξ (deriv (fun r => a (0, r)) l) := by
  have hc := probe_chain (ξ := ξ) (x := 0) (l := l) (a := a) (by rwa [probe_zero])
  simp only [probe_zero] at hc
  simp only [d_eq, hc, map_sub, Finset.sum_sub_distrib, map_smul]
  congr 1
  have he : ∑ i, (ξ ⬝ᵥ ESU.leg i) • ESU.leg i = ξ := by
    ext i
    simp [ESU.leg, Pi.single_apply]
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, sum_apply, smul_apply]

end Wedge

structure ExactPair (D : Wedge O E) (D' : Wedge E F) : Prop where
  sq (ξ x) : D'.w ξ (D.w ξ x) = 0
  test (x) : (∀ ξ, D'.w ξ x = 0) → x = 0

namespace ExactPair
variable {D : Wedge O E} {D' : Wedge E F} (h : ExactPair D D')
include h

theorem anti (ξ η x) : D'.w ξ (D.w η x) = - D'.w η (D.w ξ x) := by
  have t := h.sq (η + ξ) x
  simpa only [map_add, add_apply, h.sq, add_zero, zero_add,
    add_eq_zero_iff_eq_neg] using t

theorem anti_d {a} (ha : DifferentiableAt ℝ a 0) (ξ) :
    D'.d (fun x => D.w ξ (a x)) = - D'.w ξ (D.d a) := by
  simp only [Wedge.d_eq, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he := ((D.w ξ).hasFDerivAt.comp 0 ha.hasFDerivAt).fderiv
  rw [Function.comp_def] at he
  rw [he]
  exact h.anti _ _ _

/-- Rank perturbation argument for the Cartan formula. -/
theorem closure {a : V 4 × ℝ → E} {b : V 4 × ℝ → O} {a' : F} {b' : E} {l : ℝ}
    (ha : DifferentiableAt ℝ a (0, l)) (hb : DifferentiableAt ℝ b (0, l))
    (he : ∀ ξ, D'.d (fun x => a (x, probe l ξ x) + D.w ξ (b (x, probe l ξ x)))
      = a' + D'.w ξ b') :
    HasDerivAt (fun r => a (0, r)) (-(D.d (fun x => b (x, l)) + b')) l := by
  have main (ξ) : D'.d (fun x => a (x, l)) - D'.w ξ (deriv (fun r => a (0, r)) l)
      - D'.w ξ (D.d (fun x => b (x, l))) = a' + D'.w ξ b' := by
    have hu : DifferentiableAt ℝ (fun x => (x, probe l ξ x)) 0 :=
      differentiableAt_id.prodMk ((cd_probe l ξ).differentiable (by simp)).differentiableAt
    have hd : DifferentiableAt ℝ (fun x => a (x, probe l ξ x)) 0 :=
      DifferentiableAt.comp (g := a) 0 (by simpa only [probe_zero]) hu
    have hd' : DifferentiableAt ℝ (fun x => b (x, probe l ξ x)) 0 :=
      DifferentiableAt.comp (g := b) 0 (by simpa only [probe_zero]) hu
    have hd'' := (D.w ξ).differentiableAt.comp _ hd'
    rw [Function.comp_def] at hd''
    rw [← he ξ, D'.d_add hd hd'', h.anti_d hd',
        D'.probe_d ha, D.probe_d hb, map_sub, h.sq, sub_zero, sub_eq_add_neg]
  have ha' : D'.d (fun x => a (x, l)) = a' := by simpa using (main 0)
  have hd : DifferentiableAt ℝ (fun r => a (0, r)) l :=
    ha.comp _ ((differentiableAt_const (0 : V 4)).prodMk differentiableAt_id)
  have ht : deriv (fun r => a (0, r)) l + (D.d (fun x => b (x, l)) + b') = 0 := by
    apply h.test
    intro ξ
    rw [map_add, map_add]
    have e := main ξ
    rw [ha', sub_sub, sub_eq_add_neg, add_right_inj] at e
    rw [← add_assoc, ← e, add_neg_cancel]
  rw [← add_eq_zero_iff_eq_neg.mp ht]
  exact hd.hasDerivAt

end ExactPair

def twoLinear : (Fin 4 → Fin 4 → E) →ₗ[ℝ] Two E where
  toFun := two
  map_add' := by
    intro a b
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  map_smul' := by
    intro c a
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl

def triLinear : (Fin 4 → Fin 4 → Fin 4 → E) →ₗ[ℝ] Tri E where
  toFun := tri
  map_add' := by intro a b; funext i; fin_cases i <;> rfl
  map_smul' := by intro a b; funext i; fin_cases i <;> rfl

def bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ O]
    {f : O → E → F} (hf : IsBilinearMap ℝ f) :
    O →L[ℝ] E →L[ℝ] F :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp hf.toLinearMap).toContinuousLinearMap

def bot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Wedge ℝ E := ⟨0⟩

section
variable [IconAPI] [FiniteDimensional ℝ E]

variable (E) in
def D₀ : Wedge E (Frm E) := ⟨bi (Icon.real E).w₀_bil⟩

variable (E) in
def D₁ : Wedge (Frm E) (Two E) := ⟨bi (Icon.real E).w₁_bil⟩

variable (E) in
def D₂ : Wedge (Two E) (Tri E) := ⟨bi (Icon.real E).w₂_bil⟩

variable (E) in
theorem exact₀ : ExactPair (bot E) (D₀ E) :=
  ⟨fun ξ _ => map_zero ((D₀ E).w ξ), (Icon.real E).test₀⟩

variable (E) in
theorem exact₁ : ExactPair (D₀ E) (D₁ E) :=
  ⟨(Icon.real E).ww₀, (Icon.real E).test₁⟩

variable (E) in
theorem exact₂ : ExactPair (D₁ E) (D₂ E) :=
  ⟨(Icon.real E).ww₁, (Icon.real E).test₂⟩

theorem D₀_eq (a) : (D₀ E).d a = parts a 0 := by
  rw [Wedge.d_eq]
  change ∑ i, (fun j => ESU.leg i j • parts a 0 i) = _
  ext j
  simp [ESU.leg, Pi.single_apply]

theorem D₁_eq (a) : (D₁ E).d a = d₁ (parts a 0) := by
  rw [Wedge.d_eq]
  let f := parts a 0
  change ∑ i, twoLinear (fun j k => ESU.leg i j • f i k - ESU.leg i k • f i j) =
    twoLinear (fun j k => f j k - f k j)
  rw [← map_sum]
  apply congrArg
  ext j k
  simp [Finset.sum_sub_distrib, ESU.leg, Pi.single_apply]

theorem D₂_eq (a) : (D₂ E).d a = d₂ (parts a 0) := by
  rw [Wedge.d_eq]
  let f := parts a 0
  change ∑ i, triLinear (fun j k l => ESU.leg i j • (f i).get k l +
      ESU.leg i k • (f i).get l j + ESU.leg i l • (f i).get j k) =
    triLinear (fun j k l => (f j).get k l + (f k).get l j + (f l).get j k)
  rw [← map_sum]
  apply congrArg
  ext j k l
  simp [Finset.sum_add_distrib, ESU.leg, Pi.single_apply]

end

/-! ## ESU steps -/

set_option genSizeOf false in
set_option genInjectivity false in
structure Bundle (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pull : Mat 4 4 → E →L[ℝ] E
  one (x) : pull 1 x = x
  mul (M N x) : pull (M * N) x = pull N (pull M x)

set_option genSizeOf false in
set_option genInjectivity false in
/-- One exterior derivative, together with its wedge and contraction,
pullback to coordinates, and rank-one perturbation formula. -/
structure Step (A : Bundle E) (B : Bundle F) where
  D : Wedge E F
  ins : V 4 →L[ℝ] F →L[ℝ] E
  extD : (ESU → E) → ESU → F
  smooth : ContDiff ℝ ∞ A.pull
  rank (M) (v ξ) (x) : B.pull (M + Matrix.vecMulVec v ξ) x =
    B.pull M x + D.w ξ (A.pull M (ins v x))
  cm {f} : Cm ESU ∞ f → Cm ESU ∞ (extD f)
  commute {f g} : Cm ESU ∞ f → Cd (flat 4) ESU ∞ g →
    D.d (fun x => A.pull (ESU.frameJac g x) (f (g x))) =
      B.pull (ESU.frameJac g 0) (extD f (g 0))

variable {A : Bundle O} {B : Bundle E} {C : Bundle F}

namespace Step

def kernel (S : Step B C) (M : Mat 4 4) (v : V 4) : F →L[ℝ] E := (B.pull M).comp (S.ins v)

theorem cd_kernel (S : Step B C) : ContDiff ℝ ∞ (Function.uncurry S.kernel) :=
  (S.smooth.comp contDiff_fst).clm_comp (S.ins.contDiff.comp contDiff_snd)

theorem point (S : Step A B) (T : Step B C) (h : ExactPair S.D T.D)
    {f} (hf : Cm ESU ∞ f)
    {g : V 4 × ℝ → ESU} {M : V 4 × ℝ → Mat 4 4} {v : V 4 × ℝ → V 4}
    (hg : ContDiff ℝ ∞ (fun z => f (g z)))
    (hM : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ v)
    (l)
    (hp : ∀ ξ, Cd (flat 4) ESU ∞ (fun x => g (x, probe l ξ x)))
    (hr : ∀ ξ x, ESU.frameJac (fun y => g (y, probe l ξ y)) x =
      M (x, probe l ξ x) + Matrix.vecMulVec (v (x, probe l ξ x)) ξ) :
    HasDerivAt (fun r => B.pull (M (0, r)) (f (g (0, r))))
      (-(S.D.d (fun x => S.kernel (M (x, l)) (v (x, l)) (f (g (x, l)))) +
        T.kernel (M (0, l)) (v (0, l)) (T.extD f (g (0, l))))) l := by
  let a z := B.pull (M z) (f (g z))
  let b z := S.kernel (M z) (v z) (f (g z))
  have ha : ContDiff ℝ ∞ a := (T.smooth.comp hM).clm_apply hg
  have hb : ContDiff ℝ ∞ b := (S.cd_kernel.comp (hM.prodMk hv)).clm_apply hg
  refine h.closure (a := a) (b := b)
    (a' := C.pull (M (0, l)) (T.extD f (g (0, l))))
    (ha.differentiable (by simp) _) (hb.differentiable (by simp) _) ?_
  intro ξ
  have he := T.commute hf (hp ξ)
  simp only [hr, probe_zero, S.rank, T.rank] at he
  exact he

end Step

/-! ## Concrete steps -/

def getLinear (i j : Fin 4) : Two E →ₗ[ℝ] E where
  toFun x := x.get i j
  map_add' := by
    intro x y
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact neg_add _ _ | exact (zero_add (0:E)).symm
  map_smul' := by
    intro c x
    rw [RingHom.id_apply]
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (smul_neg c _).symm | exact (smul_zero c).symm

theorem get_add (x y : Two E) (i j) : (x+y).get i j = x.get i j + y.get i j :=
  map_add (getLinear i j) x y

theorem get_smul (c : ℝ) (x : Two E) (i j) : (c • x).get i j = c • x.get i j :=
  map_smul (getLinear i j) c x

def pullTwoLinear (M : Mat 4 4) : Two E →ₗ[ℝ] Two E where
  toFun := pull₂ M
  map_add' x y := Two.ext fun i j => by
    simp only [get_add, pull₂_get, sum4_eq, smul_add, Finset.sum_add_distrib]
  map_smul' c x := Two.ext fun i j => by
    simp only [RingHom.id_apply, get_smul, pull₂_get, sum4_eq, Finset.smul_sum,
      smul_comm (_ : ℝ) c]

def pushLinear (M : Mat 4 4) : Frm E →ₗ[ℝ] Frm E where
  toFun := push M
  map_add' x y := by
    ext i
    simp only [push, sum4_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, push, sum4_eq, Pi.smul_apply, Finset.smul_sum,
      smul_comm (_ : ℝ) c]

section
variable (E)

def B₀ : Bundle E := ⟨fun _ => .id ℝ E, fun _ => rfl, fun _ _ _ => rfl⟩

variable [FiniteDimensional ℝ E]

def B₁ : Bundle (Frm E) :=
  ⟨fun M => (pushLinear Mᵀ).toContinuousLinearMap, pull₁_one, pull₁_mul⟩

def B₂ : Bundle (Two E) :=
  ⟨fun M => (pullTwoLinear M).toContinuousLinearMap, pull₂_one, pull₂_mul⟩

def B₃ : Bundle (Tri E) :=
  ⟨fun M => (pushLinear M.adjugate).toContinuousLinearMap, pull₃_one, pull₃_mul⟩

theorem smooth₁ : ContDiff ℝ ∞ (B₁ E).pull := by
  refine contDiff_clm_apply_iff.mpr (fun x => contDiff_pi.mpr fun i => ?_)
  change ContDiff _ _ (fun M : Mat 4 4 => sum4 fun j => M j i • x j)
  simp only [sum4_eq]
  exact ContDiff.sum fun j _ => (contDiff_apply_apply ℝ ℝ j i).smul contDiff_const

theorem smooth₂ : ContDiff ℝ ∞ (B₂ E).pull := by
  refine contDiff_clm_apply_iff.mpr (fun x => ?_)
  let f (M : Mat 4 4) i j := sum4 fun a => sum4 fun b => M a i • M b j • x.get a b
  change ContDiff _ _ (twoLinear.toContinuousLinearMap ∘ f)
  apply ContinuousLinearMap.contDiff _ |>.comp
  refine contDiff_pi.mpr (fun i => contDiff_pi.mpr fun j => ?_)
  simp only [f, sum4_eq]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    (contDiff_apply_apply ℝ ℝ a i).smul
      ((contDiff_apply_apply ℝ ℝ b j).smul contDiff_const)

end

section
variable (E)

def Sbot : Step (B₀ ℝ) (B₀ E) where
  D := bot E
  ins := 0
  extD _ _ := 0
  smooth := contDiff_const
  rank _ _ _ x := (add_zero x).symm
  cm _ := cm_const
  commute _ _ := by simp [Wedge.d_eq, bot]

variable [FiniteDimensional ℝ E] [IconAPI] [GeoExterior]

def S₀ : Step (B₀ E) (B₁ E) where
  D := D₀ E
  ins := bi (Icon.real E).i₁_bil
  extD := Ed
  smooth := contDiff_const
  rank := (Icon.real E).rank₁
  cm hf x := cmAt_Ed le_rfl (hf x)
  commute hf hg := by
    rw [D₀_eq]
    exact parts_comp_frameJac ((hf _).of_le (by simp)) ((hg _).of_le (by simp))

def S₁ : Step (B₁ E) (B₂ E) where
  D := D₁ E
  ins := bi (Icon.real E).i₂_bil
  extD := Ed₁
  smooth := smooth₁ E
  rank := (Icon.real E).rank₂
  cm hf x := cmAt_Ed₁ le_rfl (hf x)
  commute hf hg := by
    rw [D₁_eq]
    exact parts_pull₁_frameJac ((hf _).of_le (by simp)) ((hg _).of_le (WithTop.coe_le_coe.mpr le_top))

def S₂ : Step (B₂ E) (B₃ E) where
  D := D₂ E
  ins := bi (Icon.real E).i₃_bil
  extD := Ed₂
  smooth := smooth₂ E
  rank := (Icon.real E).rank₃
  cm hf x := cmAt_Ed₂ le_rfl (hf x)
  commute hf hg := by
    rw [D₂_eq]
    exact parts_pull₂_frameJac ((hf _).of_le (by simp)) ((hg _).of_le (WithTop.coe_le_coe.mpr le_top))

end

/-! ## Constant coefficient maps -/

variable (L : E →L[ℝ] E)

def mapRows {n : ℕ} : (Fin n → E) →L[ℝ] (Fin n → E) :=
  .pi fun i => L.comp (.proj i)

def mapTwo : Two E →L[ℝ] Two E :=
  (mapRows L).prodMap (mapRows L)

theorem get_map (x : Two E) (i j) : (mapTwo L x).get i j = L (x.get i j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (map_neg L _).symm | exact (map_zero L).symm

theorem map_two (x) : mapTwo L (two x) = two (fun i j => L (x i j)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

theorem map_pull₁ (M x) : pull₁ M (mapRows L x) = mapRows L (pull₁ M x) := by
  ext i
  change sum4 (fun j => M j i • L (x j)) = L (sum4 fun j => M j i • x j)
  simp only [sum4_eq, map_sum, map_smul]

theorem map_pull₂ (M x) : pull₂ M (mapTwo L x) = mapTwo L (pull₂ M x) := by
  simp only [pull₂, map_two, get_map, sum4_eq, map_sum, map_smul]

variable [IconAPI] [GeoExterior] [FiniteDimensional ℝ E]

theorem map_kernel₀ (M v x) :
    (S₀ E).kernel M v (mapRows L x) = L ((S₀ E).kernel M v x) := by
  change ∑ i, v i • L (x i) = L (∑ i, v i • x i)
  simp only [map_sum, map_smul]

theorem map_kernel₁ (M v x) :
    (S₁ E).kernel M v (mapTwo L x) = mapRows L ((S₁ E).kernel M v x) := by
  change pull₁ M (Icon.i₂ v (mapTwo L x)) = mapRows L (pull₁ M (Icon.i₂ v x))
  rw [← map_pull₁]
  apply congrArg
  ext j
  change _ = L (Icon.i₂ v x j)
  simp only [Icon.i₂, get_map, map_sum, map_smul]

theorem map_kernel₂ (M v x) :
    (S₂ E).kernel M v (mapRows L x) = mapTwo L ((S₂ E).kernel M v x) := by
  change pull₂ M (Icon.i₃ v (mapRows L x)) = mapTwo L (pull₂ M (Icon.i₃ v x))
  rw [← map_pull₂]
  apply congrArg
  have he : Icon.w₁ v (mapRows L x) = mapTwo L (Icon.w₁ v x) := by
    simp only [Icon.w₁, w11, map_two, map_sub, map_smul]
    rfl
  simp only [Icon.i₃, he]
  change -mapTwo L ((Icon.w₁ v x).2, (Icon.w₁ v x).1) =
    mapTwo L (-((Icon.w₁ v x).2, (Icon.w₁ v x).1))
  rw [map_neg]

end

/-!
## Temporal cutoff and averaging

Integration/differentiation steps for Cartan formulas. `Batch`
represents averages over compact vectors and a finite index,
with smooth weights.

-/

variable {I X : Type} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

set_option genSizeOf false in
set_option genInjectivity false in
structure Batch (I X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] where
  μ : Measure X
  wt : I → X → ℝ
  fin : IsFiniteMeasure μ
  compact : ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K
  cd (i) : ContDiff ℝ ∞ (wt i)

namespace Batch
variable (b : Batch I X)

def mix (f : I → X → E) (x) := ∑ i, b.wt i x • f i x

def avg (f : I → X → E) := ∫ x, b.mix f x ∂b.μ

variable {f g : I → X → E}

omit [Fintype I] [NormedSpace ℝ E] in
theorem int {h : X → E} (hc : Continuous h) : Integrable h b.μ := by
  have := b.fin
  obtain ⟨K, hK, ha⟩ := b.compact
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hc.continuousOn.integrableOn_compact hK

theorem int_mix (hf : ∀ i, Continuous (f i)) : Integrable (b.mix f) b.μ :=
  b.int (continuous_finsetSum _ fun i _ => (b.cd i).continuous.smul (hf i))

theorem eq_sum (hf : ∀ i, Continuous (f i)) :
    b.avg f = ∑ i, ∫ x, b.wt i x • f i x ∂b.μ :=
  integral_finsetSum _ (fun i _ => b.int ((b.cd i).continuous.smul (hf i)))

theorem add (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    b.avg (fun i x => f i x + g i x) = b.avg f + b.avg g := by
  rw [avg, avg, avg, ← integral_add (b.int_mix hf) (b.int_mix hg)]
  simp only [mix, smul_add, Finset.sum_add_distrib]

omit [OpensMeasurableSpace X] in
theorem neg (f : I → X → E) :
    b.avg (fun i x => -f i x) = -b.avg f := by
  rw [avg, avg, ← integral_neg]
  simp only [mix, smul_neg, Finset.sum_neg_distrib]

theorem map [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) (hf : ∀ i, Continuous (f i)) :
    b.avg (fun i x => L (f i x)) = L (b.avg f) := by
  rw [avg, avg, ← L.integral_comp_comm (b.int_mix hf)]
  simp only [mix, map_sum, map_smul]

variable {a : P → I → X → E}

theorem rule {p} (ha : ∀ i x, ContDiffAt ℝ ∞ (fun z : P × X => a z.1 i z.2) (p, x)) :
    Leibniz b.μ (fun y => b.mix (a y)) p := by
  obtain ⟨K, hK, hμ⟩ := b.compact
  have := b.fin
  refine leibniz hK hμ continuous_id (read := id) (fun _ => rfl) (fun x _ => ?_)
  exact ContDiffAt.sum (fun i _ =>
    ((b.cd i).contDiffAt.comp _ contDiffAt_snd).smul (ha i x))

theorem cdAt {a : P → I → X → E} {p}
    (ha : ∀ i x, ContDiffAt ℝ ∞ (fun z : P × X => a z.1 i z.2) (p, x)) :
    ContDiffAt ℝ ∞ (fun y => b.avg (a y)) p :=
  (b.rule ha).smooth

theorem smooth (ha : ∀ i, ContDiff ℝ ∞ (fun z : P × X => a z.1 i z.2)) :
    ContDiff ℝ ∞ (fun y => b.avg (a y)) :=
  contDiff_iff_contDiffAt.mpr fun _ => b.cdAt fun i _ => (ha i).contDiffAt

theorem diff (ha : ∀ i, ContDiff ℝ ∞ (fun z : P × X => a z.1 i z.2)) (p v) :
    fderiv ℝ (fun y => b.avg (a y)) p v =
      b.avg (fun i x => fderiv ℝ (fun y => a y i x) p v) := by
  rw [avg, show (fun y => b.avg (a y)) = fun y => ∫ x, b.mix (a y) x ∂b.μ from rfl,
      (b.rule (a := a) (fun i _ => (ha i).contDiffAt)).deriv]
  refine integral_congr_ae (.of_forall (fun x => ?_))
  beta_reduce
  have hd (i) : DifferentiableAt ℝ (fun y => a y i x) p :=
    ((ha i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p
  have hs : HasFDerivAt (fun y => b.mix (a y) x)
      (∑ i, b.wt i x • fderiv ℝ (fun y => a y i x) p) p :=
    HasFDerivAt.fun_sum (fun i _ => (hd i).hasFDerivAt.const_smul _)
  rw [hs.fderiv, sum_apply]
  rfl

theorem deriv_avg {a : ℝ → I → X → E}
    (ha : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X => a z.1 i z.2)) (p) :
    HasDerivAt (fun y => b.avg (a y))
      (b.avg (fun i x => deriv (fun y => a y i x) p)) p := by
  have h := ((b.smooth ha).differentiable (by simp) p).hasFDerivAt.hasDerivAt
  rw [b.diff ha] at h
  exact h

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem diff_cd {f : P × X → E} (hf : ContDiff ℝ ∞ f) (p : P) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => f (y, x)) p) :=
  ContDiff.fderiv (f := fun x y => f (y, x))
    (hf.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const le_rfl

theorem d_avg [CompleteSpace E] [CompleteSpace F]
    (D : Wedge E F) {a : V 4 → I → X → E}
    (ha : ∀ i, ContDiff ℝ ∞ (fun z : V 4 × X => a z.1 i z.2)) :
    D.d (fun y => b.avg (a y)) = b.avg (fun i x => D.d (fun y => a y i x)) := by
  let f i x := fderiv ℝ (fun y => a y i x) 0
  have hf (i) : Continuous (f i) := (diff_cd (ha i) 0).continuous
  have he : fderiv ℝ (fun y => b.avg (a y)) 0 = b.avg f := by
    apply ContinuousLinearMap.ext
    intro v
    rw [b.diff ha]
    exact b.map (ContinuousLinearMap.apply ℝ E v) hf
  rw [Wedge.d, he, ← b.map D.alt hf]
  rfl

end Batch

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem Wedge.cd_d (D : Wedge E F)
    {a : V 4 × X → E} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => D.d (fun y => a (y, x))) :=
  D.alt.contDiff.comp (Batch.diff_cd ha 0)

/-! ## The temporal cutoff -/

namespace Time

open Real

def bump (l : ℝ) :=
  smoothTransition (l - 1/16) * smoothTransition (1/4 - l)

theorem cd_bump : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem nonneg_bump (l) : 0 ≤ bump l :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem pos_bump {l} (h : l ∈ Ioo (1/16) (1/4)) : 0 < bump l :=
  mul_pos (smoothTransition.pos_of_pos (sub_pos.mpr h.1))
    (smoothTransition.pos_of_pos (sub_pos.mpr h.2))

def mass := ∫ l in (0:ℝ)..(1/4), bump l

theorem pos_mass : 0 < mass := by
  refine intervalIntegral.integral_pos (by norm_num) cd_bump.continuous.continuousOn
    (fun l _ => nonneg_bump l) ⟨1/8, ⟨by norm_num, by norm_num⟩, pos_bump ?_⟩
  exact ⟨by norm_num, by norm_num⟩

def φ (l) := mass⁻¹ * bump l

theorem cd_φ : ContDiff ℝ ∞ φ := contDiff_const.mul cd_bump

theorem early_φ {l} (h : l ≤ 1/16) : φ l = 0 := by
  rw [φ, bump, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]; simp

theorem late_φ {l} (h : 1/4 ≤ l) : φ l = 0 := by
  rw [φ, bump, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]; simp

def b (l : ℝ) := ∫ r in l..(1/4), φ r

theorem deriv_b (l) : HasDerivAt b (-φ l) l :=
  intervalIntegral.integral_hasDerivAt_left (cd_φ.continuous.intervalIntegrable _ _)
    cd_φ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    cd_φ.continuous.continuousAt

theorem cd_b : ContDiff ℝ ∞ b := by
  refine (contDiff_succ_iff_deriv (n := ∞)).mpr
    ⟨fun l => (deriv_b l).differentiableAt, (fun h => by cases h), ?_⟩
  have h : deriv b = -φ := funext fun l => (deriv_b l).deriv
  rw [h]; exact cd_φ.neg

theorem b_zero : b 0 = 1 := by
  unfold b φ
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ pos_mass.ne'

theorem late_b {l} (h : 1/4 ≤ l) : b l = 0 := by
  rw [b, intervalIntegral.integral_of_ge h, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  exact fun r hr => late_φ hr.1.le

theorem trunc {f : ℝ → E} (hf : ∀ l, 1/4 ≤ l → f l = 0) :
    (∫ l in Ioi (0:ℝ), f l) = ∫ l in (0:ℝ)..(1/4), f l := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ h => h.1) (fun l hl => hf l (le_of_not_gt fun h => hl.2 ⟨hl.1, h.le⟩))

theorem nonneg_φ (l) : 0 ≤ φ l := mul_nonneg (inv_nonneg.mpr pos_mass.le) (nonneg_bump _)

theorem cutoff : Cutoff φ b where
  smooth := cd_φ
  supp h := ⟨le_of_not_gt fun e => h (early_φ e.le), le_of_not_gt fun e => h (late_φ e.le)⟩
  nonneg := nonneg_φ
  pos h := mul_pos (inv_pos.mpr pos_mass) (pos_bump h)
  mass := (trunc (fun _ => late_φ)).trans b_zero
  b_cont := cd_b.continuous
  b_supp h := le_of_not_gt fun e => h (late_b e.le)
  b_mass := by
    rw [trunc (fun _ => late_b)]
    apply ne_of_gt
    exact intervalIntegral.integral_pos (by norm_num) cd_b.continuous.continuousOn
      (fun _ hl => intervalIntegral.integral_nonneg hl.2 (fun _ _ => nonneg_φ _))
      ⟨0, ⟨le_rfl, by norm_num⟩, by rw [b_zero]; exact zero_lt_one⟩

def timeBatch : Batch Unit ℝ where
  μ := volume.restrict (Ioc 0 (1/4))
  wt _ := b
  fin := by infer_instance
  compact := ⟨Icc 0 (1/4), isCompact_Icc,
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)⟩
  cd _ := cd_b

def delay (f : ℝ → E) := timeBatch.avg (fun _ => f)

theorem delay_short (f : ℝ → E) :
    delay f = ∫ l in (0:ℝ)..(1/4), b l • f l := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp [delay, Batch.avg, Batch.mix, timeBatch]

theorem delay_eq (f : ℝ → E) :
    delay f = ∫ l in Ioi (0:ℝ), b l • f l := by
  rw [delay_short, trunc]
  exact fun _ h => by rw [late_b h, zero_smul]

theorem parts [CompleteSpace E] {f g : ℝ → E}
    (hd : ∀ l, HasDerivAt f (-g l) l) (hg : Continuous g) :
    delay g = f 0 - ∫ l in Ioi (0:ℝ), φ l • f l := by
  rw [delay_short, trunc (fun l hl => by rw [late_φ hl, zero_smul])]
  let u l := b l • g l
  let v l := φ l • f l
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun l => (hd l).continuousAt
  have hu : Continuous u := cd_b.continuous.smul hg
  have hv : Continuous v := cd_φ.continuous.smul hf
  have hD l : HasDerivAt (fun l => b l • f l) (-(u l + v l)) l := by
    simpa only [u, v, smul_neg, neg_smul, neg_add] using! (deriv_b l).smul (hd l)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => hD l)
    ((hu.add hv).neg.intervalIntegrable 0 (1/4))
  rw [late_b le_rfl, b_zero, zero_smul, one_smul, zero_sub,
      intervalIntegral.integral_neg, neg_inj,
      intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at he
  exact eq_sub_of_add_eq he

end Time

open Time

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem Wedge.ibp [CompleteSpace E] [CompleteSpace O] (D : Wedge O E)
    {f g : ℝ → E} {a : V 4 → ℝ → O} (hg : Continuous g)
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hd : ∀ l, HasDerivAt f (-(D.d (fun x => a x l) + g l)) l) :
    D.d (fun x => delay (a x)) + delay g = f 0 - ∫ l in Ioi (0:ℝ), φ l • f l := by
  have hc := (D.cd_d ha).continuous
  refine Eq.trans ?_ (Time.parts hd (hc.add hg))
  unfold delay
  rw [timeBatch.d_avg D (a := fun x (_ : Unit) => a x) (fun _ => ha)]
  exact (timeBatch.add (fun _ => hc) (fun _ => hg)).symm

theorem Batch.integrated [CompleteSpace E] [CompleteSpace O]
    (b : Batch I X) (D : Wedge O E)
    {f g : ℝ → I → X → E} {a : V 4 → ℝ → I → X → O}
    (hf : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X => f z.1 i z.2))
    (hg : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × X => g z.1 i z.2))
    (ha : ∀ i, ContDiff ℝ ∞ (fun z : (V 4 × ℝ) × X => a z.1.1 z.1.2 i z.2))
    (hd : ∀ i y l, HasDerivAt (fun r => f r i y)
      (-(D.d (fun x => a x l i y) + g l i y)) l) :
    D.d (fun x => delay fun l => b.avg (a x l)) + delay (fun l => b.avg (g l)) =
      b.avg (f 0) - ∫ l in Ioi (0:ℝ), φ l • b.avg (f l) := by
  apply D.ibp (f := fun l => b.avg (f l)) (b.smooth hg).continuous
  · exact b.smooth (a := Function.uncurry a) ha
  intro l
  have ha' (i) : ContDiff ℝ ∞ (fun z : V 4 × X => a z.1 l i z.2) :=
    (ha i).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hc (i) : Continuous (fun y => D.d (fun x => a x l i y)) :=
    (D.cd_d (ha' i)).continuous
  have hg' (i) : Continuous (g l i) := (hg i).continuous.comp (continuous_const.prodMk continuous_id)
  rw [b.d_avg D (a := fun x => a x l) ha', ← b.add hc hg', ← b.neg]
  have h := b.deriv_avg hf l
  simp_rw [(hd _ _ _).deriv] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath
