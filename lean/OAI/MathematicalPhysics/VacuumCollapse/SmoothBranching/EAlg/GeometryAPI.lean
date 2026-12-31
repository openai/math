module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The metric Euler operator

Bridge between the ordinary chart operators (`Coord`) and the first-order
action in `Tensor`. See Ma2.1. We use the actual Einstein normalization
($\mathrm{Ein} + \Lambda g$), not twice this; the density uses the symmetric
dual convention throughout, so e.g. off-diagonal components are doubled.

Also here:
* homogeneities under constant metric scaling;
* the positive TT residue on the real cone and crossing identity;
* `fderiv_lag`, `fderiv_moms_symm`, `ein_divJ`, `fderiv_ein_divJ`:
  nonlinear and linearized variational identities (`Varies` is a small
  toolbox for taking variations);
* `GeometryAPI`: differential identities, Bianchi, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix WJ
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

/-! ### Comparison to first-order chart operators -/

section

variable {g : X → G} {x : X}

theorem mat_isMetricAt {n : ℕ∞ω} (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    Coord.IsMetricAt n (fun y => mat (g y)) x :=
  ⟨mat.contDiff.contDiffAt.fun_comp x hg, .of_forall (fun _ => isSymm_mat _), h⟩

theorem chr_j1 (hg : DifferentiableAt ℝ g x) (i a b) :
    chr (j1 g x) i (ix a b) = Coord.christ (fun y => mat (g y)) x i a b := by
  rw [chr_ix, Coord.christ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [pd_clm_comp mat hg, pd_clm_comp mat hg, pd_clm_comp mat hg, mul_comm (2:ℝ)⁻¹,
    div_eq_mul_inv]; rfl

theorem killing_j1 (hg : DifferentiableAt ℝ g x) (v : X → X) :
    mat (killing (j1 g x) (j1 v x)) =
      (-1/2 : ℝ) • Coord.symgrad (fun y => mat (g y)) v x := by
  ext i j
  simp only [mat_apply, killing_ix, chr_j1 hg, Matrix.smul_apply, smul_eq_mul, Coord.symgrad,
    of_apply]
  simp only [j1, grad]
  ring

theorem lie_j1 (hg : DifferentiableAt ℝ g x) (v : X → X) :
    mat (lie (j1 g x) (j1 v x)) = Coord.lieDeriv v (fun y => mat (g y)) x := by
  ext i j
  rw [mat_apply, lie_ix, Coord.lieDeriv, fderiv_apply_eq_sum_pd]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, pd_clm_comp mat hg,
    smul_eq_mul, Matrix.mul_apply, transpose_apply, jacmat_apply, mat_apply, j1, grad,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ix_swap j k, add_assoc, mul_comm (pd j v x k)]

theorem lie_killing_j1 (hg : DifferentiableAt ℝ g x)
    (h : (mat (g x)).det ≠ 0)
    {v : X → X} (hv : DifferentiableAt ℝ v x) :
    lie (j1 g x) (j1 v x) = (-2 : ℝ) • killing (j1 g x)
      (j1 (fun y => mat (g y) *ᵥ v y) x) := by
  rw [lie_killing (g := j1 g x) h]
  refine congrArg ((-2 : ℝ) • ·) (congrArg (killing _) (Prod.ext rfl (funext fun i => ?_)))
  have hm : DifferentiableAt ℝ (fun y => mat (g y)) x :=
    mat.differentiableAt.comp x hg
  simp only [j1, grad, pd_matrix_mulVec hm hv, pd_clm_comp mat hg]

end

/-! ### Constant metric scaling

In particular `dewitt` has degree zero and `ein` is invariant (with the
inverse scaling of the cosmological parameter). These laws matter when
rescaling around the tip and for twisted periodicity. Don't confuse with
`ein_scale` for *derivative* scaling.
-/

section

variable {r : ℝ}

theorem det_ne_smul (hr : r ≠ 0) {g} (hg : (mat g).det ≠ 0) :
    (mat (r • g)).det ≠ 0 := by
  rw [map_smul, det_smul]
  exact mul_ne_zero (pow_ne_zero _ hr) hg

theorem dvol_smul (r : ℝ) (g) :
    dvol (r • g) = r ^ 2 * dvol g := by
  unfold dvol
  rw [map_smul, det_smul, Fintype.card_fin, show r^4 = (r^2)^2 from (pow_mul _ 2 2),
    abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]

theorem dens_smul (r : ℝ) (g) :
    dens (r • g) = r • dens g := by
  unfold dens
  rw [dvol_smul, map_smul, mat_inv_real_smul, map_smul, smul_smul, smul_smul]
  congr 1
  by_cases h : r = 0
  · simp [h]
  field_simp

theorem tr_smul_left (r : ℝ) (g h) :
    tr (r • g) h = r⁻¹ * tr g h := by
  unfold tr
  rw [map_smul, mat_inv_real_smul, map_smul, smul_dotProduct, smul_eq_mul]

theorem rev_smul_left (hr : r ≠ 0) (g h) :
    rev (r • g) h = rev g h := by
  unfold rev
  rw [tr_smul_left, smul_smul]
  field_simp

theorem raise_smul (hr : r ≠ 0) (g) :
    raise (r • g) = raise g := by
  apply ext_mulVec
  intro h
  rw [raise_mulVec, raise_mulVec, dvol_smul, map_smul, mat_inv_real_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    map_smul, smul_smul]
  field_simp

theorem dewitt_smul (hr : r ≠ 0) (g) :
    dewitt (r • g) = dewitt g := by
  apply ext_mulVec
  intro h
  rw [dewitt_mulVec, dewitt_mulVec, raise_smul hr, rev_smul_left hr]

theorem lorenz_smul_left (hr : r ≠ 0) (g ζ) :
    lorenz (r • g) ζ = r⁻¹ • lorenz g ζ := by
  apply ext_mulVec
  intro h
  rw [smul_mulVec, lorenz_mulVec, lorenz_mulVec, map_smul, mat_inv_real_smul,
    rev_smul_left hr, smul_mulVec, mulVec_smul]

theorem quadChar_smul_left (r : ℝ) (g ζ) :
    quadChar (r • g) ζ = r⁻¹ * quadChar g ζ := by
  unfold quadChar
  rw [map_smul, mat_inv_real_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem chr_metric_smul (hr : r ≠ 0) (z) :
    chr (r • z) = chr z := by
  funext i
  apply ten_ext
  intro a b
  rw [chr_ix, chr_ix]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mat_inv_real_smul,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_add, ← mul_sub]
  field_simp

theorem lie_smul_left (r : ℝ) (z v) :
    lie (r • z) v = r • lie z v := by
  unfold lie
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_mulVec,
    mulVec_smul, Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [smul_comm _ r]

theorem einA_smul (hr : r ≠ 0) (g i j) :
    einA (r • g) i j = r⁻¹ • einA g i j := by
  unfold einA
  rw [map_smul, mat_inv_real_smul, dewitt_smul hr, lorenz_smul_left hr,
    Matrix.smul_apply, Matrix.mul_smul, smul_sub, smul_assoc]

theorem dA_smul (hr : r ≠ 0) {g} (hg : (mat g).det ≠ 0) (i j h) :
    dA (r • g) i j (r • h) = r⁻¹ • dA g i j h := by
  have h1 := ((einA_cd (n := 1) contDiffAt_id (det_ne_smul hr hg) i j).differentiableAt
    (by decide)).hasFDerivAt.comp g ((hasFDerivAt_id g).const_smul r)
  have h2 := ((einA_cd (n := 1) contDiffAt_id hg i j).differentiableAt
    (by decide)).hasFDerivAt.const_smul r⁻¹
  simp only [Function.comp_def, id_eq, einA_smul hr] at h1
  exact DFunLike.congr_fun (h1.unique h2) h

theorem moms_smul (hr : r ≠ 0) {z : Jet1 G} (hg : (mat z.1).det ≠ 0) (lam) :
    moms lam (r • z) = moms (r * lam) z := by
  apply Prod.ext
  · apply ext_dot
    intro h
    apply mul_left_cancel₀ hr
    simp only [← smul_eq_mul (a := r), ← dotProduct_smul]
    rw [moms_fst_dot, moms_fst_dot]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dA_smul hr hg, dens_smul]
    simp only [map_smul, mulVec_smul]
    simp only [smul_mulVec, smul_inv_smul₀ hr]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  · funext i
    simp only [moms_snd, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      einA_smul hr, mulVec_smul]
    simp only [smul_mulVec, smul_inv_smul₀ hr]

theorem ein_smul (hr : r ≠ 0) {z} (hg : (mat z.1.1).det ≠ 0) (lam) :
    ein lam (r • z) = ein (r * lam) z := by
  simp only [ein, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, moms_smul hr hg,
    einA_smul hr, dA_smul hr hg, mulVec_smul]
  simp only [smul_mulVec, smul_inv_smul₀ hr]

end

/-! ### Real screens and positivity -/

section

variable {g : G} {ζ : X}

theorem exists_screen_perp (hg : Lorentz (mat g)) {t}
    (ht : bil (mat g) t t < 0) (ζ) :
    ∃ e, IsScreen g ζ e ∧ ∀ i, bil (mat g) t (e i) = 0 := by
  have step (u) : ∃ v, ζ ⬝ᵥ v = 0 ∧ bil (mat g) t v = 0 ∧
      bil (mat g) u v = 0 ∧ bil (mat g) v v = 1 := by
    let A : Mat 3 4 := of ![ζ, (mat g)ᵀ *ᵥ t, (mat g)ᵀ *ᵥ u]
    have : LinearMap.ker A.mulVecLin ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨v, hv, h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    change A *ᵥ v = 0 at hv
    have h0 : ζ ⬝ᵥ v = 0 := congrFun hv 0
    have h1 : bil (mat g) t v = 0 := by rw [bil, dot_mv]; exact congrFun hv 1
    have h2 : bil (mat g) u v = 0 := by rw [bil, dot_mv]; exact congrFun hv 2
    have hp := hg.perp_pos ht h1 h
    use (Real.sqrt (bil (mat g) v v))⁻¹ • v
    rw [dotProduct_smul, h0, smul_zero, bil_smul_right, h1, bil_smul_right, h2, mul_zero,
      bil_smul_right, bil_smul_left]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨u, u0, u1, _, uu⟩ := step 0
  obtain ⟨v, v0, v1, uv, vv⟩ := step u
  refine ⟨![u, v], ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exact u0
    exact v0
  · intro i j
    fin_cases i <;> fin_cases j
    exact uu
    exact uv
    exact (bil_comm hg.isSymm v u).trans uv
    exact vv
  · intro i
    fin_cases i
    exact u1
    exact v1

theorem exists_screen (hg : Lorentz (mat g)) (ζ) : ∃ e, IsScreen g ζ e := by
  obtain ⟨_, ht⟩ := hg.exists_neg
  obtain ⟨e, he, -⟩ := exists_screen_perp hg ht ζ
  exact ⟨e, he⟩

theorem dewitt_nonneg (hg : Lorentz (mat g))
    (hζ : ζ ≠ 0) (hp : quadChar g ζ = 0)
    {h} (hh : lorenz g ζ *ᵥ h = 0) :
    0 ≤ h ⬝ᵥ dewitt g *ᵥ h := by
  obtain ⟨_, he⟩ := exists_screen hg ζ
  rw [he.dewitt_dot hg.det_ne hζ hp hh hh]
  exact mul_nonneg (dvol_pos hg.det_ne).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem gauge_of_dewitt_zero (hg : Lorentz (mat g))
    (hζ : ζ ≠ 0) (hp : quadChar g ζ = 0)
    {h} (hh : lorenz g ζ *ᵥ h = 0)
    (hz : h ⬝ᵥ dewitt g *ᵥ h = 0) :
    ∃ v, h = symGauge ζ *ᵥ v := by
  obtain ⟨_, he⟩ := exists_screen hg ζ
  rw [he.dewitt_dot hg.det_ne hζ hp hh hh,
    mul_eq_zero_iff_left (dvol_pos hg.det_ne).ne', dotProduct_self_eq_zero] at hz
  obtain ⟨v, hv⟩ := he.decompose hg.det_ne hζ hp hh
  rw [hz, mulVec_zero, add_zero] at hv
  exact ⟨v, hv⟩

namespace TT

variable {c : Mat 4 10} {b : M}

theorem char_ne_zero (hc : (c * symGauge ζ).det ≠ 0) : ζ ≠ 0 := by
  rintro rfl
  have : symGauge 0 = 0 := by simpa using symGauge_smul 0 0
  rw [this, Matrix.mul_zero, det_zero] at hc
  exact hc rfl

theorem kernel_pos (hg : Lorentz (mat g))
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0)
    {h} (hh : symbol g ζ c b *ᵥ h = 0) (h0 : h ≠ 0) :
    0 < h ⬝ᵥ dewitt g *ᵥ h := by
  obtain ⟨hc', hl⟩ := (kernel hg.det_ne hc hb hp h).mp hh
  apply lt_of_le_of_ne (dewitt_nonneg hg (char_ne_zero hc) hp hl)
  intro hz
  obtain ⟨v, hv⟩ := gauge_of_dewitt_zero hg (char_ne_zero hc) hp hl hz.symm
  rw [hv, mulVec_mulVec] at hc'
  have : v = 0 := mv_inj hc (hc'.trans (mulVec_zero _).symm)
  exact h0 (by rw [hv, this, mulVec_zero])

theorem residue_nonneg (hg : Lorentz (mat g))
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0)
    (h) :
    0 ≤ h ⬝ᵥ residue g ζ c b *ᵥ h := by
  rw [← residue_project hg.det_ne hc hb hp, ← mulVec_mulVec, ← mulVec_mulVec, dot_mv,
    (residue_sym hg.det_ne hp c b).eq]
  have hz := residue_mem_kernel hg.det_ne hc hb hp h
  exact dewitt_nonneg hg (char_ne_zero hc) hp ((kernel hg.det_ne hc hb hp _).mp hz).2

end TT

end

/-! ### Differentiated symbols -/

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

section

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

theorem fderiv_mm {A : E → Matrix m n ℝ} {B : E → Matrix n p ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (u) :
    fderiv ℝ (fun y => A y * B y) x u =
      fderiv ℝ A x u * B x + A x * fderiv ℝ B x u :=
  isBoundedBilinearMap_matrix_mul.fderiv_comp_apply hA hB u

theorem fderiv_mv {A : E → Matrix m n ℝ} {v : E → n → ℝ}
    (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) (u) :
    fderiv ℝ (fun y => A y *ᵥ v y) x u =
      fderiv ℝ A x u *ᵥ v x + A x *ᵥ fderiv ℝ v x u :=
  isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply hA hv u

theorem fderiv_dot {v w : E → m → ℝ}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (u) :
    fderiv ℝ (fun y => v y ⬝ᵥ w y) x u =
      fderiv ℝ v x u ⬝ᵥ w x + v x ⬝ᵥ fderiv ℝ w x u :=
  isBoundedBilinearMap_dotProduct.fderiv_comp_apply hv hw u

theorem crossing_zero {A : E → Matrix m n ℝ} {B : E → Matrix n p ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    {v w} (hv : (A x)ᵀ *ᵥ v = 0) (hw : B x *ᵥ w = 0) (u) :
    v ⬝ᵥ fderiv ℝ (fun y => A y * B y) x u *ᵥ w = 0 := by
  rw [fderiv_mm hA hB, add_mulVec, ← mulVec_mulVec, hw, mulVec_zero, zero_add,
    ← mulVec_mulVec, dot_mv, hv, zero_dotProduct]

end

variable {g : E → G} {ζ : E → X}

theorem einSymbol_crossing
    (hg : ContDiffAt ℝ 1 g x) (hζ : ContDiffAt ℝ 1 ζ x)
    (h : (mat (g x)).det ≠ 0) (hp : quadChar (g x) (ζ x) = 0)
    {v w} (hv : lorenz (g x) (ζ x) *ᵥ v = 0) (hw : lorenz (g x) (ζ x) *ᵥ w = 0)
    (u) :
    v ⬝ᵥ fderiv ℝ (fun y => einSymbol (g y) (ζ y)) x u *ᵥ w =
      fderiv ℝ (fun y => quadChar (g y) (ζ y)) x u * (v ⬝ᵥ dewitt (g x) *ᵥ w) := by
  have hR := (dewitt_cd hg h).differentiableAt (by decide)
  have hp' := (quadChar_cd hg hζ h).differentiableAt (by decide)
  have hA := hR.matrix_mul ((symGauge_cd hζ).differentiableAt (by decide))
  have hB := (lorenz_cd hg hζ h).differentiableAt (by decide)
  have hv' : (dewitt (g x) * symGauge (ζ x))ᵀ *ᵥ v = 0 := by
    rw [transpose_mul, (dewitt_sym h).eq, transpose_symGauge_dewitt, smul_mulVec,
      ← mulVec_mulVec, hv, mulVec_zero, smul_zero]
  have hpR : DifferentiableAt ℝ (fun y => quadChar (g y) (ζ y) • dewitt (g y)) x := hp'.smul hR
  unfold einSymbol
  rw [fderiv_fun_sub hpR (hA.matrix_mul hB), _root_.sub_apply,
    sub_mulVec, dotProduct_sub, crossing_zero hA hB hv' hw, sub_zero, fderiv_fun_smul hp' hR,
    hp, zero_smul, zero_add, ContinuousLinearMap.smulRight_apply, smul_mulVec, dotProduct_smul]
  rfl

theorem TT.crossing
    {c : E → Mat 4 10} {b : E → M}
    (hg : ContDiffAt ℝ 1 g x) (hζ : ContDiffAt ℝ 1 ζ x)
    (hc : DifferentiableAt ℝ c x) (hb : DifferentiableAt ℝ b x)
    (h : (mat (g x)).det ≠ 0) (hp : quadChar (g x) (ζ x) = 0)
    (hcd : (c x * symGauge (ζ x)).det ≠ 0) (hbd : (b x).det ≠ 0)
    {v w}
    (hv : TT.symbol (g x) (ζ x) (c x) (b x) *ᵥ v = 0)
    (hw : TT.symbol (g x) (ζ x) (c x) (b x) *ᵥ w = 0)
    (u) :
    v ⬝ᵥ fderiv ℝ (fun y => TT.symbol (g y) (ζ y) (c y) (b y)) x u *ᵥ w =
      fderiv ℝ (fun y => quadChar (g y) (ζ y)) x u * (v ⬝ᵥ dewitt (g x) *ᵥ w) := by
  rw [TT.kernel h hcd hbd hp] at hv hw
  have hS := (einSymbol_cd hg hζ h).differentiableAt (by decide)
  have hA := hc.matrix_transpose.matrix_mul hb
  have hv' : ((c x)ᵀ * b x)ᵀ *ᵥ v = 0 := by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, hv.1, mulVec_zero]
  unfold TT.symbol
  rw [fderiv_fun_add hS (hA.matrix_mul hc), _root_.add_apply, add_mulVec,
    dotProduct_add, crossing_zero hA hc hv' hw.1, add_zero,
    einSymbol_crossing hg hζ h hp hv.2 hw.2]

end Crossing

/-! ### Bookkeeping for variations

We take tangents by varying along a real parameter. Recording both value
and derivative makes it easy to simplify the whole first jet as we go.
-/

open _root_.Filter

section

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Varies (f : ℝ → E) (x v : E) : Prop where
  value : f 0 = x
  deriv : HasDerivAt f v 0

namespace Varies

variable {f f' : ℝ → E} {x x' v v' : E}

theorem congr (h : Varies f x v) (he : f =ᶠ[𝓝 0] f') :
    Varies f' x v :=
  ⟨he.symm.eq_of_nhds.trans h.value, h.deriv.congr_of_eventuallyEq he.symm⟩

theorem change_deriv (h : Varies f x v) (he : v = v') :
    Varies f x v' :=
  he ▸ h

theorem tendsto (h : Varies f x v) : Tendsto f (𝓝 0) (𝓝 x) :=
  h.value ▸ h.deriv.continuousAt

theorem unique (h : Varies f x v) (h' : Varies f x' v') : v = v' :=
  h.deriv.unique h'.deriv

theorem const (x : E) : Varies (fun _ => x) x 0 :=
  ⟨rfl, hasDerivAt_const _ _⟩

theorem line (x v : E) : Varies (fun t => x + t • v) x v :=
  ⟨by simp, by simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)⟩

theorem map' (h : Varies f x v) {A : E → F} {B : E →L[ℝ] F} (hA : HasFDerivAt A B x) :
    Varies (fun t => A (f t)) (A x) (B v) := by
  rw [← h.value] at hA ⊢
  exact ⟨rfl, hA.comp_hasDerivAt 0 h.deriv⟩

theorem map (h : Varies f x v) {A : E → F} (hA : DifferentiableAt ℝ A x) :
    Varies (fun t => A (f t)) (A x) (fderiv ℝ A x v) :=
  h.map' hA.hasFDerivAt

theorem clm (h : Varies f x v) (A : E →L[ℝ] F) :
    Varies (fun t => A (f t)) (A x) (A v) :=
  h.map' A.hasFDerivAt

theorem prodMk (h : Varies f x v) {g : ℝ → F} {y w} (k : Varies g y w) :
    Varies (fun t => (f t, g t)) (x, y) (v, w) :=
  ⟨Prod.ext h.value k.value, h.deriv.prodMk k.deriv⟩

theorem fst {p : ℝ → E × F} {q w} (h : Varies p q w) :
    Varies (fun t => (p t).1) q.1 w.1 :=
  h.clm (ContinuousLinearMap.fst ℝ E F)

theorem snd {p : ℝ → E × F} {q w} (h : Varies p q w) :
    Varies (fun t => (p t).2) q.2 w.2 :=
  h.clm (ContinuousLinearMap.snd ℝ E F)

variable {m n : Type*} [Fintype m] [Fintype n]

theorem pi {p : ℝ → m → E} {q w} (h : ∀ i, Varies (fun t => p t i) (q i) (w i)) :
    Varies p q w :=
  ⟨funext fun i => (h i).value, hasDerivAt_pi.mpr fun i => (h i).deriv⟩

theorem apply {p : ℝ → m → E} {q w} (h : Varies p q w) (i : m) :
    Varies (fun t => p t i) (q i) (w i) :=
  h.clm (ContinuousLinearMap.proj i)

theorem add (h : Varies f x v) (k : Varies f' x' v') :
    Varies (fun t => f t + f' t) (x + x') (v + v') :=
  ⟨by rw [h.value, k.value], h.deriv.add k.deriv⟩

theorem sub (h : Varies f x v) (k : Varies f' x' v') :
    Varies (fun t => f t - f' t) (x - x') (v - v') :=
  ⟨by rw [h.value, k.value], h.deriv.sub k.deriv⟩

theorem sum {p : m → ℝ → E} {q w : m → E} (h : ∀ i, Varies (p i) (q i) (w i)) :
    Varies (fun t => ∑ i, p i t) (∑ i, q i) (∑ i, w i) :=
  ⟨Finset.sum_congr rfl fun _ _ => (h _).value,
    HasDerivAt.fun_sum fun _ _ => (h _).deriv⟩

theorem const_smul (h : Varies f x v) (a : ℝ) :
    Varies (fun t => a • f t) (a • x) (a • v) :=
  ⟨by rw [h.value], h.deriv.const_smul _⟩

theorem smul {r : ℝ → ℝ} {a b} (h : Varies r a b) (k : Varies f x v) :
    Varies (fun t => r t • f t) (a • x) (b • x + a • v) := by
  rw [← h.value, ← k.value, add_comm]
  exact ⟨rfl, h.deriv.smul k.deriv⟩

theorem clm_apply {r : ℝ → E →L[ℝ] F} {A B} (h : Varies r A B) (k : Varies f x v) :
    Varies (fun t => r t (f t)) (A x) (B x + A v) := by
  rw [← h.value, ← k.value]
  exact ⟨rfl, h.deriv.clm_apply k.deriv⟩

theorem bilin {g : ℝ → F} {y w} (h : Varies f x v) (k : Varies g y w)
    {B : E → F → H} (hb : IsBoundedBilinearMap ℝ (Function.uncurry B)) :
    Varies (fun t => B (f t) (g t)) (B x y) (B v y + B x w) :=
  (h.clm hb.toContinuousLinearMap).clm_apply k

theorem dot {p r : ℝ → n → ℝ} {q w s u} (h : Varies p q w) (k : Varies r s u) :
    Varies (fun t => p t ⬝ᵥ r t) (q ⬝ᵥ s) (w ⬝ᵥ s + q ⬝ᵥ u) :=
  h.bilin k isBoundedBilinearMap_dotProduct

theorem mv {p : ℝ → Matrix m n ℝ} {r q w s u} (h : Varies p q w) (k : Varies r s u) :
    Varies (fun t => p t *ᵥ r t) (q *ᵥ s) (w *ᵥ s + q *ᵥ u) :=
  h.bilin k isBoundedBilinearMap_matrix_mulVec

theorem j1_map {p : ℝ → X → E} {q w : X → E} {x : X}
    (h : Varies (fun t => j1 (p t) x) (j1 q x) (j1 w x))
    (hp : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (p t) x)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x)
    {A : E → F} (ha : ContDiffAt ℝ 2 A (q x)) :
    Varies (fun t => j1 (fun y => A (p t y)) x)
      (j1 (fun y => A (q y)) x) (j1 (fun y => fderiv ℝ A (q y) (w y)) x) := by
  have hd := ha.differentiableAt (by decide)
  have hD : DifferentiableAt ℝ (fderiv ℝ A) (q x) :=
    (ha.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hf : Varies (fun t => p t x) (q x) (w x) := h.fst
  apply (hf.map hd).prodMk
  refine Varies.pi fun i => ?_
  change Varies (fun t => pd i (A ∘ p t) x) (pd i (A ∘ q) x)
    (pd i (fun y => (fderiv ℝ A ∘ q) y (w y)) x)
  rw [pd_comp hd hq, pd_clm_apply (hD.comp x hq) hw, pd_comp hD hq,
    ha.isSymmSndFDerivAt (by simp) (pd i q x) (w x)]
  apply ((hf.map hD).clm_apply (h.snd.apply i)).congr
  filter_upwards [hp, hf.tendsto.eventually (ha.eventually (by decide))] with t hpt hat
  exact (pd_comp (hat.differentiableAt (by decide)) hpt).symm

end Varies

variable {p q : X → E} {x : X}

theorem j1_add (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    j1 (p + q) x = j1 p x + j1 q x :=
  Prod.ext rfl (funext fun _ => pd_add hp hq)

theorem j1_smul (r : ℝ) (p : X → E) (x) :
    j1 (r • p) x = r • j1 p x :=
  Prod.ext rfl (funext fun _ => pd_const_smul r)

theorem j2_add (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    j2 (p + q) x = j2 p x + j2 q x := by
  refine Prod.ext (j1_add (hp.differentiableAt (by decide))
    (hq.differentiableAt (by decide))) (funext fun i => funext fun j => ?_)
  have h : pd j (p + q) =ᶠ[𝓝 x] pd j p + pd j q := by
    filter_upwards [hp.eventually (by decide), hq.eventually (by decide)] with y hy hz
    exact pd_add (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  change pd i (pd j (p + q)) x = _
  rw [pd, h.fderiv_eq]
  exact pd_add ((hp.pd j (m := 1) (by decide)).differentiableAt (by decide))
    ((hq.pd j (m := 1) (by decide)).differentiableAt (by decide))

theorem j2_smul (r : ℝ) (p : X → E) (x) :
    j2 (r • p) x = r • j2 p x := by
  refine Prod.ext (j1_smul ..) (funext fun i => funext fun j => ?_)
  have h : pd j (r • p) = r • pd j p :=
    funext fun _ => pd_const_smul _
  change pd i (pd j (r • p)) x = _
  rw [h, pd_const_smul]; rfl

theorem j1_line (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (r : ℝ) :
    j1 (p + r • q) x = j1 p x + r • j1 q x := by
  have : DifferentiableAt ℝ (r • q) x := hq.const_smul r
  rw [j1_add hp this, j1_smul]

theorem j2_line (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) (r : ℝ) :
    j2 (p + r • q) x = j2 p x + r • j2 q x := by
  have : ContDiffAt ℝ 2 (r • q) x := hq.const_smul r
  rw [j2_add hp this, j2_smul]

theorem Varies.j1_line_of_eventuallyEq
    {r : ℝ → X → E}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (he : ∀ t, r t =ᶠ[𝓝 x] p + t • q) :
    Varies (fun t => j1 (r t) x) (j1 p x) (j1 q x) :=
  (Varies.line _ _).congr (.of_forall fun t =>
    ((j1_congr (he t)).trans (j1_line hp hq t)).symm)

end

/-! ### The first-order Lagrangian -/

theorem Varies.const_mul {p : ℝ → ℝ} {q w} (h : Varies p q w) (r : ℝ) :
    Varies (fun t => r * p t) (r * q) (r * w) :=
  h.const_smul r

theorem Varies.div_const {p : ℝ → ℝ} {q w} (h : Varies p q w) (r : ℝ) :
    Varies (fun t => p t / r) (q / r) (w / r) := by
  simp only [div_eq_mul_inv, mul_comm _ r⁻¹]
  exact h.const_mul _

theorem fderiv_lag {z : Jet1 G} (h : (mat z.1).det ≠ 0) (lam v) :
    fderiv ℝ (lag lam) z v = dotJ (moms lam z) v := by
  have hd : DifferentiableAt ℝ (lag lam) z :=
    (lag_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt (by decide)
  have ha (i j) : DifferentiableAt ℝ (fun g => einA g i j) z.1 :=
    (einA_cd (n := 1) contDiffAt_id h i j).differentiableAt (by decide)
  have vz := Varies.line z v
  have vg := vz.fst
  have vd := vz.snd
  have he := Varies.sum fun i => Varies.sum fun j =>
    (vd.apply i).dot ((vg.map (ha i j)).mv (vd.apply j))
  have ht := (he.div_const 2).add ((vg.map (dvol_diff h)).const_mul (2 * lam))
  rw [(vz.map hd).unique ht]
  clear ht he
  rw [fderiv_dvol h, dotJ, moms_fst_dot]
  have he :
      ∑ i, ∑ j, z.2 i ⬝ᵥ einA z.1 i j *ᵥ v.2 j =
        ∑ i, ∑ j, v.2 i ⬝ᵥ einA z.1 i j *ᵥ z.2 j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [dot_mv, transpose_einA h, dotProduct_comm]
  simp only [dotProduct_add, Finset.sum_add_distrib, he, dA,
    dotProduct_comm ((moms lam z).2 _)]
  simp only [moms_snd, dotProduct_sum]
  ring

theorem Varies.dotJ_const {ι : Type*} [Fintype ι]
    {p : ℝ → Jet1 (ι → ℝ)} {z v} (h : Varies p z v) (w) :
    Varies (fun t => dotJ (p t) w) (dotJ z w) (dotJ v w) := by
  have hv := (h.fst.dot (Varies.const w.1)).add
    (Varies.sum fun i => (h.snd.apply i).dot (Varies.const (w.2 i)))
  simpa only [dotProduct_zero, add_zero, dotJ] using hv

theorem Varies.apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ → E →L[ℝ] F} {z v} (h : Varies p z v) (w) :
    Varies (fun t => p t w) (z w) (v w) := by
  simpa only [map_zero, add_zero] using h.clm_apply (Varies.const w)

theorem eventually_det_ne {T : Type*} {l : Filter T} {p : T → G} {x}
    (hp : Tendsto p l (𝓝 x)) (h : (mat x).det ≠ 0) :
    ∀ᶠ t in l, (mat (p t)).det ≠ 0 :=
  ((mat.continuous.matrix_det.tendsto x).comp hp).eventually (eventually_ne_nhds h)

theorem fderiv_moms_symm {z : Jet1 G} (h : (mat z.1).det ≠ 0) (lam v w) :
    dotJ (fderiv ℝ (moms lam) z v) w = dotJ (fderiv ℝ (moms lam) z w) v := by
  have hl : ContDiffAt ℝ 2 (lag lam) z :=
    lag_cd contDiffAt_const contDiffAt_id h
  have hm : DifferentiableAt ℝ (moms lam) z :=
    (moms_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt (by decide)
  have hd := (hl.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have e (v w) :
      fderiv ℝ (fderiv ℝ (lag lam)) z v w = dotJ (fderiv ℝ (moms lam) z v) w := by
    have hv := Varies.line z v
    have h1 := (hv.map hd).apply_const w
    apply h1.unique
    refine ((hv.map hm).dotJ_const w).congr ?_
    filter_upwards [eventually_det_ne hv.fst.tendsto h] with t ht
    exact (fderiv_lag ht _ _).symm
  rw [← e, ← e]
  exact hl.isSymmSndFDerivAt (by simp) v w

theorem ein_divJ {g : X → G} {x} (hg : ContDiffAt ℝ 2 g x)
    (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) = divJ (fun y => moms lam (j1 g y)) x := by
  rw [ein, divJ, sub_sub, ← Finset.sum_add_distrib]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  have hd := hg.differentiableAt (by decide)
  have hp (j) := ((hg.pd j (m := 1) (by decide)).differentiableAt (by decide))
  have ha (j) : DifferentiableAt ℝ (fun g => einA g i j) (g x) :=
    (einA_cd (n := 1) contDiffAt_id h i j).differentiableAt (by decide)
  change _ = pd i (fun y => ∑ j, ((fun g => einA g i j) ∘ g) y *ᵥ pd j g y) x
  rw [pd_fun_sum (fun j _ => ((ha j).comp x hd).matrix_mulVec (hp j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_matrix_mulVec ((ha j).comp x hd) (hp j), pd_comp (ha j) hd]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X}

theorem divJ_j1 {p : X → Jet1 E} (hp : DifferentiableAt ℝ p x) :
    divJ p x = (j1 p x).1.1 - ∑ i, ((j1 p x).2 i).2 i := by
  unfold divJ
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [pd_apply hp.snd, pd_snd hp]; rfl

theorem Varies.divJ_apply {p : ℝ → X → Jet1 E} {q w}
    (h : Varies (fun t => j1 (p t) x) (j1 q x) (j1 w x))
    (hp : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (p t) x)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x) :
    Varies (fun t => divJ (p t) x) (divJ q x) (divJ w x) := by
  rw [divJ_j1 hq, divJ_j1 hw]
  apply (h.fst.fst.sub (Varies.sum fun i => (h.snd.apply i).snd.apply i)).congr
  filter_upwards [hp] with t ht
  exact (divJ_j1 ht).symm

theorem j1_diff {p : X → E} (hp : ContDiffAt ℝ 2 p x) :
    DifferentiableAt ℝ (j1 p) x :=
  (j1_cd hp (m := 1) (by decide)).differentiableAt (by decide)

end

theorem fderiv_ein_divJ {g k : X → G} {x}
    (hg : ContDiffAt ℝ 2 g x) (hk : ContDiffAt ℝ 2 k x)
    (h : (mat (g x)).det ≠ 0) (lam) :
    fderiv ℝ (ein lam) (j2 g x) (j2 k x) =
      divJ (fun y => fderiv ℝ (moms lam) (j1 g y) (j1 k y)) x := by
  let p := fun t : ℝ => g + t • k
  have hp (t) : ContDiffAt ℝ 2 (p t) x := hg.add (hk.const_smul t)
  have he : DifferentiableAt ℝ (ein lam) (j2 g x) :=
    (ein_cd (x := j2 g x) (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt (by decide)
  have vp : Varies (fun t => j2 (p t) x) (j2 g x) (j2 k x) :=
    (Varies.line _ _).congr (.of_forall fun t => (j2_line hg hk t).symm)
  have hd : ∀ᶠ t in 𝓝 0, (mat (p t x)).det ≠ 0 :=
    eventually_det_ne vp.fst.fst.tendsto h
  have hm {g : X → G} (h : (mat (g x)).det ≠ 0) :
      ContDiffAt ℝ 2 (moms lam) (j1 g x) :=
    moms_cd contDiffAt_const contDiffAt_id h
  have vm : Varies (fun t => j1 (j1 (p t)) x) (j1 (j1 g) x) (j1 (j1 k) x) := by
    apply Varies.j1_line_of_eventuallyEq (j1_diff hg) (j1_diff hk)
    intro t
    filter_upwards [hg.eventually (by decide), hk.eventually (by decide)] with y hy hz
    exact j1_line (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide)) t
  have vz := vm.j1_map (.of_forall fun t => j1_diff (hp t))
    (j1_diff hg) (j1_diff hk) (hm h)
  have m' {g : X → G} (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) :
      DifferentiableAt ℝ (fun y => moms lam (j1 g y)) x :=
    ((hm h).differentiableAt (by decide)).comp x (j1_diff hg)
  have m'' := ((hm h).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have vd := vz.divJ_apply (hd.mono fun t ht => m' (hp t) ht) (m' hg h)
    ((m''.comp x (j1_diff hg)).clm_apply (j1_diff hk))
  apply (vp.map he).unique (vd.congr ?_)
  filter_upwards [hd] with t ht
  exact (ein_divJ (hp t) ht lam).symm

/-! ### Geometric identities -/

/--
The geometric interpretation of `ein` and associated identities, used
on both the action and wave equation sides of the construction.
-/
class GeometryAPI : Prop where
  /-- First-order action tensor (including the unsymmetrized slots) is
  a tensor density. -/
  einA_pullMat {S : M} (hs : S.det ≠ 0) {g} (h : (mat g).det ≠ 0) (a b) :
    (pullMat S)ᵀ *
      (∑ i, ∑ j, (S a i * S b j) • einA (pullMat S *ᵥ g) i j) *
      pullMat S = |S.det| • einA g a b
  ein_ricci {g : X → G} {x} (hg : ContDiffAt ℝ 2 g x)
      (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) =
      (2 : ℝ) • (dewitt (g x) *ᵥ
        (ten (Coord.ricci (fun y => mat (g y)) x) - lam • g x))
  ein_einstein {g : X → G} {x} (hg : ContDiffAt ℝ 2 g x)
      (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) =
      raise (g x) *ᵥ (ten (Coord.einstein (fun y => mat (g y)) x) + lam • g x)
  ein_zero {g : X → G} {x} (hg : ContDiffAt ℝ 2 g x)
      (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) = 0 ↔ Coord.ricci (fun y => mat (g y)) x = lam • mat (g x)
  dvg_raise {g k : X → G} {x} (hg : DifferentiableAt ℝ g x)
      (hk : DifferentiableAt ℝ k x) (h : (mat (g x)).det ≠ 0) :
    dvg (j1 g x) (j1 (fun y => raise (g y) *ᵥ k y) x) =
      dvol (g x) • ((mat (g x))⁻¹ *ᵥ
        Coord.div (fun y => mat (g y)) (fun y => mat (k y)) x)
  dvg_ein {g : X → G} {x} (hg : ContDiffAt ℝ 3 g x)
      (h : (mat (g x)).det ≠ 0) (lam) :
    dvg (j1 g x) (j1 (fun y => ein lam (j2 g y)) x) = 0
  dvg_fderiv_ein {g k : X → G} {x} (hg : ContDiffAt ℝ 3 g x)
      (hk : ContDiffAt ℝ 3 k x) (h : (mat (g x)).det ≠ 0) (lam) :
    dvg (j1 g x)
      (j1 (fun y => fderiv ℝ (ein lam) (j2 g y) (j2 k y)) x) +
      fderiv ℝ chr (j1 g x) (j1 k x) *ᵥ ein lam (j2 g x) = 0
  fderiv_ein_lie {g : X → G} {x} (hg : ContDiffAt ℝ 4 g x)
      {v} (hv : ContDiffAt ℝ 4 v x) (h : (mat (g x)).det ≠ 0)
      {lam} (he : ∀ᶠ y in 𝓝 x, ein lam (j2 g y) = 0) :
    fderiv ℝ (ein lam) (j2 g x) (j2 (fun y => lie (j1 g y) (j1 v y)) x) = 0

export GeometryAPI
  (einA_pullMat ein_ricci ein_einstein ein_zero dvg_raise dvg_ein
   dvg_fderiv_ein fderiv_ein_lie)

theorem einA_pullMat' [GeometryAPI] {S : M} (hs : S.det ≠ 0) {g} (h : (mat g).det ≠ 0) (i j) :
    (pullMat S)ᵀ * einA (pullMat S *ᵥ g) i j * pullMat S =
      |S.det| • (∑ a, ∑ b, (S⁻¹ i a * S⁻¹ j b) • einA g a b) := by
  have hgi : (mat (pullMat S *ᵥ g)).det ≠ 0 := by
    rw [mat_pullMat, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hs h) hs
  have hsi : S⁻¹.det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hs
  have he := einA_pullMat hsi hgi i j
  have hp : pullMat S⁻¹ * pullMat S = 1 := by rw [← pullMat_mul, mul_inv_mat hs, pullMat_one]
  rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, eq_inv_smul_iff₀ (abs_ne_zero.mpr hs),
    mulVec_mulVec, hp, one_mulVec] at he
  rw [← he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hp,
    Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, hp, transpose_one, Matrix.one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg
