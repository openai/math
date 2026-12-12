module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Horizontality
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Polarization matrix

On the Betti side. Constant since holomorphic and Hermitian.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ

def sky (b : B.U.Mark) : Matrix (G.Index n) (G.Index n) ℂ :=
  (h.light b)⁻¹.valᵀ * (L.V.c.val • (L.page (place B b)).J) * (h.light b)⁻¹.val

lemma sky_pol (b) :
    (h.light b).valᵀ * h.sky b * (h.light b).val =
      L.V.c.val • (L.page (place B b)).J := by
  rw [sky,mul_assoc,mul_assoc _ (h.light b)⁻¹.val,Units.inv_mul,mul_one,
    ← mul_assoc,← transpose_mul,Units.inv_mul,transpose_one,one_mul]

lemma sky_unit (b) : IsUnit (h.sky b) := by
  refine IsUnit.mul (IsUnit.mul ?_ ?_) (Units.isUnit _)
  · rw [isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [isUnit_iff_isUnit_det,det_smul]
    exact IsUnit.mul ((Units.isUnit _).pow _) ((isUnit_iff_isUnit_det _).mp (h.sound _).J_unit)

lemma sky_sign (b) : (h.sky b)ᵀ = ((-1:ℂ)^(L.V.w+1)) • h.sky b := by
  rw [sky,transpose_mul,transpose_mul,transpose_transpose,transpose_smul,(h.sound _).J_swap,
    smul_comm,smul_mul_assoc,mul_smul_comm,← mul_assoc]; rfl

lemma sky_duet (b x y) :
    ((h.light b).val *ᵥ x) ⬝ᵥ h.sky b *ᵥ (h.light b).val *ᵥ y =
      L.V.c.val * (L.page (place B b)).cupForm x y := by
  rw [LaurentComplex.duet_eq_dot,← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    sky_pol,smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma glow_sign {x y} (e : (h.light b).val *ᵥ y = star ((h.light b).val *ᵥ x))
    {r f s g} (a : (L.page (place B b)).Cycle r f) (d : (L.page (place B b)).Cycle s g)
    (xr : (L.page (place B b)).cl r = x) (ys : (L.page (place B b)).cl s = y) :
    let v := (h.light b).val *ᵥ x
    let q := star v ⬝ᵥ h.sky b *ᵥ v
    q.im = 0 ∧ ∀ i, (L.page (place B b)).At i r f →
      (L.page (place B b)).At (L.V.w+1-i) s g → x ≠ 0 → 0 < (-1:ℝ)^i * q.re := by
  subst x y
  dsimp only; rw [← e,h.sky_duet]
  apply h.signature (h.lens b) (place_off b) a d
  refine h.conjugate ?_ _ _
  rw [← h.light_cl b a.plus, ← h.light_cl b d.plus,e,star_star]

lemma surj_light (b) : Function.Surjective (h.light b).val.mulVec :=
  fun v => ⟨(h.light b)⁻¹.val *ᵥ v, by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]⟩

lemma sky_real (b v) : (star v ⬝ᵥ h.sky b *ᵥ v).im = 0 := by
  obtain ⟨x,rfl⟩ := h.surj_light b v
  obtain ⟨y,e⟩ := h.surj_light b (star ((h.light b).val *ᵥ x))
  have r := h.reg (place B b)
  exact (h.glow_sign e (r.cycle_pack _) (r.cycle_pack _) (r.cl_pack _) (r.cl_pack _)).1

lemma sky_herm (b) : (h.sky b).IsHermitian := by
  rw [← isSymmetric_toEuclideanLin_iff,LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [Complex.conj_eq_iff_im,← inner_conj_symm,Complex.conj_im,neg_eq_zero,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact h.sky_real b _

lemma sky_plotHolomorphic : PlotHolomorphic h.sky := by
  intro g
  have a := map_plotHolomorphic L.laurentComplex.J g
  have f := (h.light_plotHolomorphic g).op_inv (h.light _).isUnit
  have e : AnalyticAt ℂ (fun z => (h.light (g.pt z))⁻¹.val) 0 := by
    simpa using f
  unfold sky Function.comp
  apply AnalyticAt.op_mul _ e
  apply AnalyticAt.op_mul (analyticAt_op_iff.mpr (fun i j => e.op_apply j i))
  exact (analyticAt_const (v := L.V.c.val)).smul
    (a.congr (.of_forall fun z =>
      (L.laurentComplex.map_J (place B (g.pt z)).toRingHom).trans (by rw [map_laurentComplex])))

omit h in
lemma no_open_line {z c : ℂ} (a : ∀ᶠ w in 𝓝 z, star w = c*w) : False := by
  let f := Complex.conjCLE.toContinuousLinearMap
  let g := c • ContinuousLinearMap.id ℝ ℂ
  have e : f = g :=
    f.hasFDerivAt.unique (g.hasFDerivAt.congr_of_eventuallyEq (x := z) a)
  have q (w) : star w = c*w := DFunLike.congr_fun e w
  have : 1 = c := by simpa using q 1
  have := congrArg Complex.im (q Complex.I)
  subst c; norm_num at this

lemma sky_flat (b c) : h.sky b = h.sky c := by
  ext i j
  let f w := h.sky w i j
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨_,t,p,a,e⟩ := exists_portal x
    have r : AnalyticAt ℂ (f ∘ p) (view t x) :=
      (h.sky_plotHolomorphic.hol a.glass).op_apply i j
    rcases r.eventually_constant_or_nhds_le_map_nhds with k|k
    · have s := a.target; rw [e] at s
      filter_upwards [(continuous_view t).continuousAt.eventually k, s] with y b l
      rwa [Function.comp_apply,l,Function.comp_apply,e] at b
    · refine (no_open_line (c := (-1)^(L.V.w+1)) (k (eventually_map.mpr
        (.of_forall fun y => ?_)))).elim
      change (h.sky (p y))ᴴ j i = _
      rw [(h.sky_herm _).eq]
      exact congrFun (congrArg (· i) (h.sky_sign _)) j
  exact lc.apply_eq_of_preconnectedSpace b c
