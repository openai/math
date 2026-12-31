module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing.WaveWBaseActionBlock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Indicial calculations

Here we specialize the compact operators at a point of conformal infinity,
feeding in metric variations `zⁿ h` and reading out the leading coefficient
(at the same order). We do this purely algebraically.

* For `N`: the compact operator sees the same weighted input jets
  as on the model hyperbolic metric (Poincaré half-space) at z = 1. So
  we can use the conformal formula with a flat background.
* For `W`: the normal flux in this calculation will also determine the
  finite part in the Green identity.

`WAction.Raw` for formulas directly on indicial jets. Also
`WAction` lemmas with `jetWt`, for use with e.g. `FG.graded_dT_strip`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ext Ext.EE Matrix
open scoped DualNumber Matrix

variable {ι R : Type} [CommRing R]

namespace Raw
open scoped TensorRing.Gen

local notation "M" => Matrix ι ι R

/-- Leading weighted jet at order `n`. -/
def leading (v : ι → R) (n : R) (h : M) : MJ ι R :=
  (h,
    fun i => ((n - 2) * v i) • h,
    fun i j => ((n - 2) * (n - 3) * v i * v j) • h)

private def unweighted (v : ι → R) (n : R) (h : M) : MJ ι R :=
  (h, fun i => (n * v i) • h,
    fun i j => (n * (n - 1) * v i * v j) • h)

private theorem leading_eq (v : ι → R) (n : R) (h : M) :
    leading v n h = weight 1 v 0 (unweighted v n h) := by
  ext <;> simp [leading, weight, unweighted] <;> ring

private theorem lead_base (v : ι → R) (g : M) :
    leading v 0 g = weight 1 v 0 (g, 0, 0) := by
  rw [leading_eq]; simp [unweighted]
  rfl

/-! ## Flat data -/

variable {g h : Matrix ι ι R} {v : ι → R}
variable [Fintype ι] [Algebra ℚ R]

private theorem christ_zero (u : M) : christ u 0 = 0 := by
  funext i j k; simp [christ]

private theorem christ_zero' (dh : ι → M) : christ 0 dh = 0 := by
  funext i j k; simp [christ]

private theorem ricci_flat (u : M) : ricci u 0 0 = 0 := by
  ext
  simp [ricci, contract, riemannUp, curl, wedge, dChrist, linChrist, christ_zero]

private theorem linRicci_flat (u h : M) (dh ddh) :
    linRicci u 0 0 h dh ddh =
      contract (curl (fun i => christ u (ddh i))) := by
  ext
  simp [linRicci, linRiemannUp, contract, curl, wedge,
    linDChrist, linChrist, christ_zero, linInv, raise, christ_zero']

omit [Algebra ℚ R] in
private theorem tang_expand {u : M} (ht : h *ᵥ (u *ᵥ v) = 0) (i) :
    ∑ j, ∑ k, h i j * u j k * v k = 0 := by
  simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using congrFun ht i

omit [Algebra ℚ R] in
private theorem unit_expand {u : M} (hv : v ⬝ᵥ (u *ᵥ v) = 1) :
    ∑ i, ∑ j, v i * u i j * v j = 1 := by
  simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hv

section
variable {u : Matrix ι ι R} (hu : u.IsSymm) (hh : h.IsSymm)
  (hv : v ⬝ᵥ (u *ᵥ v) = 1) (ht : h *ᵥ (u *ᵥ v) = 0) (n : R)
include hu hh hv ht

private theorem linRicci_leaf :
    linRicci u 0 0 h (unweighted v n h).2.1 (unweighted v n h).2.2 =
    (half * n * (1 - n)) • (h + pair u h • vecMulVec v v) := by
  rw [linRicci_flat]
  ext
  simp only [contract, curl, christ, pair, half, vecMulVec_apply,
    unweighted, of_apply, Matrix.add_apply, Matrix.smul_apply]
  tensor_ring over ℚ [hu.apply, hh.apply, tang_expand ht, unit_expand hv]

omit hh in
private theorem linHess_leaf :
    hess (christ u (unweighted v n h).2.1) v 0 = (half * n) • h := by
  ext
  simp only [hess, nablaCov, christ, half, unweighted, of_apply,
    Matrix.zero_apply, Matrix.smul_apply]
  tensor_ring over ℚ [hu.apply, tang_expand ht, unit_expand hv]

end

private theorem hess_duo (u h : M) (dh : ι → M) (v : ι → R) :
    hess (christ (duoM u (linInv u h)) (fun i => duoM ((0 : ι → M) i) (dh i))) (duoV v 0) 0 =
      duoM 0 (hess (christ u dh) v 0) := by
  rw [christ_duo u 0 h dh, christ_zero, linChrist, christ_zero, add_zero]
  ext i j : 1
  simp only [hess, nablaCov, duoM_apply, of_apply, Matrix.zero_apply, Pi.zero_apply,
    duoV_apply, duo_mul, zero_mul, zero_add, sum_duo, Finset.sum_const_zero,
    zero_sub, duo_neg, neg_zero]

section
omit [Algebra ℚ R]

theorem dot_duo (x y z t : ι → R) :
    duoV x y ⬝ᵥ duoV z t = duo (x ⬝ᵥ z) (x ⬝ᵥ t + y ⬝ᵥ z) := by
  simp only [dotProduct, duoV_apply, duo_mul, sum_duo, Finset.sum_add_distrib]

theorem mv_duo (u s : M) (x y : ι → R) :
    duoM u s *ᵥ duoV x y = duoV (u *ᵥ x) (u *ᵥ y + s *ᵥ x) := by
  funext i
  exact dot_duo _ _ _ _

theorem linInv_mv_zero {u : M} (ht : h *ᵥ (u *ᵥ v) = 0) :
    linInv u h *ᵥ v = 0 := by
  rw [linInv, raise, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ht, mulVec_zero, neg_zero]

private theorem norm_duo {u : M} (hv : v ⬝ᵥ (u *ᵥ v) = 1) (ht : h *ᵥ (u *ᵥ v) = 0) :
    duoV v 0 ⬝ᵥ (duoM u (linInv u h) *ᵥ duoV v 0) = 1 := by
  rw [mv_duo, mulVec_zero, linInv_mv_zero ht, add_zero, dot_duo, hv, dotProduct_zero,
    zero_dotProduct, add_zero, ← one_duo]

end

/-! ## Ricci indicial family -/

variable [DecidableEq ι]

def indicial (v : ι → R) (g : M) (μ : R) : State ι R :=
  (leading v 0 g, g⁻¹, μ)

omit [Algebra ℚ R] in
private theorem duo_metric (hg : IsMetric g) (hh : h.IsSymm) (n : R) (v : ι → R) :
    IsMetricJet (duoM g h)
      (fun i => duoM 0 ((unweighted v n h).2.1 i))
      (fun i j => duoM 0 ((unweighted v n h).2.2 i j)) := by
  have hg' := hg.duo hh
  refine ⟨⟨hg'.isSymm, fun i => duoM_isSymm isSymm_zero (hh.smul _),
    fun i j => duoM_isSymm isSymm_zero (hh.smul _), ?_⟩, hg'.isUnit_det⟩
  intro i j
  simp only [unweighted]
  rw [mul_right_comm _ (v i)]

section
variable [EE.Theory]
variable (hd : Fintype.card ι = 4) (hg : IsMetric g) (hv : v ⬝ᵥ (g⁻¹ *ᵥ v) = 1)
include hd hg hv

theorem N_indicial (μ : R) : N (indicial v g μ) = 0 := by
  have hj : IsMetricJet g 0 0 :=
    ⟨⟨hg.isSymm, fun _ => isSymm_zero, fun _ _ => isSymm_zero, fun _ _ => rfl⟩, hg.isUnit_det⟩
  have e : hess (christ g⁻¹ 0) v 0 = 0 := by ext; simp [christ_zero, hess, nablaCov]
  rw [indicial, lead_base, OnRing.N_jet _ _ g hd isSymm_zero hj]
  simp [ricci_flat, e, hv, pair]

variable (hh : h.IsSymm) (ht : h *ᵥ (g⁻¹ *ᵥ v) = 0)
include hh ht

theorem dN_indicial (n μ : R) :
    dN (indicial v g μ) (leading v n h) =
      (half * n) • ((3 - n) • h +
        pair g⁻¹ h • (g + (1 - n) • vecMulVec v v)) := by
  let s := indicial v g μ
  let t := unweighted v n h
  let dg := (0 : ι → M)
  let ddg := (0 : ι → ι → M)
  have gm : IsMetricJet (duoM g h) (fun i => duoM (dg i) (t.2.1 i))
      (fun i j => duoM (ddg i j) (t.2.2 i j)) :=
    duo_metric hg hh n v
  have e : tangent s (leading v n h) =
      (weight 1 (duoV v 0) 0 (duoJ (g, dg, ddg) t), (duoM g h)⁻¹,
        duo μ (dvol μ g⁻¹ h)) := by
    rw [one_duo, ← duoM_zero, weight_duo, inv_duoM hg.isUnit_det,
      leading_eq]
    unfold s t dg ddg indicial
    rw [lead_base]; rfl
  have htD : N (tangent s (leading v n h)) =
      duoM (N s) (dN s (leading v n h)) :=
    T_tangent .ric s _
  rw [e, duoJ, show t.1 = h from rfl, OnRing.N_jet _ _ _ hd isSymm_zero gm] at htD
  dsimp only at htD
  rw [inv_duoM hg.isUnit_det, norm_duo hv ht, ricci_duo _ dg ddg h t.2.1 t.2.2,
    hess_duo _ h t.2.1 v, pair_duo, ricci_flat,
    linRicci_leaf hg.inv_isSymm hh hv ht n, linHess_leaf hg.inv_isSymm hv ht n,
    one_pow, one_smul, sub_self, mul_zero, add_zero, one_mul, mul_one, two_duo,
    duoM_smul, duoM_add, duoM_smul, duoM_add] at htD
  ext i j
  have f := congrArg (fun b : Matrix ι ι R[ε] => (b i j).snd) htD
  simp only [duoM_apply, duo_snd] at f
  change dN s _ i j = _
  rw [← f]
  simp only [pair, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, half]
  tensor_ring over ℚ

theorem dT_indicial (o : Kind) (n μ : R) :
    dT o (indicial v g μ) (leading v n h) =
      convertOut o (indicial v g μ)
        ((half * n) • ((3 - n) • h + pair g⁻¹ h • (g + (1 - n) • vecMulVec v v))) := by
  have ok : Sound (indicial v g μ) := ⟨hg, rfl⟩
  rw [← dN_indicial hd hg hv hh ht n μ]
  exact ok.convert_dT hd o hh (N_indicial hd hg hv μ)

theorem dB_indicial (n μ : R) :
    dT .ein (indicial v g μ) (leading v n h) =
      (half * n) • ((3 - n) • (h - pair g⁻¹ h • g) +
        ((1 - n) * pair g⁻¹ h) • vecMulVec v v) := by
  rw [dT_indicial hd hg hv hh ht]
  change rev g g⁻¹ _ = _
  have e : ∑ i, ∑ j, (g⁻¹) i j * g i j = 4 := by
    change pair g⁻¹ g = 4
    rw [hg.pair_inv, nonsing_inv_mul _ hg.isUnit_det, trace_one, hd, Nat.cast_ofNat]
  ext
  simp only [rev, pair, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, half]
  tensor_ring over ℚ [e, unit_expand hv]

end

/-! ## Green flux -/

omit [DecidableEq ι] in
private theorem boundary_lead {u : M} (hu : u.IsSymm)
    (hh : h.IsSymm) (hv : v ⬝ᵥ (u *ᵥ v) = 1) (ht : h *ᵥ (u *ᵥ v) = 0)
    {P : M} (hp : P.IsSymm) (n μ : R) :
    v ⬝ᵥ boundary μ u (fun i => v i • P) h (fun i => (n * v i) • h) =
      μ * (2 * n * pair u h + pair (linInv u h) P) := by
  simp only [boundary, dotProduct, linChrist, christ, Pi.add_apply,
    Matrix.smul_apply, linInv, raise, Matrix.mul_apply, Matrix.neg_apply,
    pair, half]
  tensor_ring over ℚ [hu.apply, hh.apply, hp.apply, tang_expand ht, unit_expand hv]

private theorem boundary_leaf (hg : IsMetric g) (hh : h.IsSymm)
    (hv : v ⬝ᵥ (g⁻¹ *ᵥ v) = 1) (ht : h *ᵥ (g⁻¹ *ᵥ v) = 0)
    {B : M} (hb : B.IsSymm) (n μ : R) :
    v ⬝ᵥ boundary μ g⁻¹ (fun i => v i • (B - (2 : R) • g)) h
        (fun i => ((n - 2) * v i) • h) =
      μ * (2 * (n - 1) * pair g⁻¹ h + pair (linInv g⁻¹ h) B) := by
  rw [boundary_lead hg.inv_isSymm hh hv ht (hb.sub (hg.isSymm.smul _))]
  have e := pair_linInv hg.inv_isSymm h g
  have z : linInv g⁻¹ g = -(g⁻¹) := by rw [linInv, raise, nonsing_inv_mul _ hg.isUnit_det, one_mul]
  rw [z] at e
  simp only [pair_eq_trace, transpose_neg, neg_mul, trace_neg] at e
  simp only [pair_eq_trace, mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, e]
  ring

private theorem dJ_indicial {k : M}
    (hg : IsMetric g) (hh : h.IsSymm) (hk : k.IsSymm)
    (hv : v ⬝ᵥ (g⁻¹ *ᵥ v) = 1)
    (ht : h *ᵥ (g⁻¹ *ᵥ v) = 0) (kt : k *ᵥ (g⁻¹ *ᵥ v) = 0)
    (n m μ : R) :
    v ⬝ᵥ dJ (indicial v g μ) (leading v n h) (leading v m k) =
      μ * ((m - 1) * pair g⁻¹ h * pair g⁻¹ k +
        (2 * (m - 1) + n) * pair (linInv g⁻¹ h) k) := by
  let s := tangent (indicial v g μ) (leading v n h)
  let B := duoM 0 (n • h)
  let w := duoV v 0
  let l := constJ (leading v m k)
  let g₁ := duoM g h
  let μ₁ := duo μ (dvol μ g⁻¹ h)
  have du : s.2.1 = g₁⁻¹ := (inv_duoM hg.isUnit_det h).symm
  have dv : w ⬝ᵥ (g₁⁻¹ *ᵥ w) = 1 := by
    rw [← du]; exact norm_duo hv ht
  have dt : duoM k 0 *ᵥ (g₁⁻¹ *ᵥ w) = 0 := by
    rw [show g₁⁻¹ = _ from inv_duoM hg.isUnit_det h]
    unfold w
    rw [mv_duo, mulVec_zero, linInv_mv_zero ht, add_zero, mv_duo, kt, mulVec_zero,
      zero_mulVec, add_zero]
    rfl
  have dg : s.1.2.1 = fun i => w i • (B - (2 : R[ε]) • g₁) := by
    funext i
    change duoM (((0 - 2) * (v i)) • g) (((n - 2) * v i) • h) = _
    simp only [w, B, g₁, duoV_apply, Pi.zero_apply, two_duo, duoM_smul, duoM_sub,
      zero_smul, add_zero]
    congr 1 <;> ext <;> simp <;> ring
  have dk : l.2.1 = fun i => ((duo m 0 - 2) * w i) • duoM k 0 := by
    funext i
    simp only [w, duoV_apply, Pi.zero_apply, two_duo, duo_sub, duo_mul, duoM_smul,
      sub_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_smul]
    rfl
  have htD := congrArg (fun X => w ⬝ᵥ X)
    (J_tangent_const (indicial v g μ) (leading v n h) (leading v m k))
  change w ⬝ᵥ boundary μ₁ s.2.1 s.1.2.1 (duoM k 0) l.2.1 = _ at htD
  have gb : IsMetric g₁ := hg.duo hh
  have bb : B.IsSymm := duoM_isSymm isSymm_zero (hh.smul _)
  rw [dg, dk, du,
    boundary_leaf gb (duoM_isSymm hk isSymm_zero) dv dt bb,
    show g₁⁻¹ = _ from inv_duoM hg.isUnit_det h, two_duo, one_duo, duo_sub,
    pair_duo, show linInv (duoM g⁻¹ (linInv g⁻¹ h)) (duoM k 0) = -raise _ _ from rfl,
    raise_duo, duoM_neg] at htD
  unfold w μ₁ B at htD
  rw [pair_duo, duo_mul, duo_mul, duo_add, duo_mul, dot_duo, zero_dotProduct, add_zero] at htD
  have f := congrArg (fun t : R[ε] => t.snd) htD
  simp only [duo_snd] at f
  rw [← f, ← linInv]
  have e : pair (linInv g⁻¹ k) (n • h) = n * pair (linInv g⁻¹ h) k := by
    rw [← pair_linInv hg.inv_isSymm k h, pair_eq_trace, Matrix.mul_smul,
      trace_smul, smul_eq_mul, pair_eq_trace]
  rw [e]
  have z (A : M) : pair A 0 = 0 := by rw [pair_eq_trace, mul_zero, trace_zero]
  simp only [dvol, z, ← hg.pair_inv, half]
  tensor_ring over ℚ

theorem W_indicial {k : M} (hg : IsMetric g) (hh : h.IsSymm) (hk : k.IsSymm)
    (hv : v ⬝ᵥ (g⁻¹ *ᵥ v) = 1)
    (ht : h *ᵥ (g⁻¹ *ᵥ v) = 0) (kt : k *ᵥ (g⁻¹ *ᵥ v) = 0)
    (n m μ : R) :
    v ⬝ᵥ W (indicial v g μ) (leading v n h) (leading v m k) =
      μ * (n - m) * (pair (raise g⁻¹ h) k - pair g⁻¹ h * pair g⁻¹ k) := by
  rw [W, dotProduct_sub, dJ_indicial hg hh hk hv ht kt,
    dJ_indicial hg hk hh hv kt ht, pair_linInv hg.inv_isSymm k h, linInv]
  simp only [pair_eq_trace, transpose_neg, neg_mul, trace_neg]
  ring

end Raw

/-! ## Pointwise versions -/

variable {F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Field E] [Algebra F E]
  [Cal.Spots F E]
  {z : (ι → F) → F} {x : ι → F} {g h k : Tensor ι F E}

theorem jetWt_indicial (hz : z x = 0) (n : E) (h : Tensor ι F E) :
    jetWt z (-2 + n) h x = Raw.leading (dz E z x) n (h x) := by
  ext <;> simp [jetWt, Raw.leading, hz, show -2 + n = n - 2 by ring, show n - 2 - 1 = n - 3 by ring]

theorem data_indicial (hz : z x = 0) (μ : (ι → F) → E) (g : Tensor ι F E) :
    data z μ g x = Raw.indicial (dz E z x) (g x) (μ x) := by
  rw [data, Raw.indicial, ← jetWt_indicial hz, add_zero, jetWt_negTwo]

variable [Algebra ℚ E]
variable (hz : z x = 0) (hg : IsMetric (g x))
    (hu : dz E z x ⬝ᵥ ((g x)⁻¹ *ᵥ dz E z x) = 1)
    (hh : (h x).IsSymm) (ht : h x *ᵥ ((g x)⁻¹ *ᵥ dz E z x) = 0)
include hz hg hu hh ht

theorem W_jetWt
    (hk : (k x).IsSymm) (kt : k x *ᵥ ((g x)⁻¹ *ᵥ dz E z x) = 0)
    (n m : E) (μ : (ι → F) → E) :
    dz E z x ⬝ᵥ Raw.W (data z μ g x) (jetWt z (-2 + n) h x) (jetWt z (-2 + m) k x) =
      μ x * (n - m) * (pair (raise (g x)⁻¹ (h x)) (k x) -
        pair (g x)⁻¹ (h x) * pair (g x)⁻¹ (k x)) := by
  rw [data_indicial hz, jetWt_indicial hz, jetWt_indicial hz]
  exact Raw.W_indicial hg hh hk hu ht kt ..

variable [EE.Theory] (hd : Fintype.card ι = 4)
include hd

theorem dB_jetWt (n : E) (μ : (ι → F) → E) :
    Raw.dT .ein (data z μ g x) (jetWt z (-2 + n) h x) =
      let t := pair (g x)⁻¹ (h x)
      (n / 2) • ((3 - n) • (h x - t • g x) +
        ((1 - n) * t) • vecMulVec (dz E z x) (dz E z x)) := by
  rw [data_indicial hz, jetWt_indicial hz, Raw.dB_indicial hd hg hu hh ht]
  rw [half, map_inv₀, map_ofNat]
  dsimp only
  rw [div_eq_mul_inv, mul_comm n]

theorem dN_jetWt (n : E) (μ : (ι → F) → E) :
    Raw.dT .ric (data z μ g x) (jetWt z (-2 + n) h x) =
      (n / 2) • ((3 - n) • h x +
        pair (g x)⁻¹ (h x) • (g x + (1 - n) • vecMulVec (dz E z x) (dz E z x))) := by
  rw [data_indicial hz, jetWt_indicial hz]
  have hr : half * n = n / 2 := by rw [half, map_inv₀, map_ofNat,
    div_eq_mul_inv, mul_comm n]
  rw [← hr]
  exact Raw.dN_indicial hd hg hu hh ht ..

theorem tf_indicial (htr : pair (g x)⁻¹ (h x) = 0)
    (o : Kind) (μ : (ι → F) → E) :
    Raw.dT o (data z μ g x) (jetWt z (-2 + 3) h x) = 0 := by
  rw [data_indicial hz, jetWt_indicial hz, Raw.dT_indicial hd hg hu hh ht]
  simp [htr, Raw.convertOut_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
