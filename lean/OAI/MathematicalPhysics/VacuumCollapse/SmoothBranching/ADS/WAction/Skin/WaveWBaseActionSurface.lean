module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionFiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Hypersurface algebra

Proof of `Skin.Theory`. We prove the boundary variation formula,
its antisymmetrized variation, Codazzi, and an area Lie-variation
formula. We start with differential algebras. We take the
second variation by passing to dual numbers.

* `v`: conormal raised to a vector.
* `s`: **inverse** squared length of conormal.
* `P`: tangential cometric.
* `B`: full covariant derivative of conormal.
* `t`: conormal mean-curvature trace (`meanNum`).

Then we specialize to ordinary fields via germs. Finally we
calculate variations in real metric families and show covariance
under coordinate change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped PlainSimp TensorRing.Gen

section

open Ext Ext.EE
open scoped Matrix DualNumber

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-- Hypersurface data with closed non-null conormal, over the
differential algebra with specified coordinate derivations. -/
structure Surface (D : CoordD ι R) where
  g : Matrix ι ι R
  ξ : ι → R
  μ : R
  metric : IsMetric g
  vol : D.IsVolume g μ
  closed (i j : ι) : D i (ξ j) = D j (ξ i)
  nonnull : IsUnit (ξ ⬝ᵥ (g⁻¹ *ᵥ ξ))

namespace Surface

variable {D : CoordD ι R} (f : Surface D)

def v : ι → R := f.g⁻¹ *ᵥ f.ξ
def s : R := Ring.inverse (f.ξ ⬝ᵥ f.v)
def P : Matrix ι ι R := f.g⁻¹ - f.s • Matrix.vecMulVec f.v f.v
def B : Matrix ι ι R := Matrix.of (D.nablaCov f.g f.ξ)
def t : R := pair f.P f.B

def mom : Matrix ι ι R := (2 * f.μ) • (f.P * f.B * f.P - f.t • f.P)
def corner (h : Matrix ι ι R) : ι → R := (2 * f.μ) • ((f.P * h) *ᵥ f.v)

def dv (h : Matrix ι ι R) : ι → R := linInv f.g⁻¹ h *ᵥ f.ξ
def dP (h : Matrix ι ι R) : Matrix ι ι R := linInv f.P h
def dB (h : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => -∑ a, D.linChrist f.g h a i j * f.ξ a
def dt (h : Matrix ι ι R) : R :=
  pair (f.dP h) f.B + pair f.P (f.dB h)
def dμ (h : Matrix ι ι R) : R := linVol f.μ f.g⁻¹ h

def dMom (h : Matrix ι ι R) : Matrix ι ι R :=
  (2 * f.dμ h) • (f.P * f.B * f.P - f.t • f.P) +
    (2 * f.μ) • (f.dP h * f.B * f.P + f.P * f.dB h * f.P + f.P * f.B * f.dP h -
      f.dt h • f.P - f.t • f.dP h)

def dCorner (h k : Matrix ι ι R) : ι → R :=
  (2 * f.dμ h) • ((f.P * k) *ᵥ f.v) +
    (2 * f.μ) • ((f.dP h * k) *ᵥ f.v + (f.P * k) *ᵥ f.dv h)

lemma inverse_split (i j : ι) :
    f.g⁻¹ i j = f.P i j + f.s * f.v i * f.v j := by
  simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

lemma s_spec : f.s * (f.ξ ⬝ᵥ f.v) = 1 := Ring.inverse_mul_cancel _ f.nonnull

lemma P_symm : f.P.IsSymm := by
  unfold P
  exact f.metric.inv_isSymm.sub (Matrix.IsSymm.smul (by
    ext i j
    exact mul_comm _ _) _)

lemma dm_symm (i : ι) : (D.dm f.g i).IsSymm := f.metric.isSymm.map _

lemma christ_swap (i j k : ι) : D.christ f.g i j k = D.christ f.g i k j :=
  christ_symm _ f.dm_symm i j k

lemma B_symm : f.B.IsSymm := by
  ext i j
  change f.B j i = _
  simp only [B, CoordD.nablaCov, nablaCov, Matrix.of_apply, CoordD.dv, f.closed j i,
    f.christ_swap _ j i]

lemma mom_symm : f.mom.IsSymm :=
  ((raise_isSymm f.P_symm f.B_symm).sub (f.P_symm.smul _)).smul _

/-! ### Covariant differentiation -/

lemma der_vol (i : ι) :
    D i f.μ = f.μ * ∑ a, D.christ f.g a i a := by
  rw [f.vol, CoordD.christ, christ_trace f.metric.inv_isSymm, linVol]
  ring

lemma der_inv (i j k : ι) :
    D i (f.g⁻¹ j k) =
      -∑ a, (D.christ f.g j i a * f.g⁻¹ a k + D.christ f.g k i a * f.g⁻¹ j a) := by
  rw [← D.dm_apply, D.dm_inv f.metric.isUnit_det]
  simp only [linInv, raise, Matrix.neg_apply, Matrix.mul_apply, f.metric.eq_sum_christ f.dm_symm,
    CoordD.christ]
  tensor_ring over ℚ [f.metric.inv_mul', f.metric.inv_isSymm.apply, f.metric.isSymm.apply]

lemma der_ξ (i j : ι) :
    D i (f.ξ j) = f.B i j + ∑ a, D.christ f.g a i j * f.ξ a := by
  rw [B, Matrix.of_apply, CoordD.nablaCov, nablaCov, sub_add_cancel]
  rfl

lemma der_v (i j : ι) :
    D i (f.v j) = ∑ a, (f.g⁻¹ j a * f.B i a - D.christ f.g j i a * f.v a) := by
  simp only [v, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, f.der_ξ, f.der_inv]
  tensor_ring over ℚ

lemma der_length (i : ι) :
    D i (f.ξ ⬝ᵥ f.v) = 2 * ∑ a, f.B i a * f.v a := by
  simp only [dotProduct, map_sum, Derivation.leibniz, f.der_ξ, f.der_v]
  unfold v Matrix.mulVec dotProduct
  tensor_ring over ℚ [f.metric.inv_isSymm.apply]

lemma der_s (i : ι) : D i f.s = -f.s^2 * (2 * ∑ a, f.B i a * f.v a) := by
  rw [D.deriv_inv ((mul_comm ..).trans f.s_spec), der_length]

lemma der_P (i j k : ι) :
    D i (f.P j k) =
      -(∑ a, (D.christ f.g j i a * f.P a k + D.christ f.g k i a * f.P j a)) -
      f.s * ∑ a, f.B i a * (f.v j * f.P a k + f.v k * f.P j a) := by
  conv => lhs; unfold P
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, map_sub,
    Derivation.leibniz, der_s, der_inv, der_v]
  simp only [f.inverse_split]
  tensor_ring over ℚ [f.P_symm.apply]

lemma der_mat (h : Matrix ι ι R) (i j k : ι) :
    D i (h j k) = D.nabla f.g h i j k +
      ∑ a, (D.christ f.g a i j * h a k + D.christ f.g a i k * h j a) := by
  rw [CoordD.nabla, nabla, Matrix.of_apply, sub_add_cancel]
  rfl

lemma nabla_swap {h : Matrix ι ι R} (hh : h.IsSymm) (i j k : ι) :
    D.nabla f.g h i j k = D.nabla f.g h i k j := by
  simp only [CoordD.nabla, nabla, Matrix.of_apply, D.dm_apply, hh.apply j k]
  tensor_ring over ℚ [hh.apply]

/-! ### Hypersurface variation -/

omit [Fintype ι] [DecidableEq ι] in
private lemma der_two (i : ι) : D i 2 = 0 := by
  simpa only [Nat.cast_ofNat] using (D i).map_natCast 2

lemma corner_div {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.div (f.corner h) = 2 * f.μ *
      ((∑ i, ∑ j, ∑ k, f.P i j * D.nabla f.g h i j k * f.v k) +
      pair (f.P * f.B * f.P) h - f.s * f.t * (f.v ⬝ᵥ (h *ᵥ f.v))) := by
  plain simp only [CoordD.div, corner, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, t, pair, map_sum, Derivation.leibniz, der_two,
    f.der_P, f.der_mat h, f.der_v, f.der_vol]
  simp only [f.inverse_split]
  tensor_ring over ℚ [f.christ_swap, f.B_symm.apply, f.P_symm.apply, hh.apply]

lemma dB_alt [EE.Theory] {h : Matrix ι ι R} (hh : h.IsSymm) (i j : ι) :
    f.dB h i j = -half * ∑ a, f.v a *
      (D.nabla f.g h i j a + D.nabla f.g h j i a - D.nabla f.g h a i j) := by
  plain simp only [dB, Matrix.of_apply, (D.facts f.metric).linChrist_eq hh, christ,
    v, Matrix.mulVec, dotProduct]
  tensor_ring over ℚ [f.metric.inv_isSymm.apply]

lemma normal_boundary [EE.Theory] {h : Matrix ι ι R} (hh : h.IsSymm) :
    f.ξ ⬝ᵥ D.boundary f.μ f.g h =
      2 * f.μ * (pair f.g⁻¹ (f.dB h) +
        half * ∑ a, f.v a * pair f.g⁻¹ (D.nabla f.g h a)) := by
  have q : linChrist f.g⁻¹ (D.dm f.g) h (D.dm h) = christ f.g⁻¹ (D.nabla f.g h) :=
    (D.facts f.metric).linChrist_eq hh
  plain simp only [dotProduct, CoordD.boundary, boundary, pair, dB, Matrix.of_apply,
    CoordD.linChrist, q, christ, v, Matrix.mulVec]
  tensor_ring over ℚ [f.metric.inv_isSymm.apply]

theorem boundary_formula [EE.Theory] {h : Matrix ι ι R} (hh : h.IsSymm) :
    f.ξ ⬝ᵥ D.boundary f.μ f.g h =
      4 * (f.dμ h * f.t + f.μ * f.dt h) + pair f.mom h + D.div (f.corner h) := by
  rw [corner_div _ hh, normal_boundary _ hh]
  plain simp only [dμ, linVol, dt, dP, linInv, raise, mom, pair, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    f.dB_alt hh, half, f.inverse_split]
  tensor_ring over ℚ [f.P_symm.apply, f.nabla_swap hh]

/-! ### Momentum constraint -/

def shear : R := f.t^2 - pair (f.P * f.B * f.P) f.B

lemma div_mom_curl (j : ι) :
    D.divDen f.g f.mom j =
      2 * f.μ * ((∑ a, ∑ i, ∑ b, f.P b j * f.P i a *
        (D.nabla f.g f.B i b a - D.nabla f.g f.B b i a)) +
        f.s * f.shear * f.v j) := by
  plain simp only [CoordD.divDen, divDen, D.dm_apply, mom, shear, t, pair, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul, Derivation.leibniz, der_two, f.der_vol,
    map_sum, map_sub, f.der_mat f.B, f.der_P]
  tensor_ring over ℚ [f.christ_swap, f.P_symm.apply, f.B_symm.apply, f.nabla_swap f.B_symm]

lemma curl_B [EE.Theory] (i j k : ι) :
    D.nabla f.g f.B i j k - D.nabla f.g f.B j i k =
      -∑ a, f.v a * D.riemann f.g a k i j := by
  refine ((D.facts f.metric).secondCov_comm f.ξ i j k).trans ?_
  plain simp only [CoordD.riemann, riemann, CoordD.riemannUp, v, Matrix.mulVec, dotProduct]
  tensor_ring over ℚ [f.metric.inv_mul', f.metric.inv_isSymm.apply]

lemma div_mom [EE.Theory] (j : ι) :
    D.divDen f.g f.mom j =
      2 * f.μ * ((∑ a, ∑ b, f.P b j * f.v a * D.ricci f.g a b) +
        f.s * f.shear * f.v j) := by
  plain simp only [div_mom_curl, curl_B, CoordD.riemann, CoordD.ricci,
    ← f.metric.contract_riemann, f.inverse_split]
  tensor_ring over ℚ [(D.isMetricJet f.metric).riemann_isCurv.skew_left, f.P_symm.apply]

/-- Momentum constraint, modulo the normal component. -/
theorem codazzi [EE.Theory] (Y : ι → R) (Λ : R) :
    ∃ c, pair f.mom (D.lieCov Y f.g) +
        2 * (f.ξ ⬝ᵥ ((D.density Λ f.μ f.g * f.g) *ᵥ Y)) =
      2 * D.div ((f.mom * f.g) *ᵥ Y) + c * (f.ξ ⬝ᵥ Y) := by
  let c := 4 * f.μ * (Λ - half * D.scalar f.g +
    f.s * (f.v ⬝ᵥ (D.ricci f.g *ᵥ f.v) - f.shear))
  refine ⟨c, ?_⟩
  rw [(D.facts f.metric).pair_lieCov f.mom_symm, Matrix.mulVec_mulVec]
  suffices 2 * (f.ξ ⬝ᵥ ((D.density Λ f.μ f.g * f.g) *ᵥ Y)) =
      2 * (D.divDen f.g f.mom ⬝ᵥ (f.g *ᵥ Y)) + c * (f.ξ ⬝ᵥ Y) by
    rw [this]; ring
  unfold c
  plain simp only [Matrix.mulVec, dotProduct, div_mom, CoordD.density, density, raise,
    Matrix.mul_apply, Matrix.smul_apply, einstein, Matrix.add_apply, CoordD.ricci,
    CoordD.scalar, P, Matrix.sub_apply, Matrix.vecMulVec_apply, v]
  tensor_ring over ℚ [f.metric.inv_mul', f.metric.inv_isSymm.apply, f.metric.isSymm.apply]

/-! ### Area current -/

def IsLength (L : R) : Prop :=
  ∀ i, D i L = half * L * f.s * D i (f.ξ ⬝ᵥ f.v)

lemma area_div {L : R} (hL : f.IsLength L) (j : ι) :
    D.divDen f.g ((f.μ * L) • f.P) j = -(f.μ * L * f.s * f.t) * f.v j := by
  unfold IsLength at hL
  plain simp only [CoordD.divDen, divDen, D.dm_apply, Matrix.smul_apply, smul_eq_mul,
    Derivation.leibniz, hL, der_length, der_vol, der_P, t, pair, half]
  tensor_ring over ℚ [f.christ_swap, f.B_symm.apply, f.P_symm.apply]

theorem area_lie_eq [EE.Theory] {L : R} (hL : f.IsLength L) (Y : ι → R) :
    half * (f.μ * L) * pair f.P (D.lieCov Y f.g) =
      D.div ((f.μ * L) • ((f.P * f.g) *ᵥ Y)) +
      f.μ * L * f.s * f.t * (f.ξ ⬝ᵥ Y) := by
  have q : D.divDen f.g ((f.μ * L) • f.P) ⬝ᵥ (f.g *ᵥ Y) =
      -(f.μ * L * f.s * f.t * (f.ξ ⬝ᵥ Y)) := by
    plain simp only [Matrix.mulVec, dotProduct, area_div _ hL, v]
    tensor_ring over ℚ [f.metric.inv_mul', f.metric.inv_isSymm.apply]
  rw [mul_assoc, ← smul_pair, (D.facts f.metric).pair_lieCov (f.P_symm.smul _),
    q, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, half_mul_two, one_mul,
    sub_neg_eq_add]

/-! ### Linearization over the dual numbers -/

section

omit [DecidableEq ι] [Algebra ℚ R]

lemma duo_dot (x y a b : ι → R) :
    duoV x y ⬝ᵥ duoV a b = duo (x ⬝ᵥ a) (x ⬝ᵥ b + y ⬝ᵥ a) := by
  simp only [dotProduct, duoV, duo_mul, sum_duo, Finset.sum_add_distrib]

lemma duo_mulVec (A B : Matrix ι ι R) (x y : ι → R) :
    duoM A B *ᵥ duoV x y = duoV (A *ᵥ x) (A *ᵥ y + B *ᵥ x) :=
  funext fun i => duo_dot (A i) (B i) x y

omit [Fintype ι] in
lemma duo_vecMulVec (x y : ι → R) :
    Matrix.vecMulVec (duoV x y) (duoV x y) =
      duoM (Matrix.vecMulVec x x) (Matrix.vecMulVec x y + Matrix.vecMulVec y x) := rfl

end

def dual {h : Matrix ι ι R} (hh : h.IsSymm) : Surface D.dual where
  g := duoM f.g h
  ξ := duoV f.ξ 0
  μ := duo f.μ (f.dμ h)
  metric := f.metric.duo hh
  vol := f.vol.dual f.metric h
  closed i j := by simp only [duoV, D.dual_duo, Pi.zero_apply, map_zero, f.closed i j]
  nonnull := by
    rw [inv_duoM f.metric.isUnit_det, duo_mulVec, duo_dot]
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr f.nonnull

variable {h k : Matrix ι ι R} (hh : h.IsSymm) (hk : k.IsSymm)

lemma dual_g : (f.dual hh).g = duoM f.g h := rfl
lemma dual_ξ : (f.dual hh).ξ = duoV f.ξ 0 := rfl
lemma dual_μ : (f.dual hh).μ = duo f.μ (f.dμ h) := rfl

lemma dual_v : (f.dual hh).v = duoV f.v (f.dv h) := by
  rw [v, dual_g, inv_duoM f.metric.isUnit_det, dual_ξ, duo_mulVec, Matrix.mulVec_zero,
    zero_add]
  rfl

lemma dual_s : (f.dual hh).s = duo f.s (-f.s^2 * (f.ξ ⬝ᵥ f.dv h)) := by
  apply (f.dual hh).nonnull.mul_right_cancel
  change _ * (_ ⬝ᵥ (f.dual hh).v) = _ * (_ ⬝ᵥ (f.dual hh).v)
  rw [s_spec, dual_v, dual_ξ, duo_dot, zero_dotProduct, add_zero, duo_mul, f.s_spec, one_duo]
  congr 1
  tensor_ring over ℚ [f.s_spec]

omit [DecidableEq ι] in
lemma lin_projection {u : Matrix ι ι R} (hu : u.IsSymm) (hh : h.IsSymm) (ξ : ι → R) (c : R) :
    let v := u *ᵥ ξ
    let w := linInv u h *ᵥ ξ
    linInv u h -
      (c • (Matrix.vecMulVec v w + Matrix.vecMulVec w v) +
        (-c^2 * (ξ ⬝ᵥ w)) • Matrix.vecMulVec v v) =
      linInv (u - c • Matrix.vecMulVec v v) h := by
  ext i j
  plain simp only [linInv, raise, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply]
  tensor_ring over ℚ [hu.apply, hh.apply]

lemma dual_P : (f.dual hh).P = duoM f.P (f.dP h) := by
  rw [P, dual_g, inv_duoM f.metric.isUnit_det, dual_s, dual_v, duo_vecMulVec, duoM_smul,
    duoM_sub]
  exact congrArg (duoM _) (lin_projection f.metric.inv_isSymm hh f.ξ f.s)

lemma dual_B : (f.dual hh).B = duoM f.B (f.dB h) := by
  ext i j : 1
  simp only [B, dual_g, dual_ξ, CoordD.nablaCov, nablaCov, CoordD.dv, dB, Matrix.of_apply,
    D.christ_duo f.metric.isUnit_det, duoV, Pi.zero_apply, D.dual_duo, map_zero, duo_mul,
    mul_zero, zero_add, sum_duo, duo_sub, zero_sub]
  rfl

lemma dual_t : (f.dual hh).t = duo f.t (f.dt h) := by
  rw [t, dual_P, dual_B, pair_duo, add_comm]
  rfl

lemma dual_mom : (f.dual hh).mom = duoM f.mom (f.dMom h) := by
  simp only [mom, dual_P, dual_B, dual_t, dual_μ, duoM_mul, duoM_sub, duoM_smul, two_duo,
    duo_mul, zero_mul, add_zero]
  congr 1
  rw [dMom, add_mul]
  simp only [smul_sub, smul_add]
  abel

lemma dual_corner (k : Matrix ι ι R) :
    (f.dual hh).corner (duoM k 0) = duoV (f.corner k) (f.dCorner h k) := by
  rw [corner, dual_μ, dual_P, dual_v, two_duo, duo_mul, zero_mul, add_zero, duoM_mul,
    mul_zero, zero_add, duo_mulVec, Formal.duoV_smul, dCorner]
  congr 1
  rw [add_comm, add_comm ((f.P * k) *ᵥ _)]

include hh in
lemma dMom_symm : (f.dMom h).IsSymm := by
  have e := (f.dual hh).mom_symm
  rw [dual_mom] at e
  ext i j
  exact congrArg TrivSqZeroExt.snd (e.apply i j)

/-! ### Second variation -/

open Formal

def counter : R := 4 * (f.μ * f.t)

lemma counter_map (ρ : R →+* R) (p : Surface D)
    (hm : Raw.mapState ρ (Formal.data D f.μ f.g) = Formal.data D p.μ p.g)
    (hn : ρ ∘ f.ξ = p.ξ)
    (hd : ∀ i j, ρ (D i (f.ξ j)) = D i (p.ξ j)) :
    ρ f.counter = p.counter := by
  have hu : (f.g⁻¹).map ρ = p.g⁻¹ := congrArg (fun a => a.2.1) hm
  have hμ : ρ f.μ = p.μ := congrArg (fun a => a.2.2) hm
  have hg : (fun i => (D.dm f.g i).map ρ) = D.dm p.g := congrArg (fun a => a.1.2.1) hm
  have hv : ρ ∘ f.v = p.v := by
    funext i
    rw [Function.comp_apply, v, ρ.map_mulVec, hu, hn]
    rfl
  have hs : ρ f.s = p.s := by
    have e := congrArg ρ f.s_spec
    rw [map_mul, ρ.map_dotProduct, hv, hn, map_one] at e
    exact p.nonnull.mul_right_cancel (e.trans p.s_spec.symm)
  have hP (i j : ι) : ρ (f.P i j) = p.P i j := by
    have hv' (k) : ρ (f.v k) = p.v k := congrFun hv k
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      map_sub, map_mul, hs, hv']
    rw [← hu]
    rfl
  have hB (i j : ι) : ρ (f.B i j) = p.B i j := by
    have hn' (k) : ρ (f.ξ k) = p.ξ k := congrFun hn k
    simp only [B, Matrix.of_apply, CoordD.nablaCov, nablaCov, CoordD.dv, CoordD.christ,
      map_sub, hd, map_sum, map_mul, map_christ, hu, hg, hn']
  simp only [counter, t, pair, map_mul, map_ofNat, hμ, map_sum, hP, hB]

lemma dual_duoVol : (f.dual hh).μ = duoVol f.μ f.g h :=
  (duoVol_eq f.metric ..).symm

lemma data_dual :
    Formal.data D.dual (f.dual hh).μ (f.dual hh).g =
      Raw.tangent (Formal.data D f.μ f.g) (Formal.jet D h) := by
  rw [dual_duoVol, dual_g, data_duo D f.metric.isUnit_det]

lemma counter_mixed :
    ((f.dual hh).dual (duoSym hk)).counter.snd.snd =
      ((f.dual hk).dual (duoSym hh)).counter.snd.snd := by
  have e := counter_map ((f.dual hh).dual (duoSym hk)) Raw.swap
    ((f.dual hk).dual (duoSym hh)) (by simp only [data_dual, jet_duo_zero, Raw.swap_tangent])
    rfl (fun i j => by
      simp only [dual_ξ, duoV, Pi.zero_apply, CoordD.dual_duo, map_zero]
      rfl)
  exact congrArg (fun z => z.snd.snd) e

variable [EE.Theory]

lemma counter_first :
    (f.dual hh).counter.snd =
      f.ξ ⬝ᵥ D.boundary f.μ f.g h - pair f.mom h - D.div (f.corner h) := by
  rw [boundary_formula _ hh]
  have q : (4 : R[ε]) = duo 4 0 := rfl
  rw [counter, q, dual_μ, dual_t, duo_mul, duo_mul, zero_mul, add_zero,
    add_comm (f.μ * f.dt h)]
  change 4 * (_ + _) = _
  ring

lemma counter_second :
    ((f.dual hh).dual (duoSym hk)).counter.snd.snd =
      f.ξ ⬝ᵥ Raw.dJ (Formal.data D f.μ f.g) (Formal.jet D h) (Formal.jet D k) -
      pair (f.dMom h) k - D.div (f.dCorner h k) := by
  rw [counter_first, dual_corner, dual_mom, dual_duoVol, dual_g, dual_ξ,
    boundary_duo D f.metric.isUnit_det, div_duo, duo_dot, pair_duo, duo_sub, duo_sub,
    pair_zero, zero_add, zero_dotProduct, add_zero]
  rfl

include hh hk in
theorem green_formula :
    f.ξ ⬝ᵥ Formal.green D f.μ f.g h k =
      pair (f.dMom h) k - pair (f.dMom k) h +
      D.div (f.dCorner h k - f.dCorner k h) := by
  have e := f.counter_mixed hh hk
  rw [counter_second _ hh hk, counter_second _ hk hh] at e
  rw [Formal.green, Raw.W, dotProduct_sub, div_sub]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at e
  rw [e]
  abel

end Surface
end

section

open Ext Cal Filter
open Ext.EE.Spot
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Field E] [Algebra ℚ E] [Algebra F E] [Streets F] [Spots F E]

/-! ## Tangency -/

section

variable (μ : (ι → F) → E) {g : Tensor ι F E} {ξ : (ι → F) → ι → E} {x : ι → F}
  (hs : Good g ξ x)

section

omit [Field F] [Algebra ℚ E] [Algebra F E] [Streets F] [Spots F E]

lemma tangent_symm (hg : (g x).IsSymm) : (tangent g ξ x).IsSymm :=
  hg.inv.sub (Matrix.IsSymm.smul (by
    ext i j
    exact mul_comm ..) _)

lemma tangent_normal (hsq : lsq g ξ x ≠ 0) : tangent g ξ x *ᵥ ξ x = 0 := by
  rw [tangent, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_comm, op_smul_eq_smul, smul_smul]
  rw [← lsq, inv_mul_cancel₀ hsq, one_smul, w, sub_self]

lemma normal_tangent (hg : (g x).IsSymm) (hsq : lsq g ξ x ≠ 0) :
    ξ x ᵥ* tangent g ξ x = 0 := by
  rw [← (tangent_symm (ξ := ξ) hg).eq, Matrix.vecMul_transpose, tangent_normal hsq]

end

include hs

omit [Field F] [Algebra F E] in
lemma mom_tan : mom μ g ξ x *ᵥ ξ x = 0 := by
  simp only [mom, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    tangent_normal hs.nonnull, Matrix.mulVec_zero, smul_zero, sub_self]

omit [Field F] [Algebra F E] in
lemma dMom_tan (h : Tensor ι F E) : dMom μ g ξ h x *ᵥ ξ x = 0 := by
  simp only [dMom, dTangent, EE.linInv, EE.raise, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, mom_tan _ hs,
    tangent_normal hs.nonnull, Matrix.mulVec_zero, smul_zero, neg_zero, sub_self, add_zero]

variable [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [City F]

omit [Algebra F E]

omit [Algebra ℚ E] in
lemma corner_tan (h : Tensor ι F E) : ξ x ⬝ᵥ corner μ g ξ h x = 0 := by
  rw [corner, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    normal_tangent hs.metric.isMetric.isSymm hs.nonnull, zero_dotProduct, smul_zero]

lemma dCorner_tan (h k : Tensor ι F E) : ξ x ⬝ᵥ dCorner μ g ξ h k x = 0 := by
  rw [dCorner, dotProduct_add, corner_tan _ hs, zero_add, dotProduct_smul, dotProduct_add]
  simp only [dTangent, EE.linInv, EE.raise, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec,
    dotProduct_neg, Matrix.dotProduct_mulVec,
    normal_tangent hs.metric.isMetric.isSymm hs.nonnull, Matrix.zero_vecMul,
    zero_dotProduct, neg_zero, add_zero, smul_zero]

end

/-! ## Application in germs -/

variable [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [City F] [Laws F E]

open Ext.EE.Spot.Fiber

section

variable {μ : (ι → F) → E} {g h k : Tensor ι F E} {ξ : (ι → F) → ι → E} {x : ι → F}

structure Match (f : Surface (coord x (E := E))) (μ : (ι → F) → E) (g : Tensor ι F E)
    (ξ : (ι → F) → ι → E) : Prop where
  frame : Frame f.g g
  normal : RepV f.ξ ξ
  vol : Rep f.μ μ

lemma exists_match (hs : Good g ξ x) (hμ : IsVolumeAt g μ x) :
    ∃ f : Surface (coord x), Match f μ g ξ := by
  have n := repV hs.nice
  refine ⟨⟨_, _, _, hs.metric.germMetric, hμ.germVolume hs.metric, ?_, ?_⟩,
    hs.metric.frame, n, hμ.rep⟩
  · intro i j
    exact (((n j).deriv i).iff ((n i).deriv j)).mpr (hs.closed.mono fun _ e => e.apply i j)
  · exact (n.dot (hs.metric.frame.inv.mulVec n)).isUnit hs.nonnull

namespace Match

variable {f : Surface (coord x (E := E))} (r : Match f μ g ξ)
  {H K : Matrix ι ι (Fiber x E)}
include r

lemma v : RepV f.v (w g ξ) :=
  r.frame.inv.mulVec r.normal

lemma sq : Rep (f.ξ ⬝ᵥ f.v) (lsq g ξ) := r.normal.dot r.v

lemma nonnull : lsq g ξ x ≠ 0 := r.sq.isUnit_iff.mp f.nonnull

lemma s : Rep f.s (fun y => (lsq g ξ y)⁻¹) := by
  have e := germ_inv r.sq.nice r.nonnull
  rw [r.sq.germ_eq] at e
  rw [f.nonnull.mul_right_cancel
    (f.s_spec.trans ((mul_comm ..).trans e).symm)]
  exact rep (r.sq.nice.inv r.nonnull)

lemma P : RepM f.P (tangent g ξ) :=
  fun i j => (r.frame.inv i j).sub (r.s.mul ((r.v i).mul (r.v j)))

lemma B : RepM f.B (second g ξ) := r.frame.nablaCov r.normal

lemma t : Rep f.t (meanNum g ξ) := r.P.pair r.B

lemma mom : RepM f.mom (mom μ g ξ) :=
  ((r.P.raise r.B).sub (r.P.smul r.t)).smul (Rep.two.mul r.vol)

lemma corner (hh : RepM H h) : RepV (f.corner H) (corner μ g ξ h) :=
  ((r.P.mul hh).mulVec r.v).smul (Rep.two.mul r.vol)

lemma dμ (hh : RepM H h) : Rep (f.dμ H) (dVol μ g h) :=
  r.vol.linVol r.frame.inv hh

lemma dP (hh : RepM H h) : RepM (f.dP H) (dTangent g ξ h) :=
  (r.P.raise hh).neg

lemma dv (hh : RepM H h) : RepV (f.dv H) (dWVec g ξ h) :=
  (r.frame.inv.raise hh).neg.mulVec r.normal

lemma dB (hh : RepM H h) : RepM (f.dB H) (dSecond g ξ h) :=
  fun i j => (repSum fun a => (r.frame.linChrist hh a i j).mul (r.normal a)).neg

lemma dt (hh : RepM H h) : Rep (f.dt H) (dMeanNum g ξ h) :=
  ((r.dP hh).pair r.B).add (r.P.pair (r.dB hh))

lemma dMom (hh : RepM H h) : RepM (f.dMom H) (dMom μ g ξ h) :=
  (((r.P.raise r.B).sub (r.P.smul r.t)).smul (Rep.two.mul (r.dμ hh))).add
    ((((((((r.dP hh).mul r.B).mul r.P).add (r.P.raise (r.dB hh))).add
      ((r.P.mul r.B).mul (r.dP hh))).sub (r.P.smul (r.dt hh))).sub
      ((r.dP hh).smul r.t)).smul (Rep.two.mul r.vol))

lemma dCorner (hh : RepM H h) (hk : RepM K k) :
    RepV (f.dCorner H K) (dCorner μ g ξ h k) :=
  (((r.P.mul hk).mulVec r.v).smul (Rep.two.mul (r.dμ hh))).add
    (((((r.dP hh).mul hk).mulVec r.v).add
      ((r.P.mul hk).mulVec (r.dv hh))).smul (Rep.two.mul r.vol))

end Match

omit [Field F] [Algebra F E] [Streets F] [Spots F E] [LinearOrder F]
  [IsStrictOrderedRing F] [Spots F F] [City F] [Laws F E] in
lemma dCorner_zero (hh : h x *ᵥ w g ξ x = 0) (hk : k x *ᵥ w g ξ x = 0) :
    dCorner μ g ξ h k x = 0 := by
  have e : dWVec g ξ h x = 0 := by
    rw [dWVec, EE.linInv, EE.raise, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← w, hh, Matrix.mulVec_zero, neg_zero]
  simp only [dCorner, corner, ← Matrix.mulVec_mulVec, hk, e, Matrix.mulVec_zero, smul_zero,
    add_zero]

theorem skin_facts [EE.Theory] (hs : Good g ξ x) (hμ : IsVolumeAt g μ x) :
    Facts μ g ξ x := by
  obtain ⟨f, r⟩ := exists_match hs hμ
  have gr {h k} (hh : SymAt h x) (hk : SymAt k x) :
      ξ x ⬝ᵥ green μ g h k x =
        EE.pair (dMom μ g ξ h x) (k x) - EE.pair (dMom μ g ξ k x) (h x) +
        divergence (dCorner μ g ξ h k - dCorner μ g ξ k h) x :=
    (r.normal.dot (Bridge.repGreen r.frame r.vol hh.rep hk.rep)).eq
      ((((r.dMom hh.rep).pair hk.rep).sub ((r.dMom hk.rep).pair hh.rep)).add
        ((r.dCorner hh.rep hk.rep).sub (r.dCorner hk.rep hh.rep)).div)
      (f.green_formula hh.r_symm hk.r_symm)
  constructor
  · exact r.mom.transpose.eq r.mom f.mom_symm
  · exact mom_tan μ hs
  · intro h hh
    exact (r.dMom hh.rep).transpose.eq (r.dMom hh.rep) (f.dMom_symm hh.r_symm)
  · exact dMom_tan μ hs
  · exact corner_tan μ hs
  · exact dCorner_tan μ hs
  · intro h hh
    exact (r.normal.dot (r.frame.boundary r.vol hh.rep)).eq
      (((Bridge.four.mul (((r.dμ hh.rep).mul r.t).add (r.vol.mul (r.dt hh.rep)))).add
        (r.mom.pair hh.rep)).add (r.corner hh.rep).div)
      (f.boundary_formula hh.r_symm)
  · exact gr
  · intro h k hh hk p q
    rw [gr hh hk, add_eq_left]
    refine Finset.sum_eq_zero fun i _ =>
      (D_congr (nice_const 0) ?_ _).symm.trans (D_const ..)
    filter_upwards [p, q] with y a b
    rw [Pi.sub_apply, dCorner_zero a b, dCorner_zero b a, sub_self, Pi.zero_apply]
  · intro Y hY e Λ
    obtain ⟨c, he⟩ := f.codazzi (germV x Y) (C x Λ)
    have v := repV hY
    have h := ((r.mom.pair (v.lieCov r.frame.rep)).add
      (Rep.two.mul (r.normal.dot (((r.frame.density Λ r.vol).mul r.frame.rep).mulVec v)))).eq
      ((Rep.two.mul ((r.mom.mul r.frame.rep).mulVec v).div).add
        (c.rep_liftField.mul (r.normal.dot v))) he
    rwa [e, mul_zero, add_zero] at h

end

variable [Laws F F]

theorem skin_area [EE.Theory] {μ : (ι → F) → F} {g : Tensor ι F F} {ξ Y : (ι → F) → ι → F}
    {x : ι → F}
    (hs : Good g ξ x) (hμ : IsVolumeAt g μ x) (hY : niceV Y x) (e : ξ x ⬝ᵥ Y x = 0) :
    dArea μ g ξ (lieCov Y g) x =
      divergence (fun y => area μ g ξ y • ((tangent g ξ y * g y) *ᵥ Y y)) x := by
  obtain ⟨f, r⟩ := exists_match hs hμ
  let L := germ x (unitLen g ξ)
  have l : Rep L (unitLen g ξ) := rep (nice_rt r.sq.nice r.nonnull)
  have hl : f.IsLength L := by
    intro i
    refine ((l.deriv i).iff (((Rep.half.mul l).mul r.s).mul (r.sq.deriv i))).mpr ?_
    filter_upwards [r.sq.nice.eventually, r.sq.nice.eventually_ne r.nonnull] with y hy hn
    unfold unitLen
    rw [D_rt hy hn, EE.half, map_inv₀, map_ofNat, div_eq_mul_inv, mul_inv]
    ring
  have a : Rep (f.μ * L) (area μ g ξ) := r.vol.mul l
  have v := repV hY
  have h := ((Rep.half.mul a).mul (r.P.pair (v.lieCov r.frame.rep))).eq
    ((((r.P.mul r.frame.rep).mulVec v).smul a).div.add
      (((a.mul r.s).mul r.t).mul (r.normal.dot v)))
    (f.area_lie_eq hl _)
  rw [e, mul_zero, add_zero, EE.half, map_inv₀, map_ofNat, mul_comm (2⁻¹ : F)] at h
  rw [dArea, div_eq_mul_inv]
  exact h

/-! ## Variation in real metric families -/

structure Bend (s : F) (f : F → F) (v : F) : Prop where
  nice : niceAt f s
  rate : dot f s = v

abbrev BendM (s : F) (A : F → Matrix ι ι F) (V : Matrix ι ι F) :=
  ∀ i j, Bend s (fun t => A t i j) (V i j)

namespace Bend

variable {s : F} {f g : F → F} {x y : F}

omit [LinearOrder F] [IsStrictOrderedRing F] [City F]

lemma const (c : F) : Bend s (fun _ => c) 0 := ⟨niceAt.const c, dot_const c⟩

lemma add (a : Bend s f x) (b : Bend s g y) : Bend s (fun t => f t + g t) (x + y) :=
  ⟨a.nice.add b.nice, by rw [dot_add a.nice b.nice, a.rate, b.rate]⟩

lemma sub (a : Bend s f x) (b : Bend s g y) : Bend s (fun t => f t - g t) (x - y) :=
  ⟨a.nice.sub b.nice, by rw [dot_sub a.nice b.nice, a.rate, b.rate]⟩

lemma mul (a : Bend s f x) (b : Bend s g y) :
    Bend s (fun t => f t * g t) (x * g s + f s * y) :=
  ⟨a.nice.mul b.nice, by rw [dot_mul a.nice b.nice, a.rate, b.rate]⟩

lemma mul_const (a : Bend s f x) (c : F) : Bend s (fun t => f t * c) (x * c) := by
  simpa only [mul_zero, add_zero] using a.mul (const c)

lemma const_mul (a : Bend s f x) (c : F) : Bend s (fun t => c * f t) (c * x) := by
  simpa only [zero_mul, zero_add] using (const c).mul a

lemma inv (a : Bend s f x) (h : f s ≠ 0) :
    Bend s (fun t => (f t)⁻¹) (-((f s)⁻¹ ^ 2) * x) :=
  ⟨a.nice.inv h, by
    rw [dot_inv a.nice h, a.rate, div_eq_mul_inv, inv_pow]; ring⟩

omit [DecidableEq ι] in
lemma sum {u : ι → F → F} {v : ι → F} (a : ∀ i, Bend s (u i) (v i)) :
    Bend s (fun t => ∑ i, u i t) (∑ i, v i) :=
  ⟨niceAt_sum fun i => (a i).nice,
    (dot_sum fun i => (a i).nice).trans (Finset.sum_congr rfl fun i _ => (a i).rate)⟩

end Bend

namespace BendM

variable {s : F} {A B : F → Matrix ι ι F} {V W : Matrix ι ι F}

omit [DecidableEq ι] [LinearOrder F] [IsStrictOrderedRing F] [City F]

omit [Fintype ι] [Laws F F] [Streets F] [Field F] in
lemma rate (a : BendM s A V) : dotM A s = V :=
  Matrix.ext fun i j => (a i j).rate

omit [Fintype ι] in
lemma sub (a : BendM s A V) (b : BendM s B W) :
    BendM s (fun t => A t - B t) (V - W) :=
  fun i j => (a i j).sub (b i j)

omit [Fintype ι] in
lemma smul {f : F → F} {v : F} (a : BendM s A V) (c : Bend s f v) :
    BendM s (fun t => f t • A t) (v • A s + f s • V) :=
  fun i j => c.mul (a i j)

lemma mul (a : BendM s A V) (b : BendM s B W) :
    BendM s (fun t => A t * B t) (V * B s + A s * W) := by
  intro i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Bend.sum fun k => (a i k).mul (b k j)

lemma pair (a : BendM s A V) (b : BendM s B W) :
    Bend s (fun t => EE.pair (A t) (B t)) (EE.pair V (B s) + EE.pair (A s) W) := by
  unfold EE.pair
  simp only [← Finset.sum_add_distrib]
  exact Bend.sum fun i => Bend.sum fun j => (a i j).mul (b i j)

end BendM

theorem skin_vary {g : F → Tensor ι F F} {ξ : (ι → F) → ι → F} {s : F} {x : ι → F}
    (hs : Good (g s) ξ x) (hg : niceJointM g s x)
    (he : ∀ᶠ t in hoodAt s, (g t x).IsSymm) :
    Vary g ξ (vel g s) s x := by
  let h := vel g s
  have sym : (h x).IsSymm :=
    Matrix.ext fun i j => dot_congr (hg.time j i) (he.mono fun t e => e.apply i j)
  have us := hs.metric.isMetric.inv_isSymm
  have det := hs.metric.isMetric.isUnit_det.ne_zero
  have μ : Bend s (fun t => vol (g t) x) (dVol (vol (g s)) (g s) h x) :=
    ⟨(moves_vol hg det).niceVol,
      (moves_vol hg det).velVol.trans (Raw.dvol_eq us ..)⟩
  have u : BendM s (fun t => (g t x)⁻¹) (EE.linInv (g s x)⁻¹ (h x)) :=
    fun i j => ⟨hg.time.inv det i j,
      congrArg (fun m => m i j) (dotM_inv hg.time det)⟩
  have v (i) : Bend s (fun t => w (g t) ξ x i) (dWVec (g s) ξ h x i) :=
    Bend.sum fun j => (u i j).mul_const (ξ x j)
  have l : Bend s (fun t => lsq (g t) ξ x) (ξ x ⬝ᵥ dWVec (g s) ξ h x) :=
    Bend.sum fun i => (v i).const_mul (ξ x i)
  have p : BendM s (fun t => tangent (g t) ξ x) (dTangent (g s) ξ h x) := by
    unfold dTangent tangent w
    rw [← Surface.lin_projection us sym]
    intro i j
    rw [Matrix.sub_apply, add_comm]
    refine (u i j).sub ((l.inv hs.nonnull).mul ?_)
    rw [Matrix.add_apply, add_comm]
    exact (v i).mul (v j)
  have dg (i j k) : Bend s (fun t => dm (g t) x i j k) (dm h x i j k) :=
    ⟨((hg j k).diff i).time, dot_D (hg j k) i⟩
  have c (i j k) :
      Bend s (fun t => christ (g t) x i j k) (linChrist (g s) h x i j k) := by
    rw [linChrist, EE.linChrist]
    simp only [Pi.add_apply, EE.christ]
    rw [add_comm, ← mul_add, ← Finset.sum_add_distrib]
    exact (Bend.sum fun a => (u i a).mul (((dg j k a).add (dg k j a)).sub (dg a j k))).const_mul _
  have b : BendM s (fun t => second (g t) ξ x) (dSecond (g s) ξ h x) := by
    intro i j
    rw [dSecond, Matrix.of_apply, ← zero_sub]
    exact (Bend.const _).sub (Bend.sum fun a => (c a i j).mul_const (ξ x a))
  have m : Bend s (fun t => meanNum (g t) ξ x) (dMeanNum (g s) ξ h x) := p.pair b
  have n : Bend s (fun t => unitLen (g t) ξ x)
      (unitLen (g s) ξ x * (ξ x ⬝ᵥ dWVec (g s) ξ h x) / (2 * lsq (g s) ξ x)) :=
    ⟨nice_rt l.nice hs.nonnull, (dot_rt l.nice hs.nonnull).trans (by rw [l.rate]; rfl)⟩
  change Vary g ξ h s x
  refine ⟨?_, ?_, m.rate, p.rate, ?_⟩
  · refine (μ.mul n).rate.trans ?_
    plain simp only [dVol, EE.linVol, dArea, area, tangent, EE.pair, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, dWVec, EE.linInv, EE.raise, w, Matrix.mulVec,
      dotProduct, Matrix.neg_apply, Matrix.mul_apply, EE.half, div_eq_mul_inv, mul_inv,
      map_inv₀, map_ofNat]
    tensor_ring [us.apply]
  · have q : unitLen (g s) ξ x ≠ 0 := rt_ne hs.nonnull
    unfold dMean mean
    rw [dot_div m.nice n.nice q, m.rate, n.rate]
    have q' := hs.nonnull
    field_simp
  · have e := ((((p.mul b).mul p).sub (p.smul m)).smul (μ.const_mul 2)).rate
    rw [add_mul, ← sub_sub] at e
    exact e

/-! ## Change of surface data -/

section

variable {g g' : Tensor ι F F} {ξ η φ : (ι → F) → ι → F} {x : ι → F} {c b : F}

lemma second_pull [EE.Theory] (hf : IsChartAt φ x)
    (hg : IsMetricAt g (φ x)) (hn : niceV ξ (φ x)) :
    second (EE.Spot.pull φ g) (fun y => (Jac φ y)ᵀ *ᵥ ξ (φ y)) x =
      (Jac φ x)ᵀ * second g ξ (φ x) * Jac φ x := by
  have dj (a i j) : D i (fun y => Jac φ y a j) x =
      (∑ b, Jac φ x a b * christ (EE.Spot.pull φ g) x b i j) -
      ∑ b, ∑ d, Jac φ x b i * Jac φ x d j * christ g (φ x) a b d :=
    eq_sub_of_add_eq' (hf.christ_pull hg a i j).symm
  have p (a) := (hn a).comp hf.nice
  have q := hf.nice.jac
  ext i j
  plain simp only [second, nablaCov, EE.nablaCov, Matrix.of_apply, Matrix.mul_apply,
    dv, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [D_sum (fun a => (q a j).mul (p a))]
  plain simp only [D_mul (q _ _) (p _), dj, D_comp_jac (hn _) hf.nice, jac_self]
  tensor_ring

omit [Streets F] [City F] [Laws F F] in
lemma Touch.sandwich (ht : Touch ξ η φ b x)
    (P : Matrix ι ι F) (hs : P.IsSymm) (hn : P *ᵥ η x = 0) :
    P * second g (fun y => (Jac φ y)ᵀ *ᵥ ξ (φ y)) x * P =
      b • (P * second g η x * P) := by
  have a (i) : η x ⬝ᵥ P i = 0 := (dotProduct_comm ..).trans (congrFun hn i)
  let q (ζ : (ι → F) → ι → F) i j :=
    ∑ a, ∑ d, ∑ e, P i a * P d j * christ g x e a d * ζ x e
  have r (ζ) (i j) :
      (P * second g ζ x * P) i j = P j ⬝ᵥ (Jac ζ x *ᵥ P i) - q ζ i j := by
    plain simp only [q, second, nablaCov, EE.nablaCov, Matrix.of_apply, Matrix.mul_apply,
      dv, Matrix.mulVec, dotProduct, Jac]
    tensor_ring [hs.apply]
  ext i j
  rw [Matrix.smul_apply, r, r, ht.deriv (a j) (a i), smul_eq_mul, mul_sub]
  congr 1
  simp only [q, ht.value, Pi.smul_apply]
  tensor_ring

section

omit [Streets F] [Spots F F] [City F] [Laws F F]

omit [DecidableEq ι] in
lemma pair_push (A P C : Matrix ι ι F) :
    EE.pair (A * P * Aᵀ) C = EE.pair P (Aᵀ * C * A) := by
  plain simp only [EE.pair, Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma tangent_idem (hg : EE.IsMetric (g x)) (hn : lsq g ξ x ≠ 0) :
    tangent g ξ x * g x * tangent g ξ x = tangent g ξ x := by
  have v : g x *ᵥ w g ξ x = ξ x := by
    rw [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg.isUnit_det, Matrix.one_mulVec]
  rw [Matrix.mul_assoc]
  conv => lhs; rhs; rhs; unfold tangent
  dsimp only
  rw [mul_sub, Matrix.mul_nonsing_inv _ hg.isUnit_det, Matrix.mul_smul,
    Matrix.mul_vecMulVec, v, mul_sub, mul_one, Matrix.mul_smul,
    Matrix.mul_vecMulVec, tangent_normal hn]
  simp

lemma pair_tangent (hg : EE.IsMetric (g x)) (hn : lsq g ξ x ≠ 0)
    (C : Matrix ι ι F) :
    EE.pair (g x) (tangent g ξ x * C * tangent g ξ x) =
      EE.pair (tangent g ξ x) C := by
  have q := (pair_push (tangent g ξ x) (g x) C).symm
  rwa [(tangent_symm hg.isSymm).eq, tangent_idem hg hn] at q

end

structure Change (g g' : Tensor ι F F) (ξ η φ : (ι → F) → ι → F)
    (c b : F) (x : ι → F) : Prop where
  good : Good g ξ (φ x)
  chart : IsChartAt φ x
  pc : 0 < c
  pb : 0 < b
  pull : ∀ᶠ y in hood x, g' y = c^2 • EE.Spot.pull φ g y
  touch : Touch ξ η φ b x

namespace Change

variable (r : Change g g' ξ η φ c b x)
include r

lemma metric : IsMetricAt (EE.Spot.pull φ g) x := r.good.metric.pull r.chart

lemma metric' : EE.IsMetric (g' x) := by
  rw [hood_self r.pull]
  exact r.metric.isMetric.smul (pow_ne_zero _ r.pc.ne').isUnit

lemma inv : (g' x)⁻¹ = (c^2)⁻¹ • (EE.Spot.pull φ g x)⁻¹ := by
  rw [hood_self r.pull]
  exact EE.smul_inv_eq (mul_inv_cancel₀ (pow_ne_zero _ r.pc.ne'))
    r.metric.isMetric.isUnit_det

lemma christ_same : christ g' x = christ (EE.Spot.pull φ g) x := by
  have a := dm_congr (r.metric.nice.smul (nice_const (c^2))) (EventuallyEq.symm r.pull)
  rw [christ, r.inv, ← a, dm_const_smul _ r.metric.nice]
  simpa only [christ, mul_one, one_smul] using
    EE.christ_rescale (mul_inv_cancel₀ (pow_ne_zero 2 r.pc.ne')) 1 _ _

lemma second_same (ζ : (ι → F) → ι → F) :
    second g' ζ x = second (EE.Spot.pull φ g) ζ x := by
  rw [second, second, nablaCov, nablaCov, r.christ_same]

omit [Laws F F] in
lemma volume : vol g' x =
    |(Jac φ x).det| * c^(Fintype.card ι) * vol g (φ x) := by
  rw [vol, hood_self r.pull, Matrix.det_smul, rt_mul, pow_right_comm, rt_sq_abs,
    abs_of_pos (pow_pos r.pc _), ← vol, EE.Spot.vol_pull]
  ring

local notation "A" => Jac φ x

variable [EE.Theory]

lemma push_inv : A * (g' x)⁻¹ * Aᵀ = (c^2)⁻¹ • (g (φ x))⁻¹ := by
  rw [r.inv, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (r.chart.inv_pull r.good.metric)

lemma push_w :
    A *ᵥ (b • w g' η x) = (c^2)⁻¹ • w g ξ (φ x) := by
  rw [w, ← Matrix.mulVec_smul, ← r.touch.value, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, r.push_inv, Matrix.smul_mulVec, w]

lemma length_sq : (c * b)^2 * lsq g' η x = lsq g ξ (φ x) := by
  have h : ξ (φ x) ⬝ᵥ (A *ᵥ (b • w g' η x)) = _ := congrArg _ r.push_w
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, r.touch.value,
    smul_dotProduct, dotProduct_smul, dotProduct_smul] at h
  rw [lsq, lsq, mul_pow, mul_assoc, sq b, mul_assoc b]
  exact (congrArg _ h).trans (mul_inv_cancel_left₀ (pow_ne_zero _ r.pc.ne') _)

lemma nonnull : lsq g' η x ≠ 0 :=
  right_ne_zero_of_mul (r.length_sq.symm ▸ r.good.nonnull)

lemma len : unitLen g' η x = unitLen g ξ (φ x) / (c * b) := by
  rw [unitLen, unitLen, ← r.length_sq, rt_mul, rt_sq_abs, abs_of_pos (mul_pos r.pc r.pb),
    mul_div_cancel_left₀ _ (mul_pos r.pc r.pb).ne']

lemma push_P : A * tangent g' η x * Aᵀ = (c^2)⁻¹ • tangent g ξ (φ x) := by
  have e : w g ξ (φ x) = c^2 • b • (A *ᵥ w g' η x) := by
    rw [← Matrix.mulVec_smul, r.push_w, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ r.pc.ne'), one_smul]
  rw [tangent, tangent, mul_sub, sub_mul, r.push_inv, smul_sub]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, ← r.length_sq, e]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hc := r.pc.ne'
  have hb := r.pb.ne'
  have hn := r.nonnull
  field_simp

local notation "P" => tangent g ξ (φ x)
local notation "P'" => tangent g' η x
local notation "H" => second g ξ (φ x)
local notation "H'" => second g' η x

lemma sandwich :
    P' * H' * P' = b⁻¹ • (P' * (Aᵀ * H * A) * P') := by
  rw [← second_pull r.chart r.good.metric r.good.nice, ← r.second_same,
    r.touch.sandwich P' (tangent_symm r.metric'.isSymm) (tangent_normal r.nonnull),
    smul_smul, inv_mul_cancel₀ r.pb.ne', one_smul]

lemma mean_num :
    meanNum g' η x = b⁻¹ * ((c^2)⁻¹ * meanNum g ξ (φ x)) := by
  rw [meanNum, ← pair_tangent r.metric' r.nonnull, r.sandwich, EE.pair_smul,
    pair_tangent r.metric' r.nonnull, ← pair_push, r.push_P, EE.smul_pair, meanNum]

theorem covariance : Covariance g g' ξ η x (φ x) A c b where
  tangent_eq := r.push_P
  area_eq := by
    rw [area, area, r.volume, r.len]
    ring
  mean_eq := by
    have hc := r.pc.ne'
    have hb := r.pb.ne'
    rw [mean, mean, r.mean_num, r.len]
    field_simp
  mom_eq := by
    have e : A * (P' * (Aᵀ * H * A) * P') * Aᵀ =
        (A * P' * Aᵀ) * H * (A * P' * Aᵀ) := by simp only [mul_assoc]
    rw [mom, mom, r.volume, r.mean_num, r.sandwich]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, e, r.push_P]
    ext i j
    plain simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      div_eq_mul_inv, mul_inv, ← inv_pow]
    tensor_ring

end Change

end

theorem theory [EE.Theory] : Theory where
  facts := skin_facts
  vary := skin_vary
  area_lie := skin_area
  covariance hs _ hf hd pc pb pull touch :=
    Change.covariance ⟨hs, ⟨hf, hd⟩, pc, pb, pull, touch⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WAction.Skin.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin
