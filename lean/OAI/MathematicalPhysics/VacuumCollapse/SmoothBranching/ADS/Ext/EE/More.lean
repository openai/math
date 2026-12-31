module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Further transformation formulas

* Weighted curvature formulas up to and including conformal boundary.
* Conformal rescaling.
* Variation along a multiple of the metric.
* Piola identity; covariance of divergence.
* A constant-matrix Ward identity (for the stress calculation;
  cf. F Sec. A3 and ADS bchirp).

Includes the proofs of the conformal part of `Theory`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section
open scoped TensorRing.Gen

section

open scoped Matrix

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-! ## Weighted formulas -/

lemma IsMetric.christ_weight {g : Matrix ι ι R} (hg : IsMetric g)
    (dg : ι → Matrix ι ι R) (z : R) (dz : ι → R) (i j k : ι) :
    christ g⁻¹ (weightOne z dz g dg) i j k =
      z * christ g⁻¹ dg i j k -
        (1 : Matrix ι ι R) i j * dz k - (1 : Matrix ι ι R) i k * dz j +
        g j k * (g⁻¹ *ᵥ dz) i := by
  simp only [christ, weightOne, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, half]
  tensor_ring over ℚ [hg.isSymm.apply, hg.inv_mul']

section

variable {g : Matrix ι ι R} {dg : ι → Matrix ι ι R} {ddg : ι → ι → Matrix ι ι R}
  (hg : IsMetricJet g dg ddg)
  (z : R) (dz : ι → R) {ddz : Matrix ι ι R} (hz : ddz.IsSymm)

local notation "w₁" => weightOne z dz g dg
local notation "w₂" => weightTwo z dz ddz g dg ddg
local notation "C" => conformalTerm z dz ddz g g⁻¹ dg

include hg hz

omit [Algebra ℚ R] in
lemma IsMetricJet.weight : IsMetricJet g w₁ w₂ where
  isUnit_det := hg.isUnit_det
  isSymm := hg.isSymm
  d_symm i := ((hg.d_symm i).smul z).sub (hg.isSymm.smul _)
  dd_symm i j := by
    unfold weightTwo
    exact (((hg.dd_symm i j).smul _).sub ((((hg.isSymm.smul _).add
      ((hg.d_symm i).smul _)).add ((hg.d_symm j).smul _)).smul _)).add (hg.isSymm.smul _)
  comm i j := by
    unfold weightTwo
    rw [hg.comm, hz.apply i j, add_right_comm (_ • g), mul_right_comm 6]

lemma IsMetricJet.riemann_weight :
    riemann g g⁻¹ w₁ w₂ = z ^ 2 • riemann g g⁻¹ dg ddg + kul g C := by
  funext i j k l
  simp only [(hg.weight z dz hz).riemann_formula, hg.riemann_formula,
    hg.isMetric.christ_weight, weightTwo, kul, conformalTerm, hess, Matrix.of_apply,
    nablaCov, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, half,
    hg.isMetric.eq_sum_christ hg.d_symm]
  tensor_ring over ℚ [hg.isSymm.apply, hg.isMetric.inv_isSymm.apply,
    hg.isMetric.mul_inv', christ_symm g⁻¹ hg.d_symm, hz.apply]

lemma IsMetricJet.ricci_weight :
    ricci g⁻¹ w₁ w₂ = z ^ 2 • ricci g⁻¹ dg ddg +
      ((Fintype.card ι : R) - 2) • C + pair g⁻¹ C • g := by
  ext j l
  rw [← hg.isMetric.contract_riemann, hg.riemann_weight z dz hz]
  simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  tensor_ring over ℚ [hg.isMetric.contract_kul C, hg.isMetric.contract_riemann dg ddg]

lemma IsMetricJet.einstein_weight (hd : Fintype.card ι = 4) (Λ : R) :
    einstein Λ g g⁻¹ w₁ w₂ = z ^ 2 • einstein 0 g g⁻¹ dg ddg +
      (2 : R) • C + (Λ - 2 * pair g⁻¹ C) • g := by
  ext
  simp only [einstein, scalar, hg.ricci_weight z dz hz, pair_add, pair_smul,
    hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, half]
  tensor_ring over ℚ

lemma IsMetricJet.schouten_weight (hd : Fintype.card ι = 4) :
    schouten g g⁻¹ w₁ w₂ = z ^ 2 • schouten g g⁻¹ dg ddg + C := by
  ext
  simp only [schouten, scalar, hg.ricci_weight z dz hz, pair_add, pair_smul,
    hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, half]
  tensor_ring over ℚ

lemma IsMetricJet.weyl_weight (hd : Fintype.card ι = 4) :
    weyl g g⁻¹ w₁ w₂ = z ^ 2 • weyl g g⁻¹ dg ddg := by
  rw [weyl, weyl, hg.riemann_weight z dz hz, hg.schouten_weight z dz hz hd]
  funext i j k l
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, kul, Matrix.add_apply, Matrix.smul_apply]
  tensor_ring over ℚ

section

omit hg hz [Fintype ι] [DecidableEq ι] [Algebra ℚ R]
variable (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

lemma weightOne_duo :
    weightOne (duo z 0) (fun i => duo (dz i) 0) (duoM g h) (fun i => duoM (dg i) (dh i)) =
      fun i => duoM (w₁ i) (weightOne z dz h dh i) := by
  funext i
  rw [weightOne, show (2 : DualNumber R) = duo 2 0 from rfl, duo_mul, mul_zero, zero_mul,
    add_zero, duoM_smul, duoM_smul, duoM_sub, zero_smul, zero_smul, add_zero, add_zero]
  rfl

lemma weightTwo_duo :
    weightTwo (duo z 0) (fun i => duo (dz i) 0) (duoM ddz 0) (duoM g h)
      (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j)) =
      fun i j => duoM (w₂ i j) (weightTwo z dz ddz h dh ddh i j) := by
  funext i j
  simp only [weightTwo, duoM_apply, Matrix.zero_apply,
    show (2 : DualNumber R) = duo 2 0 from rfl, show (6 : DualNumber R) = duo 6 0 from rfl,
    duo_pow, duo_mul, zero_mul, mul_zero, duoM_smul, zero_smul, add_zero, duoM_add, duoM_sub]

end

lemma IsMetricJet.linWeyl_weight (hd : Fintype.card ι = 4)
    {h : Matrix ι ι R} {dh : ι → Matrix ι ι R} {ddh : ι → ι → Matrix ι ι R}
    (hh : IsSymmJet h dh ddh) :
    linWeyl g g⁻¹ w₁ w₂ h (weightOne z dz h dh) (weightTwo z dz ddz h dh ddh) =
      z ^ 2 • linWeyl g g⁻¹ dg ddg h dh ddh := by
  have e := (hg.duo hh).weyl_weight (EE.duo z 0) (fun i => EE.duo (dz i) 0)
    (duoM_isSymm hz Matrix.isSymm_zero) hd
  rw [weightOne_duo, weightTwo_duo, inv_duoM hg.isUnit_det, weyl_duo, weyl_duo, duo_pow] at e
  funext i j k l
  have h := congrFun (congrFun (congrFun (congrFun e i) j) k) l
  simp only [Pi.smul_apply, smul_eq_mul, duo_mul, zero_mul, add_zero] at h
  exact congrArg TrivSqZeroExt.snd h

theorem proveWeightFacts : WeightFacts z dz ddz g dg ddg w₁ w₂ where
  isMetricJet := hg.weight z dz hz
  christ_weight := hg.isMetric.christ_weight dg z dz
  riemann_weight := hg.riemann_weight z dz hz
  ricci_weight := hg.ricci_weight z dz hz
  einstein_weight := hg.einstein_weight z dz hz
  schouten_weight := hg.schouten_weight z dz hz
  weyl_weight := hg.weyl_weight z dz hz
  linWeyl_weight := hg.linWeyl_weight z dz hz

end

/-! ## Rescaling -/

omit [DecidableEq ι] in
lemma linWeyl_rescale {a b : R} (hab : a * b = 1) (c : R)
    (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R) :
    linWeyl (a • g) (b • u) ((a * c) • dg) ((a * c ^ 2) • ddg)
      (a • h) ((a * c) • dh) ((a * c ^ 2) • ddh) =
      (a * c ^ 2) • linWeyl g u dg ddg h dh ddh := by
  have e := weyl_rescale (duo_mul_eq_one hab) (duo c 0)
    (duoM g h) (duoM u (linInv u h))
    (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
  simp only [duo_pow, duo_mul, zero_mul, add_zero, mul_zero, duoM_smul, zero_smul,
    duo_smul_d, duo_smul_dd, ← linInv_rescale hab, weyl_duo] at e
  funext i j k l
  have h := congrFun (congrFun (congrFun (congrFun e i) j) k) l
  simp only [Pi.smul_apply, smul_eq_mul, duo_mul, zero_mul, add_zero] at h
  exact congrArg TrivSqZeroExt.snd h

section

variable (D : CoordD ι R) {g : Matrix ι ι R} (hg : IsMetric g)
  {z w : R} (hz : z * w = 1)
include hg hz

lemma isVolume_scale {μ : R} (hμ : D.IsVolume g μ) :
    D.IsVolume (w ^ 2 • g) (w ^ Fintype.card ι * μ) := by
  have h : w ^ 2 * z ^ 2 = 1 := by rw [mul_comm, ← mul_pow, hz, one_pow]
  intro i
  have hp (n : ℕ) : D i (w ^ n) = w ^ n * n * z * D i w := by
    induction n with
    | zero => rw [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    | succ n ih =>
        rw [pow_succ, Derivation.leibniz, ih, Nat.cast_succ]
        tensor_ring over ℚ [hz]
  rw [Derivation.leibniz, hμ i, hp, smul_inv_eq h hg.isUnit_det, D.dm_smul, hp,
    linVol, linVol, smul_pair, pair_add, pair_smul, pair_smul, hg.pair_inv_self, Nat.cast_ofNat]
  unfold half
  tensor_ring over ℚ [hz]

theorem proveScaleFacts :
    CoordD.ScaleFacts D g z w (w ^ 2 • g) (D.weightOne z g) (D.weightTwo z g) := by
  have e : z ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hz, one_pow]
  have h : w ^ 2 * z ^ 2 = 1 := by rw [mul_comm, e]
  have hi := smul_inv_eq h hg.isUnit_det
  have cubic : w ^ 3 = w ^ 2 * w := pow_succ _ _
  have fourth : w ^ 4 = w ^ 2 * w ^ 2 := pow_add w 2 2
  have wt := proveWeightFacts (D.isMetricJet hg) z (D.ds z) (D.dds_isSymm z)
  change WeightFacts z _ _ _ _ _ (D.weightOne z g) (D.weightTwo z g) at wt
  constructor
  · exact hg.smul ⟨⟨_, _, h, e⟩, rfl⟩
  · exact hi
  · exact D.dm_scale hz g
  · exact D.ddm_scale hz g
  · rw [CoordD.christ, hi, D.dm_scale hz, cubic, christ_rescale h]
  · rw [CoordD.riemann, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth, riemann_rescale h]
  · rw [CoordD.ricci, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth, ricci_rescale h]
  · rw [CoordD.scalar, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth,
      scalar_rescale h, e, one_mul]
  · intro Λ
    rw [CoordD.einstein, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth,
      ← einstein_rescale h, e, one_mul]
  · intro Λ μ
    rw [CoordD.density, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth]
    have r := density_rescale h w 1 Λ μ g g⁻¹ (D.weightOne z g) (D.weightTwo z g)
    rw [e, one_mul, one_mul, one_mul, sq (z ^ 2), mul_assoc (z ^ 2), e, mul_one] at r
    exact r
  · intro t
    rw [CoordD.linChrist, hi, D.dm_scale hz, D.dm_scale hz, cubic, linChrist_rescale h]
  · intro μ t
    rw [CoordD.boundary, hi, D.dm_scale hz, D.dm_scale hz, cubic]
    have r := boundary_rescale h w 1 μ g⁻¹ (D.weightOne z g) t (D.weightOne z t)
    have p : z ^ 2 * w = z := by rw [sq, mul_assoc, hz, mul_one]
    rw [one_mul, one_mul, p] at r
    exact r
  · exact isVolume_scale D hg hz
  · intro hd
    rw [CoordD.weyl, hi, D.dm_scale hz, D.ddm_scale hz, cubic, fourth, weyl_rescale h,
      wt.weyl_weight hd, smul_smul, mul_assoc, h, mul_one]
    rfl
  · intro hd t ht
    have r := wt.linWeyl_weight hd (D.isSymmJet ht)
    change linWeyl _ _ _ _ t (D.weightOne z t) (D.weightTwo z t) = z ^ 2 • D.linWeyl g t at r
    rw [CoordD.linWeyl, hi, D.dm_scale hz, D.ddm_scale hz, D.dm_scale hz, D.ddm_scale hz,
      cubic, fourth, linWeyl_rescale h, r, smul_smul, mul_assoc, h, mul_one]

end

/-! ## Conformal variations

Unlike the weighted formulas, here we use ordinary second-order product jets.
-/

/-- First derivative of $φg$. -/
def prodOne (φ : R) (dφ : ι → R) (g : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (i : ι) : Matrix ι ι R :=
  φ • dg i + dφ i • g

/-- Second derivative of $φg$. -/
def prodTwo (φ : R) (dφ : ι → R) (ddφ g : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  φ • ddg i j + dφ i • dg j + dφ j • dg i + ddφ i j • g

variable {g : Matrix ι ι R} {dg : ι → Matrix ι ι R} {ddg : ι → ι → Matrix ι ι R}

lemma IsMetricJet.linRiemann_formula (hg : IsMetricJet g dg ddg)
    {h : Matrix ι ι R} {dh : ι → Matrix ι ι R} {ddh : ι → ι → Matrix ι ι R}
    (hh : IsSymmJet h dh ddh) (i j k l : ι) :
    let Γ := christ g⁻¹ dg
    let Θ := linChrist g⁻¹ dg h dh
    linRiemann g g⁻¹ dg ddg h dh ddh i j k l =
      half * (ddh k j i l - ddh k i j l - ddh l j i k + ddh l i j k) +
      ∑ a, ∑ b,
        (g a b * ((Γ a i l * Θ b j k + Θ a i l * Γ b j k) -
          (Γ a i k * Θ b j l + Θ a i k * Γ b j l)) +
        h a b * (Γ a i l * Γ b j k - Γ a i k * Γ b j l)) := by
  have e := (hg.duo hh).riemann_formula i j k l
  simp only [inv_duoM hg.isUnit_det, riemann_duo, christ_duo, half_duo, duoM_apply,
    duo_mul, duo_add, duo_sub, zero_mul, add_zero, sum_duo] at e
  exact congrArg TrivSqZeroExt.snd e

section

variable (φ : R) (dφ : ι → R) {ddφ : Matrix ι ι R}

local notation "w₁" => prodOne φ dφ g dg
local notation "w₂" => prodTwo φ dφ ddφ g dg ddg

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
lemma IsSymmJet.prod (hg : IsSymmJet g dg ddg) (hφ : ddφ.IsSymm) :
    IsSymmJet (φ • g) w₁ w₂ where
  isSymm := hg.isSymm.smul _
  d_symm i := ((hg.d_symm i).smul _).add (hg.isSymm.smul _)
  dd_symm i j := ((((hg.dd_symm i j).smul _).add ((hg.d_symm j).smul _)).add
      ((hg.d_symm i).smul _)).add (hg.isSymm.smul _)
  comm i j := by
    unfold prodTwo
    rw [hg.comm, hφ.apply i j, add_right_comm (φ • _)]

lemma IsMetric.linChrist_conformal (hg : IsMetric g) (i j k : ι) :
    linChrist g⁻¹ dg (φ • g) w₁ i j k =
      half * ((1 : Matrix ι ι R) i j * dφ k + (1 : Matrix ι ι R) i k * dφ j -
        g j k * (g⁻¹ *ᵥ dφ) i) := by
  rw [linChrist, linInv, raise_smul, hg.raise_self]
  simp only [Pi.add_apply, christ, prodOne, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
  tensor_ring over ℚ [hg.isSymm.apply, hg.inv_mul']

lemma IsMetric.boundary_conformal (hg : IsMetric g) (μ : R) :
    boundary μ g⁻¹ dg (φ • g) w₁ =
      (2 * μ * ((Fintype.card ι : R) - 1)) • (g⁻¹ *ᵥ dφ) := by
  funext i
  simp only [boundary, hg.linChrist_conformal, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Pi.smul_apply, ↓reduceIte, half]
  tensor_ring over ℚ [hg.isSymm.apply, hg.inv_isSymm.apply, hg.mul_inv']

namespace IsMetricJet

variable (hg : IsMetricJet g dg ddg) (hφ : ddφ.IsSymm)
include hg hφ

local notation "H" => hess (christ g⁻¹ dg) dφ ddφ
local notation "L" => pair g⁻¹ H

lemma linRiemann_conformal :
    linRiemann g g⁻¹ dg ddg (φ • g) w₁ w₂ =
      φ • riemann g g⁻¹ dg ddg - (half : R) • kul g H := by
  funext i j k l
  simp only [hg.linRiemann_formula (hg.toIsSymmJet.prod φ dφ hφ), hg.riemann_formula,
    hg.isMetric.linChrist_conformal, prodTwo, kul, hess, Matrix.of_apply, nablaCov,
    Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, half, hg.isMetric.eq_sum_christ hg.d_symm]
  tensor_ring over ℚ [hg.isSymm.apply, hg.isMetric.inv_isSymm.apply,
    hg.isMetric.mul_inv', christ_symm g⁻¹ hg.d_symm, hφ.apply]

variable (hd : Fintype.card ι = 4)
include hd

lemma linRicci_conformal :
    linRicci g⁻¹ dg ddg (φ • g) w₁ w₂ = -H - (half * L) • g := by
  ext j l
  calc
    _ = ∑ a, ∑ b, g⁻¹ a b *
        (linRiemann g g⁻¹ dg ddg (φ • g) w₁ w₂ a j b l - φ * riemann g g⁻¹ dg ddg a j b l) := by
      simp only [linRiemann, riemann, linRicci, contract, Matrix.of_apply, Matrix.smul_apply]
      tensor_ring over ℚ [hg.isSymm.apply, hg.isMetric.inv_isSymm.apply, hg.isMetric.mul_inv']
    _ = _ := by
      simp only [hg.linRiemann_conformal φ dφ hφ, Pi.sub_apply, Pi.smul_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, half]
      have r := hg.isMetric.contract_kul H
      simp only [hd, Nat.cast_ofNat] at r
      tensor_ring over ℚ [r]

lemma linScalar_conformal :
    linScalar g⁻¹ dg ddg (φ • g) w₁ w₂ =
      -3 * L - φ * scalar g⁻¹ dg ddg := by
  rw [linScalar, hg.linRicci_conformal φ dφ hφ hd, linInv, raise_smul, hg.isMetric.raise_self,
    pair_sub, pair_neg, pair_smul, hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat,
    neg_pair, smul_pair, scalar, half]
  tensor_ring over ℚ

lemma linSchouten_conformal :
    linSchouten g g⁻¹ dg ddg (φ • g) w₁ w₂ = (-half : R) • H := by
  ext
  simp only [linSchouten, hg.linRicci_conformal φ dφ hφ hd, hg.linScalar_conformal φ dφ hφ hd,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, half]
  tensor_ring over ℚ

lemma linWeyl_conformal :
    linWeyl g g⁻¹ dg ddg (φ • g) w₁ w₂ = φ • weyl g g⁻¹ dg ddg := by
  rw [linWeyl, weyl, hg.linRiemann_conformal φ dφ hφ, hg.linSchouten_conformal φ dφ hφ hd]
  funext i j k l
  simp only [kul, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply]
  tensor_ring over ℚ

lemma linEinstein_conformal (Λ : R) :
    linEinstein Λ g g⁻¹ dg ddg (φ • g) w₁ w₂ = -H + (L + Λ * φ) • g := by
  rw [linEinstein, hg.linRicci_conformal φ dφ hφ hd, hg.linScalar_conformal φ dφ hφ hd]
  ext
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, half]
  tensor_ring over ℚ

lemma linLagr_conformal (Λ μ : R) :
    linLagr Λ μ g⁻¹ dg ddg (φ • g) w₁ w₂ =
      6 * μ * L + φ * (lagr Λ μ g⁻¹ dg ddg + 4 * μ * Λ) := by
  simp only [linLagr, hg.linScalar_conformal φ dφ hφ hd, linVol, pair_smul,
    hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat, lagr, half]
  tensor_ring over ℚ

lemma linDensity_conformal (Λ μ : R) :
    linDensity Λ μ g g⁻¹ dg ddg (φ • g) w₁ w₂ =
      (2 * μ) • (-raise g⁻¹ H + (L + Λ * φ) • g⁻¹) := by
  rw [linDensity, hg.linEinstein_conformal φ dφ hφ hd, linRaise, density, linVol,
    linInv, raise_smul, hg.isMetric.raise_self, raise_add, raise_neg, raise_smul,
    hg.isMetric.raise_self, pair_smul, hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat]
  simp only [raise, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, half]
  tensor_ring! over ℚ

end IsMetricJet

end

/-! ### Trace and variation by the metric -/

lemma IsMetric.pair_density_self (hg : IsMetric g) (hd : Fintype.card ι = 4)
    (Λ μ : R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) :
    pair (density Λ μ g g⁻¹ dg ddg) g = lagr Λ μ g⁻¹ dg ddg + 4 * μ * Λ := by
  rw [pair_comm, density, pair_smul, hg.pair_raise_self, einstein, pair_add, pair_smul,
    hg.pair_inv_self, hd, Nat.cast_ofNat, lagr, scalar, half]
  tensor_ring over ℚ

section

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R]

lemma prodOne_one : prodOne 1 0 g dg = dg := by
  funext i
  rw [prodOne, Pi.zero_apply, one_smul, zero_smul, add_zero]

lemma prodTwo_one : prodTwo 1 0 0 g dg ddg = ddg := by
  funext i j
  simp only [prodTwo, Pi.zero_apply, Matrix.zero_apply, one_smul, zero_smul, add_zero]

end

omit [DecidableEq ι] [Algebra ℚ R] in
lemma hess_zero (Γ : ι → ι → ι → R) : hess Γ 0 0 = 0 := by
  ext
  simp only [hess, Matrix.of_apply, nablaCov, Matrix.zero_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_self]

lemma IsMetric.boundary_self (hg : IsMetric g) (μ : R) :
    boundary μ g⁻¹ dg g dg = 0 := by
  have e := hg.boundary_conformal (dg := dg) 1 0 μ
  rw [one_smul, prodOne_one, Matrix.mulVec_zero, smul_zero] at e
  exact e

namespace IsMetricJet

variable (hg : IsMetricJet g dg ddg) (hd : Fintype.card ι = 4)
include hg hd

lemma linRicci_self : linRicci g⁻¹ dg ddg g dg ddg = 0 := by
  have e := hg.linRicci_conformal 1 0 Matrix.isSymm_zero hd
  rw [one_smul, prodOne_one, prodTwo_one, hess_zero, neg_zero, pair_zero, mul_zero,
    zero_smul, sub_self] at e
  exact e

lemma linLagr_self (Λ μ : R) :
    linLagr Λ μ g⁻¹ dg ddg g dg ddg = lagr Λ μ g⁻¹ dg ddg + 4 * μ * Λ := by
  have e := hg.linLagr_conformal 1 0 Matrix.isSymm_zero hd Λ μ
  rw [one_smul, prodOne_one, prodTwo_one, hess_zero, pair_zero, mul_zero, one_mul, zero_add] at e
  exact e

lemma linDensity_self (Λ μ : R) :
    linDensity Λ μ g g⁻¹ dg ddg g dg ddg = (2 * μ * Λ) • g⁻¹ := by
  have e := hg.linDensity_conformal 1 0 Matrix.isSymm_zero hd Λ μ
  rw [one_smul, prodOne_one, prodTwo_one, hess_zero, raise_zero, neg_zero, zero_add,
    pair_zero, mul_one, zero_add, smul_smul] at e
  exact e

end IsMetricJet

end

/-! ## Conformal variation of fields -/

section
namespace Spot

open Filter Cal
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι] [Field F]
variable [Streets F] [Spots F F]
variable [Field E] [Algebra F E] [Spots F E] [Laws F E]
variable {x : ι → F} {g : (ι → F) → Matrix ι ι E} {φ : (ι → F) → E}

theorem dm_prod (hφ : nice φ x) (hg : niceM g x) :
    dm (fun y => φ y • g y) x = prodOne (φ x) (ds φ x) (g x) (dm g x) := by
  funext i
  rw [dm_smul hφ hg, add_comm]; rfl

theorem ddm_prod (hφ : nice φ x) (hg : niceM g x) :
    ddm (fun y => φ y • g y) x =
      prodTwo (φ x) (ds φ x) (dds φ x) (g x) (dm g x) (ddm g x) := by
  funext i j
  have e : (fun y => dm (fun y => φ y • g y) y j) =ᶠ[hood x]
      fun y => D j φ y • g y + φ y • dm g y j :=
    (hφ.eventually.and hg.eventually).mono fun _ h => dm_smul h.1 h.2 j
  rw [ddm, dm_congr (nice_dm (hg.smul hφ) j) e,
    dm_add (hg.smul (hφ.diff j)) ((nice_dm hg j).smul hφ), Pi.add_apply,
    dm_smul (hφ.diff j) hg, dm_smul hφ (nice_dm hg j)]
  unfold prodTwo dds ds ddm
  simp only [Matrix.of_apply, dv]
  ac_rfl

namespace IsMetricAt

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E]
variable (hg : IsMetricAt g x) (hφ : Cal.nice φ x)
include hg hφ

local notation "H" => hess g φ x
local notation "L" => pair (g x)⁻¹ H

theorem linChrist_conformal (i j k : ι) :
    linChrist g (fun y => φ y • g y) x i j k =
      half * ((1 : Matrix ι ι E) i j * ds φ x k + (1 : Matrix ι ι E) i k * ds φ x j -
        g x j k * ((g x)⁻¹ *ᵥ ds φ x) i) := by
  rw [linChrist, dm_prod hφ hg.nice]
  exact hg.jet.isMetric.linChrist_conformal (φ x) (ds φ x) i j k

theorem boundary_conformal (μ : (ι → F) → E) :
    boundary μ g (fun y => φ y • g y) x =
      (2 * μ x * ((Fintype.card ι : E) - 1)) • ((g x)⁻¹ *ᵥ ds φ x) := by
  rw [boundary, dm_prod hφ hg.nice]
  exact hg.jet.isMetric.boundary_conformal (φ x) (ds φ x) (μ x)

theorem linRiemann_conformal :
    linRiemann g (fun y => φ y • g y) x =
      φ x • riemann g x - (half : E) • kul (g x) H := by
  rw [linRiemann, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linRiemann_conformal (φ x) (ds φ x) (dds_isSymm hφ)

variable (hd : Fintype.card ι = 4) (Λ : E) (μ : (ι → F) → E)
include hd

theorem linRicci_conformal :
    linRicci g (fun y => φ y • g y) x = -H - (half * L) • g x := by
  rw [linRicci, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linRicci_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd

theorem linScalar_conformal :
    linScalar g (fun y => φ y • g y) x = -3 * L - φ x * scalar g x := by
  rw [linScalar, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linScalar_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd

theorem linSchouten_conformal :
    linSchouten g (fun y => φ y • g y) x = (-half : E) • H := by
  rw [linSchouten, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linSchouten_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd

theorem linWeyl_conformal :
    linWeyl g (fun y => φ y • g y) x = φ x • weyl g x := by
  rw [linWeyl, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linWeyl_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd

theorem linEinstein_conformal :
    linEinstein Λ g (fun y => φ y • g y) x = -H + (L + Λ * φ x) • g x := by
  rw [linEinstein, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linEinstein_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd Λ

theorem linLagr_conformal :
    linLagr Λ μ g (fun y => φ y • g y) x =
      6 * μ x * L + φ x * (lagr Λ μ g x + 4 * μ x * Λ) := by
  rw [linLagr, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linLagr_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd Λ (μ x)

theorem linDensity_conformal :
    linDensity Λ μ g (fun y => φ y • g y) x =
      (2 * μ x) • (-raise (g x)⁻¹ H + (L + Λ * φ x) • (g x)⁻¹) := by
  rw [linDensity, dm_prod hφ hg.nice, ddm_prod hφ hg.nice]
  exact hg.jet.linDensity_conformal (φ x) (ds φ x) (dds_isSymm hφ) hd Λ (μ x)

end IsMetricAt

end Spot
end

/-! ## Piola and covariance -/

section

open scoped Matrix

variable {ι R S : Type} [Fintype ι] [DecidableEq ι]
variable [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

omit [Algebra ℚ R] in
lemma mul_inv_delta {J : Matrix ι ι R} (hj : IsUnit J.det) (i j : ι) :
    ∑ a, J i a * J⁻¹ a j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, J.mul_nonsing_inv hj, Matrix.one_apply]

omit [Algebra ℚ R] in
lemma inv_mul_delta {J : Matrix ι ι R} (hj : IsUnit J.det) (i j : ι) :
    ∑ a, J⁻¹ i a * J a j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, J.nonsing_inv_mul hj, Matrix.one_apply]

namespace CoordD

section

variable (D : CoordD ι R) {J : Matrix ι ι R} (hj : IsUnit J.det)
include hj

theorem deriv_det' (i : ι) :
    D i J.det = J.det * (J⁻¹ * D.dm J i).trace :=
  EE.deriv_det (D i) hj

variable (hm : ∀ i j k, D.dm J i k j = D.dm J j k i)
include hm

/-- Piola identity. -/
theorem piola (k : ι) : ∑ i, D i (J.det * J⁻¹ i k) = 0 := by
  have h (i : ι) : D i (J⁻¹ i k) = linInv J⁻¹ (D.dm J i) i k := by
    rw [← D.dm_inv hj i]; rfl
  simp only [Derivation.leibniz, D.deriv_det' hj, h, Matrix.trace, Matrix.diag_apply,
    linInv, raise, Matrix.neg_apply, Matrix.mul_apply]
  tensor_ring over ℚ [hm]

/-- Piola product with an arbitrary vector. -/
theorem piola_div (X : ι → R) :
    D.div (J.det • (J⁻¹ *ᵥ X)) =
      J.det * ∑ i, ∑ a, J⁻¹ i a * D i (X a) := by
  simp only [div, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ← mul_assoc, map_sum]
  simp only [Derivation.leibniz _ (J.det * _)]
  -- reduction on a single factor sum
  tensor_ring over ℚ [D.piola hj hm]

end

/-- Trace of the connection gives the volume transport law. -/
theorem linVol_eq (D : CoordD ι R) {g : Matrix ι ι R} (hg : IsMetric g) (μ : R) (i : ι) :
    linVol μ g⁻¹ (D.dm g i) = μ * ∑ a, D.christ g a i a := by
  rw [linVol, christ, christ_trace hg.inv_isSymm, ← mul_assoc, mul_comm half μ]

namespace Jac

variable {D : CoordD ι R} {D' : CoordD ι S} {φ : R →+* S} {J : Matrix ι ι S}
  (hJ : D.Jac D' φ J)
include hJ

/-- Divergence of a vector density. -/
theorem div_pull (X : ι → R) :
    D'.div (J.det • (J⁻¹ *ᵥ (fun i => φ (X i)))) =
      J.det * φ (D.div X) := by
  rw [D'.piola_div hJ.isUnit_det hJ.mixed]
  simp only [hJ.chain, div, map_sum]
  tensor_ring over ℚ [mul_inv_delta hJ.isUnit_det]

/-! Deductions from Christoffel covariance. -/

variable {g : Matrix ι ι R} {q : Matrix ι ι S}
  (ec : ∀ i j k, ∑ a, J i a * D'.christ q a j k =
    (∑ b, ∑ c, J b j * J c k * φ (D.christ g i b c)) + D'.dm J j i k)
include ec

omit hJ in
private lemma dJac (i j k : ι) : D'.dm J j i k =
    (∑ a, J i a * D'.christ q a j k) -
    ∑ b, ∑ c, J b j * J c k * φ (D.christ g i b c) := by
  rw [ec, add_sub_cancel_left]

theorem isVolume_of_christ (hg : IsMetric g) (hq : IsMetric q)
    {μ : R} (hμ : D.IsVolume g μ) :
    D'.IsVolume q (J.det * φ μ) := by
  intro i
  rw [Derivation.leibniz, D'.deriv_det' hJ.isUnit_det, hJ.chain, D'.linVol_eq hq]
  simp only [hμ _, D.linVol_eq hg, map_mul, map_sum, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, dJac ec]
  tensor_ring over ℚ [mul_inv_delta hJ.isUnit_det, inv_mul_delta hJ.isUnit_det]

theorem divDen_push_of_christ (t : Matrix ι ι R) {u : Matrix ι ι S}
    (eu : J * u * Jᵀ = J.det • t.map φ) :
    J *ᵥ D'.divDen q u = J.det • (fun i => φ (D.divDen g t i)) := by
  -- Each column of u Jᵀ is a pulled back vector density.
  funext i
  have em : u * Jᵀ = J.det • (J⁻¹ * t.map φ) := by
    rw [← Matrix.mul_smul, ← eu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      J.nonsing_inv_mul hJ.isUnit_det, Matrix.one_mul]

  have e : D'.div (fun a => (u * Jᵀ) a i) = J.det * φ (D.div (fun a => t a i)) := by
    rw [em]
    exact hJ.div_pull (fun a => t a i)
  have m (a b : ι) : ∑ c, ∑ d, J a c * J b d * u c d = J.det * φ (t a b) := by
    calc
      _ = (J * u * Jᵀ) a b := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        tensor_ring over ℚ
      _ = _ := by rw [eu]; rfl
  have d (i j k : ι) : D' j (J i k) = D'.dm J j i k := rfl
  calc
    _ = D'.div (fun a => (u * Jᵀ) a i) +
        J.det * φ (∑ a, ∑ b, D.christ g i a b * t a b) := by
      simp only [divDen, EE.divDen, dm_apply, div, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, map_mul, map_sum, Derivation.leibniz]
      simp only [d, dJac ec]
      tensor_ring over ℚ [m]
    _ = _ := by rw [e, ← mul_add, ← map_add]; rfl

theorem divDen_pull_of_christ (t : Matrix ι ι R) :
    J *ᵥ D'.divDen q (J.det • (J⁻¹ * t.map φ * (J⁻¹)ᵀ)) =
      J.det • (fun i => φ (D.divDen g t i)) := by
  apply hJ.divDen_push_of_christ ec
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (J⁻¹)ᵀ, ← Matrix.transpose_mul, J.mul_nonsing_inv hJ.isUnit_det,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Jac
end CoordD

/-! ## Chart version -/

namespace Spot

open Cal Fiber

variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F] [Laws F F]
variable [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
variable {x : ι → F} {f : (ι → F) → ι → F}

namespace IsChartAt

variable (hf : IsChartAt f x)
include hf

variable (E) in
theorem piola (k : ι) :
    ∑ i, D i (fun y => (jac E f y).det * (jac E f y)⁻¹ i k) x = 0 := by
  have j := hf.germJac (E := E)
  exact (Rep.sum (fun i => (hf.frame.rep.det.mul (hf.frame.inv i k)).deriv i)).eq Rep.zero
    ((coord x).piola j.isUnit_det j.mixed k)

variable {X : (ι → F) → ι → E}

theorem piola_div (hX : niceV X x) :
    div (fun y => (jac E f y).det • ((jac E f y)⁻¹ *ᵥ X y)) x =
      (jac E f x).det * ∑ i, ∑ a, (jac E f x)⁻¹ i a * dv X x i a := by
  have j := hf.germJac (E := E)
  have r := repV hX
  exact (((hf.frame.inv.mulVec r).smul hf.frame.rep.det).div).eq
    (hf.frame.rep.det.mul (Rep.sum fun i => Rep.sum fun a =>
      (hf.frame.inv i a).mul ((r a).deriv i)))
    ((coord x).piola_div j.isUnit_det j.mixed _)

theorem div_pull (hX : niceV X (f x)) :
    div (fun y => (jac E f y).det • ((jac E f y)⁻¹ *ᵥ X (f y))) x =
      (jac E f x).det * div X (f x) := by
  have r := repV hX
  exact (((hf.frame.inv.mulVec (r.comp hf.nice)).smul hf.frame.rep.det).div).eq
    (hf.frame.rep.det.mul (r.div.comp hf.nice))
    (hf.germJac.div_pull _)

end IsChartAt
end Spot
end

/-! ## An infinitesimal coordinate Ward formula

Helpful when estimating the stress contribution of an opposite-wave pair. We
vary by a constant matrix acting on indices. The Lagrangian changes by the
weight (trace) under simultaneous action on *all* indices, by covariance;
thus the error when varying the metric field is itself a variation involving
only the action on derivative indices. This is useful since for example when
a direction is transverse to the phase, an error with at least one derivative
in that direction has better size.
-/

open scoped Matrix

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

def onIndices (M g : Matrix ι ι R) : Matrix ι ι R :=
  Mᵀ * g + g * M

def onFirst (M : Matrix ι ι R) (dg : ι → Matrix ι ι R) (i : ι) : Matrix ι ι R :=
  ∑ a, M a i • dg a

def onSecond (M : Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (i j : ι) : Matrix ι ι R :=
  (∑ a, M a i • ddg a j) + (∑ a, M a j • ddg i a)

/-- Lagrangian correction consisting of the action on derivative indices only. -/
def onDerivatives (Λ μ : R) (u : Matrix ι ι R)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) (M : Matrix ι ι R) : R :=
  linLagr Λ μ u dg ddg 0 (onFirst M dg) (onSecond M ddg)

section

omit [DecidableEq ι] [Algebra ℚ R] in
lemma onIndices_isSymm (M : Matrix ι ι R) {g : Matrix ι ι R} (hg : g.IsSymm) :
    (onIndices M g).IsSymm := by
  simp only [Matrix.IsSymm, onIndices, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg.eq]
  exact add_comm _ _

omit [DecidableEq ι] in
lemma pair_onIndices (M : Matrix ι ι R) {g t : Matrix ι ι R} (hg : g.IsSymm) (ht : t.IsSymm) :
    pair t (onIndices M g) = 2 * (t * g * M).trace := by
  simp only [pair, onIndices, Matrix.add_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring over ℚ [hg.apply, ht.apply]

lemma IsMetric.linVol_onIndices {g : Matrix ι ι R} (hg : IsMetric g) (M : Matrix ι ι R) (μ : R) :
    linVol μ g⁻¹ (onIndices M g) = M.trace * μ := by
  rw [linVol, pair_onIndices _ hg.isSymm hg.inv_isSymm, hg.inv_mul, Matrix.one_mul, half]
  tensor_ring over ℚ

end

section

omit [Algebra ℚ R]

omit [Fintype ι] [DecidableEq ι] in
lemma sum_duoM {σ : Type} (s : Finset σ) (a b : σ → Matrix ι ι R) :
    ∑ i ∈ s, duoM (a i) (b i) = duoM (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  ext i j : 1
  simp only [Matrix.sum_apply, duoM_apply, sum_duo]

variable (M : Matrix ι ι R)

private lemma pull_duo_one' (g h : Matrix ι ι R) :
    (duoM 1 M)ᵀ * duoM g h * duoM 1 M = duoM g (onIndices M g + h) := by
  simp only [duoM_transpose, Matrix.transpose_one, duoM_mul, Matrix.one_mul, Matrix.mul_one,
    onIndices]
  congr 1
  ac_rfl

lemma pull_duo_one (g : Matrix ι ι R) :
    pull (duoM 1 M) (duoM g 0) = duoM g (onIndices M g) := by
  rw [pull, pull_duo_one', add_zero]

private lemma duo_push (i : ι) (f t : ι → Matrix ι ι R) :
    ∑ a, duoM 1 M a i • duoM (f a) (t a) =
      duoM (f i) (t i + ∑ a, M a i • f a) := by
  simp only [duoM_apply, duoM_smul, sum_duoM, Finset.sum_add_distrib,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

variable (g : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)

lemma pullD_duo_one :
    pullD (duoM 1 M) 0 (duoM g 0) (fun i => duoM (dg i) 0) =
      fun i => duoM (dg i) (onIndices M (dg i) + onFirst M dg i) := by
  funext i
  simp only [pullD, Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, add_zero, duo_push, pull_duo_one', onFirst]

lemma pullDD_duo_one :
    pullDD (duoM 1 M) 0 0 (duoM g 0) (fun i => duoM (dg i) 0) (fun i j => duoM (ddg i j) 0) =
      fun i j => duoM (ddg i j) (onIndices M (ddg i j) + onSecond M ddg i j) := by
  funext i j
  have z (A : Matrix ι ι (DualNumber R)) : (0 : DualNumber R) • A = 0 := by
    funext i j
    exact zero_mul (A i j)
  simp only [pullDD, Pi.zero_apply, Matrix.zero_apply, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, z, zero_add, add_zero, duo_push, pull_duo_one', onSecond]

end

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ R] in
lemma IsSymmJet.zero : IsSymmJet (0 : Matrix ι ι R) 0 0 :=
  ⟨Matrix.isSymm_zero, fun _ => Matrix.isSymm_zero, fun _ _ => Matrix.isSymm_zero, fun _ _ => rfl⟩

lemma IsMetricJet.linLagr_onIndices [Theory]
    {g : Matrix ι ι R} {dg ddg} (hg : IsMetricJet g dg ddg) (Λ μ : R) (M : Matrix ι ι R) :
    linLagr Λ μ g⁻¹ dg ddg (onIndices M g) (fun i => onIndices M (dg i))
      (fun i j => onIndices M (ddg i j)) +
      onDerivatives Λ μ g⁻¹ dg ddg M =
        M.trace * lagr Λ μ g⁻¹ dg ddg := by
  rw [onDerivatives, ← (linLagr_linear ..).add, add_zero]
  have hj : IsJacJet (duoM 1 M) 0 0 :=
    ⟨isUnit_det_duoM (by rw [Matrix.det_one]; exact isUnit_one) M,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

  have hg' : IsMetricJet (duoM g 0) (fun i => duoM (dg i) 0)
      (fun i j => duoM (ddg i j) 0) := hg.duo .zero
  have h := (hj.pullFacts hg').lagr_pull (EE.duo Λ 0)
    (EE.duo μ (linVol μ g⁻¹ 0)) (EE.duo 1 M.trace)
  have v : EE.duo 1 M.trace * EE.duo μ (linVol μ g⁻¹ 0) =
      EE.duo μ (linVol μ g⁻¹ (onIndices M g)) := by
    rw [duo_mul, one_mul, (linVol_linear ..).map_zero, mul_zero, zero_add,
      hg.isMetric.linVol_onIndices]
  have e : linLagr Λ μ g⁻¹ dg ddg 0 (fun _ => 0) (fun _ _ => 0) = 0 := (linLagr_linear ..).zero
  rw [v, pull_duo_one, pullD_duo_one, pullDD_duo_one, inv_duoM hg.isUnit_det,
    inv_duoM hg.isUnit_det, lagr_duo, lagr_duo, e, duo_mul,
    mul_zero, zero_add] at h
  exact congrArg TrivSqZeroExt.snd h

namespace CoordD

variable (D : CoordD ι R)

omit [DecidableEq ι] in
lemma dm_onIndices {M : Matrix ι ι R} (hM : ∀ i j, D.IsConst (M i j)) (g : Matrix ι ι R) :
    D.dm (onIndices M g) = fun i => onIndices M (D.dm g i) := by
  ext
  simp only [onIndices, dm_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_add, map_sum, Derivation.leibniz, hM _ _ _]
  tensor_ring over ℚ

omit [DecidableEq ι] in
lemma ddm_onIndices {M : Matrix ι ι R} (hM : ∀ i j, D.IsConst (M i j)) (g : Matrix ι ι R) :
    D.ddm (onIndices M g) = fun i j => onIndices M (D.ddm g i j) := by
  funext i j
  rw [ddm, D.dm_onIndices hM, D.dm_onIndices hM]
  rfl

/-- Stress identity from constant-matrix variations. -/
theorem trace_stress [Theory] {g : Matrix ι ι R} (hg : IsMetric g) (Λ : R)
    {μ : R} (hμ : D.IsVolume g μ) {M : Matrix ι ι R} (hM : ∀ i j, D.IsConst (M i j)) :
    2 * (D.density Λ μ g * g * M).trace =
      M.trace * D.lagr Λ μ g - D.div (D.boundary μ g (onIndices M g)) -
      onDerivatives Λ μ g⁻¹ (D.dm g) (D.ddm g) M := by
  have s : (D.density Λ μ g).IsSymm := (D.isMetricJet hg).density_isSymm hg.inv_isSymm Λ μ
  rw [sub_right_comm, eq_sub_iff_add_eq, ← pair_onIndices M hg.isSymm s,
    ← (D.facts hg).first_variation Λ hμ (onIndices_isSymm M hg.isSymm),
    eq_sub_iff_add_eq, linLagr, D.dm_onIndices hM, D.ddm_onIndices hM]
  exact (D.isMetricJet hg).linLagr_onIndices Λ μ M

end CoordD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
