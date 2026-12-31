module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

/-!
# Curvature theory

This file finishes the proof of `Theory`; see the end for the assembly instance.
Conformal formulas have already been done in `More`. Here:

* Nonlinear covariance on pointwise jets; use the lowered curvature formula
  (second derivatives plus a quadratic in the Christoffel symbols).
* Linearized covariance, using dual numbers.
* Specialize these results to Jacobians relating systems of derivations.
* In particular get Lie derivative identities; compute the boundary term too.
* Differential Bianchi identities and divergence formulas.
* Action variation via the Palatini identity (cf. F Sec. A2–3).
* Commutators and wave form of the linearized curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section
open scoped PlainSimp TensorRing.Gen

section

open scoped Matrix

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
  {J g q h k : Matrix ι ι R} {dJ dg dq dh dk : ι → Matrix ι ι R}
  {ddJ ddg ddq ddh ddk : ι → ι → Matrix ι ι R}

/-! ## Covariance -/

omit [Algebra ℚ R] in
lemma IsJacJet.comm_apply (hJ : IsJacJet J dJ ddJ) (i j k l : ι) :
    ddJ i j k l = ddJ j i k l := by rw [hJ.comm]

lemma IsSymmJet.pullJet (hg : IsSymmJet g dg ddg) (hJ : IsJacJet J dJ ddJ) :
    IsSymmJet (pull J g) (pullD J dJ g dg) (pullDD J dJ ddJ g dg ddg) := by
  constructor
  · rw [Matrix.IsSymm, pull, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hg.isSymm.eq, Matrix.mul_assoc]
  · intro i
    ext j k
    plain simp only [Matrix.transpose_apply, pullD, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    tensor_ring over ℚ [hg.isSymm.apply, fun i => (hg.d_symm i).apply]
  · intro i j
    ext k l
    plain simp only [Matrix.transpose_apply, pullDD, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    tensor_ring over ℚ [hg.isSymm.apply, fun i => (hg.d_symm i).apply,
      fun i j => (hg.dd_symm i j).apply]
  · intro i j
    ext k l
    plain simp only [pullDD, Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    tensor_ring over ℚ [hg.comm_apply, hJ.comm_apply, hJ.mixed]

structure Cov (J : Matrix ι ι R) (dJ : ι → Matrix ι ι R) (ddJ : ι → ι → Matrix ι ι R)
    (g : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (q : Matrix ι ι R) (dq : ι → Matrix ι ι R) (ddq : ι → ι → Matrix ι ι R) : Prop where
  jac : IsJacJet J dJ ddJ
  source : IsMetricJet g dg ddg
  val : q = pull J g
  d : dq = pullD J dJ g dg
  dd : ddq = pullDD J dJ ddJ g dg ddg

namespace Cov

variable (C : Cov J dJ ddJ g dg ddg q dq ddq)
include C

lemma target : IsMetricJet q dq ddq := by
  rw [C.val, C.d, C.dd]
  refine ⟨C.source.toIsSymmJet.pullJet C.jac, ?_⟩
  rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact (C.jac.isUnit_det.mul C.source.isUnit_det).mul C.jac.isUnit_det

omit [Algebra ℚ R] in
lemma inv_pull : J * q⁻¹ * Jᵀ = g⁻¹ := by
  rw [C.val, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have h : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact C.jac.isUnit_det
  rw [← mul_assoc J, J.mul_nonsing_inv C.jac.isUnit_det, one_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ h, mul_one]

omit [Algebra ℚ R] in
lemma inv_pull' (i j : ι) :
    ∑ a, ∑ b, J i a * q⁻¹ a b * J j b = g⁻¹ i j := by
  rw [Finset.sum_comm, ← C.inv_pull]
  plain simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

lemma christLow_pull (i j k : ι) :
    christLow dq i j k =
      ∑ a, J a i * ((∑ b, ∑ c, J b j * J c k * christLow dg a b c) +
        ∑ b, g a b * dJ j b k) := by
  plain simp only [C.d, pullD, christLow, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, half]
  tensor_ring over ℚ [C.source.isSymm.apply, C.jac.mixed]

lemma christ_pull (i j k : ι) :
    ∑ a, J i a * christ q⁻¹ dq a j k =
      (∑ b, ∑ c, J b j * J c k * christ g⁻¹ dg i b c) + dJ j i k := by
  plain simp only [christ_eq, C.christLow_pull]
  tensor_ring over ℚ [C.inv_pull', C.source.isMetric.inv_mul']

lemma riemann_pull : riemann q q⁻¹ dq ddq = pullFour J (riemann g g⁻¹ dg ddg) := by
  funext i j k l
  -- Expand second-derivative terms; third derivatives of the chart cancel.
  -- Write dg via the connection; remaining extra terms cancel with the quadratic.
  have hq (a b : ι) : q a b = pull J g a b := by rw [C.val]
  rw [C.target.riemann_formula]
  plain simp only [pullFour, C.source.riemann_formula, C.dd, hq,
    pullDD, pull, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, C.source.isMetric.eq_sum_christ C.source.d_symm, half]
  tensor_ring over ℚ [C.christ_pull, C.jac.mixed, C.jac.comm_apply, C.jac.dd_mixed,
    C.source.isSymm.apply, christ_symm g⁻¹ C.source.d_symm]

lemma ricci_pull : ricci q⁻¹ dq ddq = pull J (ricci g⁻¹ dg ddg) := by
  ext i j
  plain simp only [pull, Matrix.mul_apply, Matrix.transpose_apply,
    ← C.target.isMetric.contract_riemann, ← C.source.isMetric.contract_riemann,
    C.riemann_pull, pullFour]
  tensor_ring over ℚ [C.inv_pull']

lemma trace_pull (A : Matrix ι ι R) : pair q⁻¹ (pull J A) = pair g⁻¹ A := by
  plain simp only [pull, Matrix.mul_apply, Matrix.transpose_apply, pair]
  tensor_ring over ℚ [C.inv_pull']

lemma scalar_pull : scalar q⁻¹ dq ddq = scalar g⁻¹ dg ddg := by
  rw [scalar, scalar, C.ricci_pull, C.trace_pull]

lemma schouten_pull : schouten q q⁻¹ dq ddq = pull J (schouten g g⁻¹ dg ddg) := by
  rw [schouten, schouten, C.ricci_pull, C.scalar_pull, C.val]
  plain simp only [pull, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma weyl_pull : weyl q q⁻¹ dq ddq = pullFour J (weyl g g⁻¹ dg ddg) := by
  rw [weyl, weyl, C.riemann_pull, C.schouten_pull, C.val, kul_pull]
  funext i j k l
  plain simp only [pullFour, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma einstein_pull (Λ : R) : einstein Λ q q⁻¹ dq ddq = pull J (einstein Λ g g⁻¹ dg ddg) := by
  rw [einstein, einstein, C.ricci_pull, C.scalar_pull, C.val]
  plain simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma density_pull (Λ μ r : R) :
    J * density Λ (r * μ) q q⁻¹ dq ddq * Jᵀ = r • density Λ μ g g⁻¹ dg ddg := by
  rw [density, density, C.einstein_pull, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_left_comm 2 r μ, raise, pull, raise]
  congr 1
  generalize einstein Λ g g⁻¹ dg ddg = A
  rw [← C.inv_pull]
  plain simp only [mul_assoc]

lemma lagr_pull (Λ μ r : R) :
    lagr Λ (r * μ) q⁻¹ dq ddq = r * lagr Λ μ g⁻¹ dg ddg := by
  rw [lagr, lagr, C.scalar_pull, mul_left_comm (-2) r μ, mul_assoc]

end Cov

/-! ## Linearized covariance -/

section
omit [Algebra ℚ R]

lemma IsJacJet.dual (hJ : IsJacJet J dJ ddJ) :
    IsJacJet (duoM J 0) (fun i => duoM (dJ i) 0) (fun i j => duoM (ddJ i j) 0) := by
  refine ⟨isUnit_det_duoM hJ.isUnit_det 0, ?_, ?_, ?_⟩
  · intro i j k
    rw [duoM_apply, duoM_apply, hJ.mixed]; rfl
  · intro a i j k
    rw [duoM_apply, duoM_apply, hJ.dd_mixed]; rfl
  · intro i j
    rw [hJ.comm]

omit [DecidableEq ι]

lemma pull_duo (A B : Matrix ι ι R) :
    pull (duoM J 0) (duoM A B) = duoM (pull J A) (pull J B) := by
  plain simp only [pull, duoM_mul, duoM_transpose, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero]

lemma pullFour_duo (A B : ι → ι → ι → ι → R) :
    pullFour (duoM J 0) (fun a b c d => duo (A a b c d) (B a b c d)) =
      fun a b c d => duo (pullFour J A a b c d) (pullFour J B a b c d) := by
  funext i j k l
  plain simp only [pullFour, duoM_apply, duo_mul, sum_duo, Matrix.zero_apply, zero_mul,
    mul_zero, add_zero]

end

namespace Cov

variable (C : Cov J dJ ddJ g dg ddg q dq ddq)
include C

omit [Algebra ℚ R] in
lemma dual (hh : IsSymmJet h dh ddh)
    (hk : k = pull J h) (hd : dk = pullD J dJ h dh) (hdd : ddk = pullDD J dJ ddJ h dh ddh) :
    Cov (duoM J 0) (fun i => duoM (dJ i) 0) (fun i j => duoM (ddJ i j) 0)
      (duoM g h) (fun i => duoM (dg i) (dh i)) (fun i j => duoM (ddg i j) (ddh i j))
      (duoM q k) (fun i => duoM (dq i) (dk i)) (fun i j => duoM (ddq i j) (ddk i j)) := by
  refine ⟨C.jac.dual, C.source.duo hh, ?_, ?_, ?_⟩
  · rw [C.val, hk, pull_duo]
  · rw [C.d, hd]
    funext i
    plain simp only [pullD, duoM_add, duoM_mul, duoM_transpose, duoM_apply, duoM_smul, sum_duoM,
      Matrix.zero_apply, Matrix.transpose_zero, zero_smul, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero]
  · rw [C.dd, hdd]
    funext i j
    plain simp only [pullDD, duoM_add, duoM_mul, duoM_transpose, duoM_apply, duoM_smul, sum_duoM,
      Matrix.zero_apply, Matrix.transpose_zero, zero_smul, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero]

lemma boundary_pull
    (e : ∀ i j l, ∑ a, J i a * linChrist q⁻¹ dq k dk a j l =
      ∑ b, ∑ c, J b j * J c l * linChrist g⁻¹ dg h dh i b c) (μ r : R) :
    J *ᵥ boundary (r * μ) q⁻¹ dq k dk = r • boundary μ g⁻¹ dg h dh := by
  have m (i j l : ι) :
      linChrist q⁻¹ dq k dk i j l =
        ∑ a, J⁻¹ i a * ∑ b, ∑ c, J b j * J c l * linChrist g⁻¹ dg h dh a b c := by
    plain simp only [← e]
    tensor_ring over ℚ [inv_mul_delta C.jac.isUnit_det]
  funext i
  plain simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, boundary, m]
  tensor_ring over ℚ [mul_inv_delta C.jac.isUnit_det, C.inv_pull']

end Cov

omit [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R] in
lemma duoM_inj_snd {A B A' B' : Matrix ι ι R} (e : duoM A B = duoM A' B') : B = B' :=
  Matrix.ext fun i j => congrArg (fun m => (m i j).snd) e

namespace Cov

variable (C : Cov J dJ ddJ g dg ddg q dq ddq)
include C

lemma var (hh : IsSymmJet h dh ddh)
    (hk : k = pull J h) (hd : dk = pullD J dJ h dh) (hdd : ddk = pullDD J dJ ddJ h dh ddh) :
    PullVarFacts J g dg ddg q dq ddq h dh ddh k dk ddk := by
  have P := C.dual hh hk hd hdd
  have iq := inv_duoM C.target.isUnit_det k
  have ig := inv_duoM C.source.isUnit_det h
  have v (μ r : R) : duo r 0 * duo μ (linVol μ g⁻¹ h) =
      duo (r * μ) (linVol (r * μ) q⁻¹ k) := by
    rw [duo_mul, zero_mul, add_zero, hk, linVol, linVol, C.trace_pull, mul_left_comm half r,
      mul_assoc r]
  have c (i j l : ι) : ∑ a, J i a * linChrist q⁻¹ dq k dk a j l =
      ∑ b, ∑ c, J b j * J c l * linChrist g⁻¹ dg h dh i b c := by
    have e := P.christ_pull i j l
    plain simp only [iq, ig, christ_duo, duoM_apply, Matrix.zero_apply, duo_mul, sum_duo,
      duo_add, zero_mul, mul_zero, add_zero] at e
    exact congrArg TrivSqZeroExt.snd e
  constructor
  · rw [hk, hd, hdd]
    exact hh.pullJet C.jac
  · exact c
  · have e := P.riemann_pull
    rw [iq, ig, riemann_duo, riemann_duo, pullFour_duo] at e
    funext a b c d
    exact congrArg (fun f => (f a b c d).snd) e
  · have e := P.ricci_pull
    rw [iq, ig, ricci_duo, ricci_duo, pull_duo] at e
    exact duoM_inj_snd e
  · have e := P.scalar_pull
    rw [iq, ig, scalar_duo, scalar_duo] at e
    exact congrArg TrivSqZeroExt.snd e
  · have e := P.weyl_pull
    rw [iq, ig, weyl_duo, weyl_duo, pullFour_duo] at e
    funext a b c d
    exact congrArg (fun f => (f a b c d).snd) e
  · intro Λ
    have e := P.einstein_pull (duo Λ 0)
    rw [iq, ig, einstein_duo, einstein_duo, pull_duo] at e
    exact duoM_inj_snd e
  · intro Λ μ r
    have e := P.density_pull (duo Λ 0) (duo μ (linVol μ g⁻¹ h)) (duo r 0)
    plain simp only [iq, ig, v, density_duo, duoM_mul, duoM_transpose, duoM_smul, zero_smul,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e
    exact duoM_inj_snd e
  · intro Λ μ r
    have e := P.lagr_pull (duo Λ 0) (duo μ (linVol μ g⁻¹ h)) (duo r 0)
    rw [iq, ig, v, lagr_duo, lagr_duo, duo_mul, zero_mul, add_zero] at e
    exact congrArg TrivSqZeroExt.snd e
  · exact C.boundary_pull c

theorem facts : PullFacts J dJ ddJ g dg ddg q dq ddq :=
  ⟨C.target, C.inv_pull, C.christ_pull, C.riemann_pull, C.ricci_pull, C.scalar_pull,
    C.weyl_pull, C.einstein_pull, C.density_pull, C.lagr_pull,
    fun hh => C.var hh rfl rfl rfl⟩

end Cov

theorem pullFactsProof (hJ : IsJacJet J dJ ddJ) (hg : IsMetricJet g dg ddg) :
    PullFacts J dJ ddJ g dg ddg (pull J g) (pullD J dJ g dg) (pullDD J dJ ddJ g dg ddg) :=
  Cov.facts ⟨hJ, hg, rfl, rfl, rfl⟩

/-! ## Specialization to Jacobians -/

variable {S : Type} [CommRing S]

omit [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] [Algebra ℚ R] in
lemma IsSymmJet.map (hg : IsSymmJet g dg ddg) (φ : R → S) :
    IsSymmJet (g.map φ) (fun i => (dg i).map φ) (fun i j => (ddg i j).map φ) :=
  ⟨hg.isSymm.map _, fun i => (hg.d_symm i).map _, fun i j => (hg.dd_symm i j).map _,
    fun i j => congrArg (·.map φ) (hg.comm i j)⟩

omit [Algebra ℚ R] in
lemma IsMetricJet.map (hg : IsMetricJet g dg ddg) (φ : R →+* S) :
    IsMetricJet (g.map φ) (fun i => (dg i).map φ) (fun i j => (ddg i j).map φ) :=
  ⟨hg.toIsSymmJet.map _, (hg.isMetric.map φ).isUnit_det⟩

namespace CoordD.Jac

variable [Algebra ℚ S] {D : CoordD ι R} {D' : CoordD ι S} {φ : R →+* S} {J : Matrix ι ι S}
  (hJ : D.Jac D' φ J)
include hJ

lemma dm_pull (g : Matrix ι ι R) :
    D'.dm (pull J (g.map φ)) =
      pullD J (D'.dm J) (g.map φ) (fun i => (D.dm g i).map φ) := by
  ext i j k
  plain simp only [pull, pullD, dm_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, map_sum,
    Derivation.leibniz, hJ.chain]
  tensor_ring over ℚ

lemma ddm_pull (g : Matrix ι ι R) :
    D'.ddm (pull J (g.map φ)) =
      pullDD J (D'.dm J) (D'.ddm J) (g.map φ)
        (fun i => (D.dm g i).map φ) (fun i j => (D.ddm g i j).map φ) := by
  ext i j k l
  plain simp only [pull, pullDD, ddm_apply, dm_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    map_sum, Derivation.leibniz, hJ.chain, map_add, smul_eq_mul]
  tensor_ring over ℚ

lemma cov (hg : IsMetric g) :
    Cov J (D'.dm J) (D'.ddm J) (g.map φ)
      (fun i => (D.dm g i).map φ) (fun i j => (D.ddm g i j).map φ)
      (pull J (g.map φ)) (D'.dm (pull J (g.map φ))) (D'.ddm (pull J (g.map φ))) :=
  ⟨hJ.isJacJet, (D.isMetricJet hg).map φ, rfl, hJ.dm_pull g, hJ.ddm_pull g⟩

lemma jacVar (hg : IsMetric g) (hh : h.IsSymm) :
    JacVarFacts D D' φ J g (pull J (g.map φ)) h (pull J (h.map φ)) := by
  have c := (hJ.cov hg).var ((D.isSymmJet hh).map φ) rfl (hJ.dm_pull h) (hJ.ddm_pull h)
  have im := inv_map φ hg.isUnit_det
  constructor
  · exact c.isSymmJet.isSymm
  · intro i j l
    plain simp only [linChrist, map_linChrist, ← im]
    exact c.linChrist_pull i j l
  · plain simp only [linRiemann, map_linRiemann, ← im]
    exact c.linRiemann_pull
  · plain simp only [linRicci, map_linRicci, ← im]
    exact c.linRicci_pull
  · plain simp only [linScalar, map_linScalar, ← im]
    exact c.linScalar_pull
  · plain simp only [linWeyl, map_linWeyl, ← im]
    exact c.linWeyl_pull
  · intro Λ
    plain simp only [linEinstein, map_linEinstein, ← im]
    exact c.linEinstein_pull (φ Λ)
  · intro Λ μ r
    plain simp only [linDensity, map_linDensity, ← im]
    exact c.linDensity_pull (φ Λ) (φ μ) r
  · intro Λ μ r
    plain simp only [linLagr, map_linLagr, ← im]
    exact c.linLagr_pull (φ Λ) (φ μ) r
  · intro μ r
    plain simp only [boundary, map_boundary, ← im]
    exact c.boundary_pull (φ μ) r

theorem jacFactsProof (hg : IsMetric g) :
    JacFacts D D' φ J g (pull J (g.map φ)) := by
  have c := hJ.cov hg
  have im := inv_map φ hg.isUnit_det
  have m := c.target.isMetric
  have ec (i j k : ι) : ∑ a, J i a * D'.christ (pull J (g.map φ)) a j k =
      (∑ b, ∑ c, J b j * J c k * φ (D.christ g i b c)) + D'.dm J j i k := by
    plain simp only [christ, map_christ, ← im]
    exact c.christ_pull i j k
  constructor
  · exact m
  · exact c.inv_pull.trans im
  · exact c.d
  · exact c.dd
  · exact ec
  · plain simp only [riemann, map_riemann, ← im]
    exact c.riemann_pull
  · plain simp only [ricci, map_ricci, ← im]
    exact c.ricci_pull
  · plain simp only [scalar, map_scalar, ← im]
    exact c.scalar_pull
  · plain simp only [weyl, map_weyl, ← im]
    exact c.weyl_pull
  · intro Λ
    plain simp only [einstein, map_einstein, ← im]
    exact c.einstein_pull (φ Λ)
  · intro Λ μ r
    plain simp only [density, map_density, ← im]
    exact c.density_pull (φ Λ) (φ μ) r
  · intro Λ μ r
    plain simp only [lagr, map_lagr, ← im]
    exact c.lagr_pull (φ Λ) (φ μ) r
  · exact hJ.divDen_pull_of_christ ec
  · exact hJ.isVolume_of_christ ec hg m
  · exact hJ.jacVar hg

end CoordD.Jac

/-! ## Infinitesimal Jacobian

Use dual numbers to pull back by an infinitesimal chart perturbation $x ↦ x+εX(x)$.
-/

namespace CoordD

variable (D : CoordD ι R) (X : ι → R)

def step : R →+* DualNumber R :=
  tangent (∑ a, X a • D a)

def stepJac : Matrix ι ι (DualNumber R) :=
  duoM 1 (Matrix.of (D.dv X))ᵀ

omit [DecidableEq ι] in
lemma step_apply (f : R) :
    D.step X f = duo f (X ⬝ᵥ D.ds f) := by
  rw [step, tangent_apply]
  exact congrArg (duo f) (map_sum
    (⟨⟨fun δ => δ f, rfl⟩, fun _ _ => rfl⟩ : Derivation ℚ R R →+ R) _ _)

lemma jac_step : D.Jac D.dual (D.step X) (D.stepJac X) where
  isUnit_det := isUnit_det_duoM (by simp) _
  mixed i j k := by
    have h (i j k : ι) : D i ((1 : Matrix ι ι R) k j) = 0 := by
      rw [Matrix.one_apply]
      split <;> simp
    plain simp only [dm_apply, stepJac, duoM_apply, dual_duo, Matrix.transpose_apply,
      Matrix.of_apply, dv_apply, h, D.commute i j]
  chain i f := by
    plain simp only [step_apply, dual_duo, stepJac, duoM_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.of_apply, dv_apply, duo_mul, sum_duo]
    congr 1
    · tensor_ring over ℚ
    plain simp only [dotProduct, ds, map_sum, Derivation.leibniz]
    tensor_ring over ℚ [fun i j => D.commute i j f]

lemma step_pull (A : Matrix ι ι R) :
    pull (D.stepJac X) (A.map (D.step X)) = duoM A (D.lieCov X A) := by
  ext i j : 1
  plain simp only [pull, stepJac, duoM_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, step_apply, duo_mul, sum_duo, Matrix.one_apply, Matrix.of_apply,
    lieCov, EE.lieCov, dotProduct, ds, dm_apply]
  congr 1 <;> tensor_ring over ℚ

lemma step_pullFour (W : ι → ι → ι → ι → R) (i j k l : ι) :
    pullFour (D.stepJac X) (fun a b c d => D.step X (W a b c d)) i j k l =
      duo (W i j k l) (D.lieFour X W i j k l) := by
  plain simp only [pullFour, stepJac, duoM_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.of_apply, step_apply, duo_mul, sum_duo, lieFour, EE.lieFour, dFour,
    dotProduct, ds]
  congr 1 <;> tensor_ring over ℚ

omit [DecidableEq ι] in
lemma step_smul (μ : R) :
    duo 1 (D.div X) * D.step X μ = duo μ (D.div (μ • X)) := by
  plain simp only [step_apply, duo_mul, one_mul, div, dotProduct, ds,
    Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
  congr 1
  tensor_ring over ℚ

lemma step_den (A : Matrix ι ι R) :
    D.stepJac X * duoM A (D.lieDen X A) * (D.stepJac X)ᵀ =
      duo 1 (D.div X) • A.map (D.step X) := by
  plain simp only [stepJac, duoM_mul, duoM_transpose, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.transpose_transpose]
  ext i j : 1
  plain simp only [duoM_apply, lieDen, EE.lieDen, div, dm_apply, dv_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.map_apply, step_apply, smul_eq_mul, duo_mul,
    one_mul, dotProduct, ds]
  congr 1
  tensor_ring over ℚ

omit [DecidableEq ι] in
lemma step_const {Λ : R} (hΛ : D.IsConst Λ) : D.step X Λ = duo Λ 0 := by
  plain simp only [step_apply, dotProduct, ds, hΛ _, mul_zero, Finset.sum_const_zero]

variable {μ Λ : R} (hg : IsMetric g)
include hg

theorem linVol_lie (hμ : D.IsVolume g μ) :
    linVol μ g⁻¹ (D.lieCov X g) = D.div (μ • X) := by
  plain simp only [linVol, pair, lieCov, EE.lieCov, Matrix.of_apply,
    div, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, hμ _, dv_apply, half]
  tensor_ring over ℚ [hg.mul_inv', hg.isSymm.apply, hg.inv_isSymm.apply]

lemma step_facts : JacFacts D D.dual (D.step X) (D.stepJac X) g (duoM g (D.lieCov X g)) := by
  rw [← D.step_pull]
  exact (D.jac_step X).jacFactsProof hg

theorem linRicci_lie : D.linRicci g (D.lieCov X g) = D.lieCov X (D.ricci g) := by
  have e := (D.step_facts X hg).ricci_pull
  rw [D.step_pull, D.ricci_duo hg.isUnit_det] at e
  exact duoM_inj_snd e

theorem linEinstein_lie (hΛ : D.IsConst Λ) :
    D.linEinstein Λ g (D.lieCov X g) = D.lieCov X (D.einstein Λ g) := by
  have e := (D.step_facts X hg).einstein_pull Λ
  rw [D.step_pull, D.step_const X hΛ, D.einstein_duo _ hg.isUnit_det] at e
  exact duoM_inj_snd e

theorem linScalar_lie :
    D.linScalar g (D.lieCov X g) = X ⬝ᵥ D.ds (D.scalar g) := by
  have e := (D.step_facts X hg).scalar_pull
  rw [D.step_apply, D.scalar_duo hg.isUnit_det] at e
  exact congrArg TrivSqZeroExt.snd e

theorem linRiemann_lie :
    D.linRiemann g (D.lieCov X g) = D.lieFour X (D.riemann g) := by
  funext i j k l
  have e := (D.step_facts X hg).riemann_pull
  rw [riemann, inv_duoM hg.isUnit_det, D.dm_duoM, D.ddm_duoM, riemann_duo] at e
  exact congrArg TrivSqZeroExt.snd
    ((congrArg (fun f => f i j k l) e).trans (D.step_pullFour X _ _ _ _ _))

theorem linWeyl_lie :
    D.linWeyl g (D.lieCov X g) = D.lieFour X (D.weyl g) := by
  funext i j k l
  have e := (D.step_facts X hg).weyl_pull
  rw [weyl, inv_duoM hg.isUnit_det, D.dm_duoM, D.ddm_duoM, weyl_duo] at e
  exact congrArg TrivSqZeroExt.snd
    ((congrArg (fun f => f i j k l) e).trans (D.step_pullFour X _ _ _ _ _))

theorem linLagr_lie (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) :
    D.linLagr Λ μ g (D.lieCov X g) = D.div (D.lagr Λ μ g • X) := by
  have e := (D.step_facts X hg).lagr_pull Λ μ (duo 1 (D.div X))
  rw [D.step_const X hΛ, D.step_smul, D.step_smul, ← D.linVol_lie X hg hμ,
    D.lagr_duo _ _ hg.isUnit_det] at e
  exact congrArg TrivSqZeroExt.snd e

theorem linDensity_lie (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) :
    D.linDensity Λ μ g (D.lieCov X g) = D.lieDen X (D.density Λ μ g) := by
  have e := (D.step_facts X hg).density_pull Λ μ (duo 1 (D.div X))
  rw [D.step_const X hΛ, D.step_smul, ← D.linVol_lie X hg hμ,
    D.density_duo _ _ hg.isUnit_det, ← D.step_den] at e
  have h := (D.jac_step X).isUnit_det
  have h' : IsUnit (D.stepJac X)ᵀ.det := by rw [Matrix.det_transpose]; exact h
  exact duoM_inj_snd ((Matrix.isUnit_iff_isUnit_det _ |>.mpr h).mul_right_inj.mp
    ((Matrix.isUnit_iff_isUnit_det _ |>.mpr h').mul_left_inj.mp e))

theorem linChrist_lie (i j k : ι) :
    D.linChrist g (D.lieCov X g) i j k =
      D j (D k (X i)) +
        ∑ a, (X a * D a (D.christ g i j k) +
          D j (X a) * D.christ g i a k + D k (X a) * D.christ g i j a -
          D a (X i) * D.christ g a j k) := by
  have e := (D.step_facts X hg).christ_pull i j k
  rw [D.christ_duo hg.isUnit_det] at e
  plain simp only [stepJac, duoM_apply, Matrix.transpose_apply, Matrix.of_apply, step_apply,
    dm_apply, dual_duo, duo_mul, sum_duo, duo_add, Matrix.one_apply, dv_apply,
    dotProduct, ds] at e
  have t := congrArg TrivSqZeroExt.snd e
  rw [duo_snd, duo_snd, Finset.sum_add_distrib] at t
  plain simp only [show ∑ a : ι, (if i = a then 1 else 0) * D.linChrist g (D.lieCov X g) a j k =
    D.linChrist g (D.lieCov X g) i j k by tensor_ring over ℚ] at t
  rw [← eq_sub_iff_add_eq] at t
  rw [t]
  tensor_ring over ℚ

/-! ## The boundary current under Lie variation -/

lemma metric_compat (i j k : ι) :
    D i (g j k) = ∑ a, (D.christ g a i j * g a k + D.christ g a i k * g j a) :=
  hg.eq_sum_christ (D.isMetricJet hg).d_symm i j k

lemma inverse_compat (i j k : ι) :
    D i (g⁻¹ j k) = -∑ a, (D.christ g j i a * g⁻¹ a k + D.christ g k i a * g⁻¹ j a) := by
  rw [← dm_apply, D.dm_inv hg.isUnit_det]
  plain simp only [linInv, raise, Matrix.neg_apply, Matrix.mul_apply, dm_apply, D.metric_compat hg]
  tensor_ring over ℚ [hg.isSymm.apply, hg.inv_isSymm.apply, hg.mul_inv']

lemma volume_compat (hμ : D.IsVolume g μ) (i : ι) :
    D i μ = μ * ∑ a, D.christ g a i a := by rw [hμ, D.linVol_eq hg]

lemma christ_symm (i j k : ι) : D.christ g i j k = D.christ g i k j :=
  EE.christ_symm _ (D.isMetricJet hg).d_symm i j k

lemma deriv_christ_symm (b i j k : ι) :
    D b (D.christ g i j k) = D b (D.christ g i k j) := by rw [D.christ_symm hg]

lemma linChrist_symm (hh : h.IsSymm) (i j k : ι) :
    D.linChrist g h i j k = D.linChrist g h i k j :=
  EE.linChrist_symm _ (D.isMetricJet hg).d_symm h (D.isSymmJet hh).d_symm i j k

lemma lieCov_isSymm : (D.lieCov X g).IsSymm := by
  ext i j
  exact congrArg TrivSqZeroExt.snd ((D.step_facts X hg).isMetric.isSymm.apply _ _)

lemma riemannUp_eq (i j k l : ι) :
    D.riemannUp g i j k l =
      D k (D.christ g i l j) - D l (D.christ g i k j) +
      ∑ a, (D.christ g i k a * D.christ g a l j - D.christ g i l a * D.christ g a k j) := by
  rw [D.deriv_christ hg.isUnit_det, D.deriv_christ hg.isUnit_det]; rfl

lemma riemann_isCurv : IsCurv (D.riemann g) :=
  (D.isMetricJet hg).riemann_isCurv

lemma up_riemann (i j k l : ι) :
    D.riemannUp g i j k l = ∑ a, g⁻¹ i a * D.riemann g a j k l :=
  (hg.raise_riemann ..).symm

lemma ricci_eq (j l : ι) :
    D.ricci g j l = ∑ a, ∑ b, g⁻¹ a b * D.riemann g a j b l :=
  (hg.contract_riemann ..).symm

omit hg

def secondVec (g : Matrix ι ι R) (X : ι → R) (i j k : ι) : R :=
  D i (D.nablaVec g X j k) +
    ∑ a, (D.christ g k i a * D.nablaVec g X j a - D.christ g a i j * D.nablaVec g X a k)

include hg

lemma linChrist_lie_cov (i j k : ι) :
    D.linChrist g (D.lieCov X g) i j k =
      D.secondVec g X j k i + ∑ a, X a * D.riemannUp g i k a j := by
  plain simp only [D.linChrist_lie X hg, secondVec, D.riemannUp_eq hg, nablaVec, EE.nablaVec,
    dv_apply, map_add, map_sum, Derivation.leibniz]
  tensor_ring over ℚ [D.christ_symm hg, D.deriv_christ_symm hg]

omit hg [Fintype ι] [DecidableEq ι] in
lemma deriv_two (i : ι) : D i 2 = 0 := by rw [← one_add_one_eq_two, map_add]; simp

lemma komar_div (hμ : D.IsVolume g μ) (i : ι) :
    ∑ a, D a (D.komar μ g X a i) =
      -2 * μ * ∑ a, ∑ b, (g⁻¹ a b * D.secondVec g X a b i -
        g⁻¹ i a * D.secondVec g X b a b) := by
  plain simp only [komar, EE.komar, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Derivation.leibniz,
    map_neg, D.deriv_two, D.volume_compat hg hμ, map_sub, map_sum,
    D.inverse_compat hg, secondVec]
  tensor_ring over ℚ [D.christ_symm hg]

lemma lagr_density (i : ι) :
    D.lagr Λ μ g * X i - 2 * (D.density Λ μ g *ᵥ (g *ᵥ X)) i =
      -4 * μ * ∑ a, ∑ b, g⁻¹ i a * D.ricci g a b * X b := by
  plain simp only [lagr, EE.lagr, density, EE.density, EE.einstein, raise, Matrix.add_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, ricci, half]
  tensor_ring over ℚ [hg.inv_mul']

lemma boundary_alt (hh : h.IsSymm) (i : ι) :
    D.boundary μ g h i =
      -2 * μ * ∑ a, ∑ b, (g⁻¹ a b * D.linChrist g h i a b -
        g⁻¹ i a * D.linChrist g h b b a) := by
  change -2 * μ * ∑ a, ∑ b, (g⁻¹ a b * D.linChrist g h i a b -
    g⁻¹ i a * D.linChrist g h b a b) = _
  tensor_ring over ℚ [D.linChrist_symm hg hh]

theorem boundary_lie (Λ : R) (hμ : D.IsVolume g μ) (i : ι) :
    D.boundary μ g (D.lieCov X g) i =
      D.lagr Λ μ g * X i - 2 * (D.density Λ μ g *ᵥ (g *ᵥ X)) i +
        ∑ a, D a (D.komar μ g X a i) := by
  rw [D.boundary_alt hg (D.lieCov_isSymm X hg)]
  plain simp only [D.linChrist_lie_cov X hg, D.komar_div X hg hμ, D.lagr_density X hg,
    D.ricci_eq hg, D.up_riemann hg]
  have r := D.riemann_isCurv hg
  tensor_ring over ℚ [r.swap, r.skew_left, r.skew_right, hg.inv_isSymm.apply]

end CoordD

end

section

open scoped Matrix

/-! ## Bianchi identities -/

namespace CoordD

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
variable (D : CoordD ι R) {g : Matrix ι ι R} (hg : IsMetric g)

-- Prove the exterior derivative identity first.

def extCurv (g : Matrix ι ι R) (a i j k l : ι) : R :=
  D a (D.riemannUp g i j k l) +
    ∑ b, (D.christ g i a b * D.riemannUp g b j k l -
      D.christ g b a j * D.riemannUp g i b k l)

include hg

lemma bianchiUp (a i j k l : ι) :
    D.extCurv g a i j k l + D.extCurv g k i j l a + D.extCurv g l i j a k = 0 := by
  plain simp only [extCurv, D.riemannUp_eq hg, map_add, map_sub, map_sum, Derivation.leibniz]
  tensor_ring over ℚ [fun a b i j k => D.commute a b (D.christ g i j k)]

lemma nabla_extCurv (a i j k l : ι) :
    D.nablaFour g (D.riemann g) a i j k l =
      (∑ b, g i b * D.extCurv g a b j k l) -
        ∑ b, (D.christ g b a k * D.riemann g i j b l + D.christ g b a l * D.riemann g i j k b) := by
  have e (i j k l : ι) : D.riemann g i j k l = ∑ b, g i b * D.riemannUp g b j k l := rfl
  plain simp only [nablaFour, EE.nablaFour, dFour, extCurv, e, map_sum,
    Derivation.leibniz, D.metric_compat hg]
  tensor_ring over ℚ

lemma bianchi (a i j k l : ι) :
    D.nablaFour g (D.riemann g) a i j k l +
    D.nablaFour g (D.riemann g) k i j l a +
    D.nablaFour g (D.riemann g) l i j a k = 0 := by
  calc
    _ = ∑ b, g i b * (D.extCurv g a b j k l +
        D.extCurv g k b j l a + D.extCurv g l b j a k) := by
      plain simp only [D.nabla_extCurv hg]
      tensor_ring over ℚ [D.christ_symm hg, (D.riemann_isCurv hg).skew_right]
    _ = 0 := by simp only [D.bianchiUp hg, mul_zero, Finset.sum_const_zero]

omit hg

lemma nabla_skew_left {W : ι → ι → ι → ι → R} (hW : IsCurv W) (a i j k l : ι) :
    D.nablaFour g W a i j k l = -D.nablaFour g W a j i k l := by
  unfold nablaFour EE.nablaFour dFour
  rw [hW.skew_left i j k l, map_neg]
  tensor_ring over ℚ [hW.skew_left]

lemma nabla_skew_right {W : ι → ι → ι → ι → R} (hW : IsCurv W) (a i j k l : ι) :
    D.nablaFour g W a i j k l = -D.nablaFour g W a i j l k := by
  unfold nablaFour EE.nablaFour dFour
  rw [hW.skew_right i j k l, map_neg]
  tensor_ring over ℚ [hW.skew_right]

include hg

lemma nabla_ricci (a j l : ι) :
    D.nabla g (D.ricci g) a j l =
      ∑ i, ∑ k, g⁻¹ i k * D.nablaFour g (D.riemann g) a i j k l := by
  plain simp only [nabla, EE.nabla, Matrix.of_apply, dm_apply, D.ricci_eq hg,
    map_sum, Derivation.leibniz, D.inverse_compat hg, nablaFour, EE.nablaFour, dFour]
  tensor_ring over ℚ

lemma contracted_bianchi (j k l : ι) :
    ∑ a, ∑ b, g⁻¹ a b * D.nablaFour g (D.riemann g) a b j k l =
      D.nabla g (D.ricci g) k j l - D.nabla g (D.ricci g) l j k := by
  have e (a b : ι) : D.nablaFour g (D.riemann g) a b j k l =
      0 - D.nablaFour g (D.riemann g) l b j a k - D.nablaFour g (D.riemann g) k b j l a := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, D.bianchi hg]
  plain simp only [e, D.nabla_ricci hg]
  tensor_ring over ℚ [D.nabla_skew_right (g := g) (D.riemann_isCurv hg), hg.inv_isSymm.apply]

lemma deriv_trace (A : Matrix ι ι R) (i : ι) :
    D i (pair g⁻¹ A) = ∑ a, ∑ b, g⁻¹ a b * D.nabla g A i a b := by
  plain simp only [pair, nabla, EE.nabla, Matrix.of_apply, dm_apply,
    map_sum, Derivation.leibniz, D.inverse_compat hg]
  tensor_ring over ℚ

omit hg in
lemma divCov_eq (A : Matrix ι ι R) (i : ι) :
    D.divCov g A i = ∑ a, ∑ b, g⁻¹ a b * D.nabla g A a b i := rfl

lemma double_contract (k : ι) :
    D.divCov g (D.ricci g) k =
      D k (pair g⁻¹ (D.ricci g)) - D.divCov g (D.ricci g) k := by
  calc
    _ = ∑ j, ∑ l, g⁻¹ j l *
        ∑ a, ∑ b, g⁻¹ a b * D.nablaFour g (D.riemann g) a b j k l := by
      plain simp only [D.divCov_eq, D.nabla_ricci hg]
      have r := D.riemann_isCurv hg
      tensor_ring over ℚ [D.nabla_skew_right (g := g) r, D.nabla_skew_left (g := g) r]
    _ = _ := by
      plain simp only [D.contracted_bianchi hg, D.deriv_trace hg, D.divCov_eq]
      tensor_ring over ℚ [hg.inv_isSymm.apply]

lemma divCov_add_metric (A : Matrix ι ι R) (s : R) :
    D.divCov g (A + s • g) = D.divCov g A + D.ds s := by
  funext i
  plain simp only [divCov_eq, nabla, EE.nabla, Matrix.of_apply, dm_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ds, map_add, Derivation.leibniz,
    D.metric_compat hg]
  tensor_ring over ℚ [hg.inv_mul']

lemma bGauge_eq (A : Matrix ι ι R) :
    D.bGauge g A = D.divCov g A - (half : R) • D.ds (pair g⁻¹ A) := by
  rw [bGauge, rev, sub_eq_add_neg, ← neg_smul, D.divCov_add_metric hg]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ds, map_neg, Derivation.leibniz,
    deriv_half, smul_zero, add_zero, sub_eq_add_neg]

lemma bGauge_ricci : D.bGauge g (D.ricci g) = 0 := by
  rw [D.bGauge_eq hg]
  funext k
  have e := D.double_contract hg k
  rw [eq_sub_iff_add_eq] at e
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, ds, ← e,
    smul_eq_mul, mul_add, ← add_mul, half_add_half, one_mul, sub_self]

variable {Λ μ : R}

lemma divCov_einstein (hΛ : D.IsConst Λ) : D.divCov g (D.einstein Λ g) = 0 := by
  have e : D.einstein Λ g = rev g g⁻¹ (D.ricci g) + Λ • g := by
    rw [rev, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]; rfl
  rw [e, D.divCov_add_metric hg, ← bGauge, D.bGauge_ricci hg, zero_add]
  exact funext hΛ

lemma divDen_raise (hμ : D.IsVolume g μ) (t : Matrix ι ι R) :
    D.divDen g (μ • raise g⁻¹ t) = μ • (g⁻¹ *ᵥ D.divCov g t) := by
  funext i
  plain simp only [divDen, EE.divDen, dm_apply, raise, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, map_sum,
    D.volume_compat hg hμ, D.inverse_compat hg, Matrix.mulVec, dotProduct,
    divCov_eq, nabla, EE.nabla, Matrix.of_apply, Pi.smul_apply]
  tensor_ring over ℚ [D.christ_symm hg, hg.inv_isSymm.apply]

lemma divDen_density (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) :
    D.divDen g (D.density Λ μ g) = 0 := by
  have v : D.IsVolume g (2 * μ) := by
    intro i
    rw [Derivation.leibniz, D.deriv_two, smul_zero, add_zero, hμ, smul_eq_mul]
    unfold linVol
    rw [← mul_assoc, mul_left_comm 2]
  change D.divDen g ((2 * μ) • raise g⁻¹ (D.einstein Λ g)) = 0
  rw [D.divDen_raise hg v, D.divCov_einstein hg hΛ, Matrix.mulVec_zero, smul_zero]

lemma pair_lieCov {t : Matrix ι ι R} (ht : t.IsSymm) (X : ι → R) :
    pair t (D.lieCov X g) =
      2 * (D.div (t *ᵥ (g *ᵥ X)) - D.divDen g t ⬝ᵥ (g *ᵥ X)) := by
  plain simp only [pair, lieCov, EE.lieCov, Matrix.of_apply, dm_apply, dv_apply,
    div, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz,
    divDen, EE.divDen, D.metric_compat hg]
  tensor_ring over ℚ [D.christ_symm hg, hg.isSymm.apply, ht.apply]

lemma torque (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) (X : ι → R) :
    pair (D.density Λ μ g) (D.lieCov X g) = 2 * D.div (D.density Λ μ g *ᵥ (g *ᵥ X)) := by
  have ht : (D.density Λ μ g).IsSymm :=
    (D.isMetricJet hg).toIsSymmJet.density_isSymm hg.inv_isSymm Λ μ
  rw [D.pair_lieCov hg ht, D.divDen_density hg hΛ hμ, zero_dotProduct, sub_zero]

/-! ## Linearizing the divergence identities -/

lemma divDen_duo (h t s : Matrix ι ι R) :
    D.dual.divDen (duoM g h) (duoM t s) =
      duoV (D.divDen g t) (D.divDen g s + D.varDivDen g h t) := by
  funext i
  plain simp only [divDen, D.christ_duo hg.isUnit_det, dm_duoM,
    varDivDen, EE.divDen, duoM_apply, duo_mul, sum_duo, duo_add, duoV_apply,
    Pi.add_apply, Pi.zero_apply, Matrix.zero_apply]
  congr 1
  tensor_ring over ℚ

lemma divCov_duo (h t s : Matrix ι ι R) :
    D.dual.divCov (duoM g h) (duoM t s) =
      duoV (D.divCov g t) (D.divCov g s + D.varDivCov g h t) := by
  funext i
  plain simp only [divCov, inv_duoM hg.isUnit_det, D.christ_duo hg.isUnit_det, dm_duoM,
    varDivCov, EE.divCov, EE.nabla, Matrix.of_apply, duoM_apply,
    duo_mul, sum_duo, duo_add, duo_sub, duoV_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.zero_apply]
  congr 1
  tensor_ring over ℚ

omit hg [Fintype ι] [DecidableEq ι] in
lemma const_duo (hΛ : D.IsConst Λ) : D.dual.IsConst (duo Λ 0) := by
  intro i
  rw [dual_duo, hΛ, map_zero]; rfl

variable {h : Matrix ι ι R}

lemma divCov_linEinstein (hΛ : D.IsConst Λ) (hh : h.IsSymm) :
    D.divCov g (D.linEinstein Λ g h) = -D.varDivCov g h (D.einstein Λ g) := by
  have e := D.dual.divCov_einstein (hg.duo hh) (D.const_duo hΛ)
  rw [D.einstein_duo _ hg.isUnit_det, D.divCov_duo hg] at e
  exact eq_neg_of_add_eq_zero_left (funext fun i => congrArg (fun f => (f i).snd) e)

lemma divDen_linDensity (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) (hh : h.IsSymm) :
    D.divDen g (D.linDensity Λ μ g h) = -D.varDivDen g h (D.density Λ μ g) := by
  have e := D.dual.divDen_density (hg.duo hh) (D.const_duo hΛ) (hμ.dual hg h)
  rw [D.density_duo _ _ hg.isUnit_det, D.divDen_duo hg] at e
  exact eq_neg_of_add_eq_zero_left (funext fun i => congrArg (fun f => (f i).snd) e)

/-! ## First variation of the action -/

omit hg

/-- Covariant derivative of the connection variation. -/
def nablaVar (g h : Matrix ι ι R) (a i j k : ι) : R :=
  D a (D.linChrist g h i j k) + ∑ b, (D.christ g i a b * D.linChrist g h b j k -
    D.christ g b a j * D.linChrist g h i b k - D.christ g b a k * D.linChrist g h i j b)

include hg

lemma palatini (h : Matrix ι ι R) (i j k l : ι) :
    D.linRiemannUp g h i j k l =
      D.nablaVar g h k i l j - D.nablaVar g h l i k j := by
  change (curl (D.linDChrist g h) + wedge (D.linChrist g h) (D.christ g) +
      wedge (D.christ g) (D.linChrist g h)) i j k l = _
  plain simp only [Pi.add_apply, curl, wedge, nablaVar, D.deriv_linChrist hg.isUnit_det]
  tensor_ring over ℚ [D.christ_symm hg]

lemma linRicci_eq (h : Matrix ι ι R) (i j : ι) :
    D.linRicci g h i j = ∑ a, (D.nablaVar g h a a j i - D.nablaVar g h j a a i) := by
  change ∑ a, D.linRiemannUp g h a i a j = _
  simp only [D.palatini hg]

lemma div_boundary (hμ : D.IsVolume g μ) (hh : h.IsSymm) :
    D.div (D.boundary μ g h) = -2 * μ * pair g⁻¹ (D.linRicci g h) := by
  plain simp only [div, D.boundary_alt hg hh, pair, D.linRicci_eq hg,
    Derivation.leibniz, map_neg, D.deriv_two, D.volume_compat hg hμ, map_sum, map_sub,
    D.inverse_compat hg, nablaVar]
  tensor_ring over ℚ [D.christ_symm hg, hg.inv_isSymm.apply]

lemma first_variation (Λ : R) (hμ : D.IsVolume g μ) (hh : h.IsSymm) :
    D.linLagr Λ μ g h = pair (D.density Λ μ g) h + D.div (D.boundary μ g h) := by
  rw [D.div_boundary hg hμ hh]
  plain simp only [linLagr, EE.linLagr, EE.lagr, EE.linScalar, density, EE.density,
    EE.einstein, raise_add, raise_smul, hg.raise_self, linInv, neg_pair,
    smul_pair, add_pair, linRicci, linVol]
  rw [pair_comm (raise _ h), pair_raise hg.inv_isSymm]
  unfold half
  tensor_ring over ℚ

/-! ## Wave form -/

lemma secondCov_comm (w : ι → R) (i j k : ι) :
    D.secondCov g w i j k - D.secondCov g w j i k =
      -∑ a, D.riemannUp g a k i j * w a := by
  plain simp only [secondCov, nabla, EE.nabla, nablaCov, EE.nablaCov,
    Matrix.of_apply, dm_apply, dv_apply, map_sub, map_sum, Derivation.leibniz,
    D.riemannUp_eq hg]
  tensor_ring over ℚ [D.commute, D.christ_symm hg]

lemma second_comm (h : Matrix ι ι R) (i j k l : ι) :
    D.second g h i j k l - D.second g h j i k l =
      -∑ a, (D.riemannUp g a k i j * h a l + D.riemannUp g a l i j * h k a) := by
  plain simp only [second, nablaThree, EE.nablaThree, nabla, EE.nabla,
    Matrix.of_apply, dm_apply, map_sub, map_sum, map_add, Derivation.leibniz,
    D.riemannUp_eq hg]
  tensor_ring over ℚ [D.commute, D.christ_symm hg]

lemma lieCov_eq (X : ι → R) : D.lieCov X g = D.deform g (g *ᵥ X) := by
  ext i j
  plain simp only [lieCov, EE.lieCov, deform, nablaCov, EE.nablaCov,
    Matrix.of_apply, dm_apply, dv_apply, Matrix.mulVec, dotProduct,
    map_sum, Derivation.leibniz, D.metric_compat hg]
  tensor_ring over ℚ [hg.isSymm.apply, D.christ_symm hg]

lemma bGauge_formula (h : Matrix ι ι R) (i : ι) :
    D.bGauge g h i =
      ∑ a, ∑ b, g⁻¹ a b * (D.nabla g h a b i - half * D.nabla g h i a b) := by
  plain simp only [D.bGauge_eq hg, Pi.sub_apply, Pi.smul_apply, divCov_eq, ds, D.deriv_trace hg]
  tensor_ring over ℚ

lemma bGauge_deform (w : ι → R) :
    D.bGauge g (D.deform g w) = D.waveCov g w + D.ricci g *ᵥ (g⁻¹ *ᵥ w) := by
  have e (i j k : ι) :
      D.nabla g (D.deform g w) i j k = D.secondCov g w i j k + D.secondCov g w i k j := by
    plain simp only [secondCov, deform, nabla, EE.nabla, Matrix.of_apply, dm_apply, map_add]
    tensor_ring over ℚ
  funext i
  calc
    _ = D.waveCov g w i +
        ∑ a, ∑ b, g⁻¹ a b * (D.secondCov g w a i b - D.secondCov g w i a b) := by
      plain simp only [D.bGauge_formula hg, e, waveCov, Finset.sum_apply, Pi.smul_apply, half]
      tensor_ring over ℚ [hg.inv_isSymm.apply]
    _ = _ := by
      plain simp only [D.secondCov_comm hg, D.up_riemann hg, Pi.add_apply,
        Matrix.mulVec, dotProduct, D.ricci_eq hg]
      have r := D.riemann_isCurv hg
      tensor_ring over ℚ [hg.inv_isSymm.apply, r.skew_left, r.swap]

lemma linChrist_eq (hh : h.IsSymm) :
    D.linChrist g h = EE.christ g⁻¹ (D.nabla g h) := by
  funext i j k
  have e : EE.christ (linInv g⁻¹ h) (D.dm g) i j k =
      -∑ a, ∑ b, g⁻¹ i a * h a b * D.christ g b j k := by
    plain simp only [christ, christ_eq, linInv, raise, Matrix.neg_apply, Matrix.mul_apply]
    tensor_ring over ℚ
  simp only [linChrist, EE.linChrist, Pi.add_apply, e]
  plain simp only [EE.christ, nabla, EE.nabla, Matrix.of_apply, half]
  tensor_ring over ℚ [hh.apply, D.christ_symm hg]

lemma nablaVar_eq (hh : h.IsSymm) (a i j k : ι) :
    D.nablaVar g h a i j k = EE.christ g⁻¹ (D.second g h a) i j k := by
  plain simp only [nablaVar, D.linChrist_eq hg hh, EE.christ, second, nablaThree, EE.nablaThree,
    Matrix.of_apply, dm_apply, Derivation.leibniz, deriv_half, map_sum, D.inverse_compat hg,
    map_sub, map_add]
  tensor_ring over ℚ

lemma nabla_bGauge (h : Matrix ι ι R) (i j : ι) :
    D.nablaCov g (D.bGauge g h) i j =
      ∑ a, ∑ b, g⁻¹ a b * (D.second g h i a b j - half * D.second g h i j a b) := by
  plain simp only [nablaCov, EE.nablaCov, dv_apply, D.bGauge_formula hg,
    map_sum, Derivation.leibniz, map_sub, D.inverse_compat hg, deriv_half,
    second, nablaThree, EE.nablaThree, Matrix.of_apply, dm_apply]
  tensor_ring over ℚ

omit hg in
lemma second_symm (hh : h.IsSymm) (i j k l : ι) :
    D.second g h i j k l = D.second g h i j l k := by
  have e (i j k : ι) : D.nabla g h i j k = D.nabla g h i k j := by
    plain simp only [nabla, EE.nabla, Matrix.of_apply, dm_apply]
    rw [hh.apply k j]
    tensor_ring over ℚ [hh.apply]
  plain simp only [second, nablaThree, EE.nablaThree, Matrix.of_apply, dm_apply]
  rw [e j k l]
  tensor_ring over ℚ [e]

lemma linRicci_wave (hh : h.IsSymm) :
    (2 : R) • D.linRicci g h =
      -D.wave g h + D.deform g (D.bGauge g h) +
        ricciAct g⁻¹ (D.ricci g) h - (2 : R) • riemannAct g⁻¹ (D.riemann g) h := by
  ext i j
  have sym : (D.linRicci g h).IsSymm :=
    (D.isSymmJet hg.isSymm).linRicci_isSymm hg.inv_isSymm (D.isSymmJet hh)
  calc
    _ = D.linRicci g h i j + D.linRicci g h j i := by
      rw [Matrix.smul_apply, smul_eq_mul, two_mul, sym.apply i j]
    _ = -D.wave g h i j + D.deform g (D.bGauge g h) i j +
        ∑ a, ∑ b, g⁻¹ a b * ((D.second g h a i b j - D.second g h i a b j) +
          (D.second g h a j b i - D.second g h j a b i)) := by
      plain simp only [D.linRicci_eq hg, D.nablaVar_eq hg hh, EE.christ,
        wave, Matrix.sum_apply, Matrix.smul_apply, deform, Matrix.of_apply,
        D.nabla_bGauge hg, half]
      tensor_ring over ℚ [D.second_symm (g := g) hh, hg.inv_isSymm.apply]
    _ = _ := by
      plain simp only [D.second_comm hg, D.up_riemann hg,
        Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
        ricciAct, riemannAct, raise, Matrix.of_apply, Matrix.mul_apply, D.ricci_eq hg]
      have r := D.riemann_isCurv hg
      tensor_ring over ℚ [r.swap, r.skew_left, r.skew_right, hh.apply, hg.inv_isSymm.apply]

lemma factsProof : Facts D g where
  bianchi := D.bianchi hg
  contracted_bianchi := D.contracted_bianchi hg
  bGauge_ricci := D.bGauge_ricci hg
  divCov_einstein := D.divCov_einstein hg
  divDen_density := D.divDen_density hg
  divCov_linEinstein := fun hΛ _ hh => D.divCov_linEinstein hg hΛ hh
  divDen_linDensity := fun hΛ hμ _ hh => D.divDen_linDensity hg hΛ hμ hh
  divDen_raise := D.divDen_raise hg
  pair_lieCov := D.pair_lieCov hg
  torque := D.torque hg
  first_variation := fun Λ _ hμ _ hh => D.first_variation hg Λ hμ hh
  secondCov_comm := D.secondCov_comm hg
  second_comm := D.second_comm hg
  linChrist_eq := D.linChrist_eq hg
  bGauge_eq := D.bGauge_eq hg
  lieCov_eq := D.lieCov_eq hg
  bGauge_deform := D.bGauge_deform hg
  linRicci_wave := D.linRicci_wave hg
  linVol_lie hμ X := D.linVol_lie X hg hμ
  linRiemann_lie X := D.linRiemann_lie X hg
  linRicci_lie X := D.linRicci_lie X hg
  linScalar_lie X := D.linScalar_lie X hg
  linWeyl_lie X := D.linWeyl_lie X hg
  linEinstein_lie hΛ X := D.linEinstein_lie X hg hΛ
  linDensity_lie hΛ hμ X := D.linDensity_lie X hg hΛ hμ
  linLagr_lie hΛ hμ X := D.linLagr_lie X hg hΛ hμ
  boundary_lie Λ _ hμ X := D.boundary_lie X hg Λ hμ

end CoordD

public theorem theory : Theory where
  weightFacts := fun hg z dz _ hz => proveWeightFacts hg z dz hz
  pullFacts := fun hJ _ _ _ hg => pullFactsProof hJ hg
  facts := fun D _ hg => D.factsProof hg
  scaleFacts := fun D _ hg _ _ hz => proveScaleFacts D hg hz
  jacFacts := fun hJ _ hg => hJ.jacFactsProof hg

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.EE.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
