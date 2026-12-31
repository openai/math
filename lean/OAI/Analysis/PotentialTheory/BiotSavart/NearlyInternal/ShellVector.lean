module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.Shell.ShellAnnulus
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Vector Newton, symmetry, analyticity and bounds

Completing the shell kernel toolkit:

* vector operators, curl, rigid covariance
* analytic dependence via a moving chart (`KernelChart`)
* velocity bounds from weak annular tests (`Annular.Paid`)

## Vector operators and rigid covariance

For low cutoffs use radiality and change of variables. For
covariance of the full Newton kernel pass to a pointwise limit.
For Biot-Savart and low Biot-Savart use the curl relation and Piola.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SmoothRepresentative
open SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section
namespace BiotSavart.NearlyInternal

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastCol Topology

variable [Scale]

section

variable {f g : AsymptoticVector3 → AsymptoticVector3}

theorem regular_vNewton [ColKernelTheory] (hf : Regular f) (hc : BoundedSupport f) :
    Regular (vNewton f) :=
  RegularOn.pi fun i => cNewton_op.reg (hf.apply i) (hc.apply i)

theorem regular_vLo {h} (hh : 0 < h) (hf : Regular f) (hc : BoundedSupport f) :
    Regular (vLo h f) :=
  RegularOn.pi fun i => regular_cLo hh (hf.apply i) (hc.apply i)

theorem ccurl_vNewton [ColKernelTheory] (hf : Regular f) (hc : BoundedSupport f) :
    ccurl univ (vNewton f) = cBs f := by
  ext x i
  have hv := (regular_vNewton hf hc).atPoint (x := x)
  have he (i j) : dirDerivWithin univ (asymptoticUnitVec i) (vNewton f) x j =
      cPDNewton i (fun y => f y j) x :=
    (hv.cdr.dirDerivWithin_apply ..).symm.trans
      (congrFun (dirDerivWithin_cNewton (hf.apply j) (hc.apply j) i) x)
  rw [ccurl_apply, he, he]
  fin_cases i <;> rfl

theorem regular_vHi [ColKernelTheory] {h} (hh : 0 < h) (hf : Regular f) (hc : BoundedSupport f) :
    Regular (vHi h f) :=
  (regular_vNewton hf hc).sub (regular_vLo hh hf hc)

theorem ccurl_vHi [ColKernelTheory] {h} (hh : 0 < h) (hf : Regular f) (hc : BoundedSupport f) :
    ccurl univ (vHi h f) = cBs f - cBsLo h f := by
  rw [← ccurl_vNewton hf hc]
  exact funext fun _ => (regular_vNewton hf hc).atPoint.ccurl_sub (regular_vLo hh hf hc).atPoint

variable {Q : AsymptoticMatrix3} (hQ : Qᵀ * Q = 1) (c : AsymptoticVector3) (a : 𝓡)

private theorem rigid_regular (Q : AsymptoticMatrix3)
    (c : AsymptoticVector3) : Regular (fun x => Q *ᵥ x + c) :=
  ((RegularOn.const _).mulVec RegularOn.id).add (RegularOn.const _)

private theorem rigid_jacobian (Q : AsymptoticMatrix3) (c x : AsymptoticVector3) :
    jacobianWithin univ (fun y => Q *ᵥ y + c) x = Q := by
  rw [jacobianWithin_add_const, jacobianWithin_mulVec_id]

include hQ

private theorem rigid_det : Q.det * Q.det = 1 := by
  simpa using congrArg Matrix.det hQ

private theorem rigid_bij : Function.Bijective (fun x => Q *ᵥ x + c) := by
  have u : IsUnit Q := ⟨⟨_, _, mul_eq_one_comm.mp hQ, hQ⟩, rfl⟩
  exact (Equiv.addRight c).bijective.comp ⟨Matrix.mulVec_injective_iff_isUnit.mpr u,
    Matrix.mulVec_surjective_iff_isUnit.mpr u⟩

theorem ccurl_rigid (hg : Regular g)
    (hfg : ∀ x, g (Q *ᵥ x + c) = a • (Q *ᵥ f x)) (x : AsymptoticVector3) :
    ccurl univ g (Q *ᵥ x + c) = (a * Q.det) • (Q *ᵥ ccurl univ f x) := by
  have hx := ccurl_pull ((rigid_regular Q c).atPoint (x := x)) hg.atPoint
  simp only [rigid_jacobian, hfg, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at hx
  rw [ccurl_smul_post] at hx
  rw [mul_comm, ← smul_smul, ← Matrix.mulVec_smul, hx, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, rigid_det hQ, one_smul]

private theorem rigid_move (hf : Spaceable f) :
    spaceIntegral (fun y => f (Q *ᵥ y + c)) = spaceIntegral f := by
  have hdet : |Q.det| = 1 := by
    rw [abs_eq (by positivity)]
    exact mul_self_eq_one_iff.mp (rigid_det hQ)
  have hc : IsChange univ (fun y => Q *ᵥ y + c) :=
    ⟨OpenRep.univ, rigid_regular Q c, (rigid_bij hQ c).1.injOn, fun y _ => by
      rw [rigid_jacobian, ← abs_pos, hdet]; exact one_pos⟩
  simpa only [rigid_jacobian, hdet, one_smul] using (hc.pull_global (rigid_bij hQ c).2 hf).2

variable {h : 𝓡}

omit hQ in
private theorem space_far (hh : 0 < h) (hf : Spaceable f) (x) :
    Spaceable (fun y => cFar h (x - y) • f y) :=
  hf.smul_left ((regular_cFar hh).ni.after ((NearlyInternalOn.const _).sub NearlyInternalOn.id))

omit hQ in
private theorem lo_eq (hh : 0 < h) (hf : Spaceable f) (x) :
    vLo h f x = spaceIntegral (fun y => cFar h (x - y) • f y) := by
  funext i
  exact spaceIntegral_clm (space_far hh hf x) (ContinuousLinearMap.proj i)

theorem vLo_rigid (hh : 0 < h) (hf : Spaceable f) (hg : Spaceable g)
    (hfg : ∀ x, g (Q *ᵥ x + c) = a • (Q *ᵥ f x)) (x : AsymptoticVector3) :
    vLo h g (Q *ᵥ x + c) = a • (Q *ᵥ vLo h f x) := by
  rw [lo_eq hh hf, lo_eq hh hg, ← rigid_move hQ c (space_far hh hg _)]
  refine Eq.trans ?_ (spaceIntegral_clm (space_far hh hf x)
    (a • Q.mulVecLin.toContinuousLinearMap))
  refine congrArg _ (funext fun y => ?_)
  change cFar h (Q *ᵥ x + c - (Q *ᵥ y + c)) • g (Q *ᵥ y + c) =
    a • (Q *ᵥ cFar h (x - y) • f y)
  have he : cFar h (Q *ᵥ (x - y)) = cFar h (x - y) :=
    cFar_radial h (by rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one])
  rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, he, hfg, Matrix.mulVec_smul,
    smul_comm]

variable [ColKernelTheory]

omit hQ in
private theorem tends_vec (hf : Regular f) (hc : BoundedSupport f) (x) :
    Tendsto (fun r => vLo r f x) (𝓝[>] 0) (𝓝 (vNewton f x)) :=
  tendsto_pi_nhds.mpr fun i => Shell.low_small (hf.apply i) (hc.apply i) [] x

variable (hf : Regular f) (hcf : BoundedSupport f) (hg : Regular g) (hcg : BoundedSupport g)
  (hfg : ∀ x, g (Q *ᵥ x + c) = a • (Q *ᵥ f x))

include hf hcf hg hcg hfg

theorem vNewton_rigid (x : AsymptoticVector3) :
    vNewton g (Q *ᵥ x + c) = a • (Q *ᵥ vNewton f x) := by
  apply tendsto_nhds_unique (tends_vec hg hcg _)
  have h : Continuous Q.mulVec := continuous_const.matrix_mulVec continuous_id
  refine (((h.tendsto _).comp (tends_vec hf hcf x)).const_smul a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (vLo_rigid hQ c a hr ⟨hf.ni, hcf⟩ ⟨hg.ni, hcg⟩ hfg x).symm

theorem cBs_rigid (x : AsymptoticVector3) :
    cBs g (Q *ᵥ x + c) = (a * Q.det) • (Q *ᵥ cBs f x) := by
  rw [← ccurl_vNewton hf hcf, ← ccurl_vNewton hg hcg]
  exact ccurl_rigid hQ c a (regular_vNewton hg hcg)
    (vNewton_rigid hQ c a hf hcf hg hcg hfg) x

theorem cLeray_rigid (x : AsymptoticVector3) :
    cLeray g (Q *ᵥ x + c) = a • (Q *ᵥ cLeray f x) := by
  rw [← ccurl_cBs hf hcf, ← ccurl_cBs hg hcg,
    ccurl_rigid hQ c _ (cBs_op.reg hg hcg)
      (cBs_rigid hQ c a hf hcf hg hcg hfg), mul_assoc, rigid_det hQ, mul_one]

end

theorem cBsLo_rigid {Q : AsymptoticMatrix3} (hQ : Qᵀ * Q = 1)
    (c : AsymptoticVector3) (a : 𝓡) {h} (hh : 0 < h)
    {f g : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (hcf : BoundedSupport f)
    (hg : Regular g) (hcg : BoundedSupport g)
    (hfg : ∀ x, g (Q *ᵥ x + c) = a • (Q *ᵥ f x)) (x : AsymptoticVector3) :
    cBsLo h g (Q *ᵥ x + c) = (a * Q.det) • (Q *ᵥ cBsLo h f x) :=
  ccurl_rigid hQ c a (regular_vLo hh hg hcg)
    (vLo_rigid hQ c a hh ⟨hf.ni, hcf⟩ ⟨hg.ni, hcg⟩ hfg) x


open Function

section

variable {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Cover the moving support by source coordinates in a `KSet`. The
cover can change with parameter; what matters is a common chart
domain and disc dependence labelwise after pulling back. -/
structure KernelChart (S : Set AsymptoticVector3)
    (χ : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (f : 𝓡 → AsymptoticVector3 → Y) : Prop where
  change : ∀ z, ‖z‖ < 1 → IsChange S (χ z)
  cover : ∀ z, ‖z‖ < 1 → ∃ K, KSet K ∧ K ⊆ S ∧ support (f z) ⊆ χ z '' K
  reg : ∀ z, ‖z‖ < 1 → Regular (f z)
  pull : ∀ y ∈ S, Disc (fun z => f z (χ z y))
  det : ∀ y ∈ S, Disc (fun z => |(jacobianWithin univ (χ z) y).det|)

/-- The observation-to-label vectors are analytic and keep their
sharp scale. Needed only at labels active somewhere on the disc. -/
def KernelPair (S : Set AsymptoticVector3) (χ : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (f : 𝓡 → AsymptoticVector3 → Y) (x : 𝓡 → AsymptoticVector3) : Prop :=
  ∀ y ∈ S, (∃ z, ‖z‖ < 1 ∧ f z (χ z y) ≠ 0) →
    Disc (fun z => x z - χ z y) ∧ ∀ z, ‖z‖ < 1 → ‖x z - χ z y‖ ≤ ‖x 0 - χ 0 y‖

variable {S : Set AsymptoticVector3}
  {χ : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {x : 𝓡 → AsymptoticVector3}

namespace KernelChart

theorem bounded {f : 𝓡 → AsymptoticVector3 → Y} (hf : KernelChart S χ f)
    (z) (hz : ‖z‖ < 1) : BoundedSupport (f z) := by
  obtain ⟨K, hK, hKS, h⟩ := hf.cover z hz
  exact BoundedSupport.iff_isBounded.mpr
    ((hK.image ((hf.change z hz).reg.ni.mono hKS)).isBounded.subset h)

theorem global_chart {f : 𝓡 → AsymptoticVector3 → Y}
    (reg : ∀ z, ‖z‖ < 1 → Regular (f z)) (hc : ∀ z, ‖z‖ < 1 → BoundedSupport (f z))
    (rχ : ∀ z, ‖z‖ < 1 → Regular (χ z)) (bχ : ∀ z, ‖z‖ < 1 → Bijective (χ z))
    (pχ : ∀ z, ‖z‖ < 1 → ∀ y, 0 < (jacobianWithin univ (χ z) y).det)
    (dχ : ∀ y, Disc (fun z => χ z y)) (pull : ∀ y, Disc (fun z => f z (χ z y))) :
    KernelChart univ χ f := by
  have hg z (hz : ‖z‖ < 1) : IsChange univ (χ z) :=
    ⟨OpenRep.univ, rχ z hz, (bχ z hz).1.injOn, fun y _ => (pχ z hz y).ne'⟩
  refine ⟨hg, ?_, reg, fun y _ => pull y, ?_⟩
  · intro z hz
    obtain ⟨K, hk, inc⟩ := (hg z hz).cover_global (bχ z hz).2 (hc z hz).isBounded
    exact ⟨K, hk, subset_univ _, inc⟩
  · intro y _
    have hd := Disc.cjac (x := y) (Eventually.of_forall dχ)
      (fun z hz => (rχ z hz).atPoint)
    exact hd.det.congr fun z hz => (abs_of_pos (pχ z hz y)).symm

/-- Any family of tests, not just kernels. -/
theorem disc_test [ModelVectorSpace Y Y₀] {f : 𝓡 → AsymptoticVector3 → Y}
    (hf : KernelChart S χ f) {g : 𝓡 → AsymptoticVector3 → 𝓡}
    (hg : ∀ z, ‖z‖ < 1 → NearlyInternal (g z))
    (hd : ∀ y ∈ S, (∃ z, ‖z‖ < 1 ∧ f z (χ z y) ≠ 0) → Disc (fun z => g z (χ z y))) :
    Disc (fun z => spaceIntegral (fun u => g z u • f z u)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  let G z u := g z u • f z u
  let p z := pullVol S (χ z) (G z)
  have hp z (hz : ‖z‖ < 1) : Spaceable (p z) ∧ spaceIntegral (p z) = spaceIntegral (G z) := by
    obtain ⟨K, hK, hKS, h⟩ := hf.cover z hz
    have hs : support (G z) ⊆ χ z '' K :=
      fun u hu => h (fun he => hu (by simp [G, he]))
    have hn := (hg z hz).smul (hf.reg z hz).ni
    exact ⟨(hf.change z hz).spaceable_pullVol hK hKS hn hs,
      (hf.change z hz).spaceIntegral_pullVol hK hKS hn hs⟩
  refine (Disc.spaceIntegral ?_ fun z hz => (hp z hz).1).congr fun z hz => (hp z hz).2
  intro y
  by_cases hy : y ∈ S
  · simp only [p, pullVol, indicator_of_mem hy, G]
    apply (hf.det y hy).smul
    by_cases ha : ∃ z, ‖z‖ < 1 ∧ f z (χ z y) ≠ 0
    · exact (hd y hy ha).smul (hf.pull y hy)
    · push Not at ha
      exact (Disc.const 0).congr fun z hz => by rw [ha z hz, smul_zero]
  · simp only [p, pullVol, indicator_of_notMem hy]
    exact Disc.const _

section

variable {f : 𝓡 → AsymptoticVector3 → 𝓡}
  (hf : KernelChart S χ f) (hp : KernelPair S χ f x)

include hf hp

theorem disc_cShell {r : 𝓡 → 𝓡} (dr : Disc r)
    (hr : ∀ z, ‖z‖ < 1 → 0 < r z) (br : ∀ z, ‖z‖ < 1 → ‖r z‖ ≤ ‖r 0‖) (vs) :
    Disc (fun z => cShell vs (f z) (x z) (r z)) := by
  apply hf.disc_test (g := fun z u => cds univ vs (cAnn (r z)) (x z - u))
  · intro z hz
    exact ((regular_cAnn (hr z hz)).cds uniqueDiffOn_univ vs).ni.after
      ((NearlyInternalOn.const _).sub NearlyInternalOn.id)
  intro y hy ha
  obtain ⟨dx, bx⟩ := hp y hy ha
  apply disc_cds_cAnn vs dr hr br dx
  intro z hz
  exact le_max_of_le_right (um_sub (bx z hz) le_rfl)

theorem disc_cNewton [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (cNewton (f z)) (x z)) :=
  disc_cds_cNewton_via_shell hf.reg hf.bounded fun _ ht =>
    hf.disc_cShell hp (Disc.const _) (fun _ _ => ht) (fun _ _ => le_rfl) vs

variable {h : 𝓡 → 𝓡} (dh : Disc h) (hh : ∀ z, ‖z‖ < 1 → 0 < h z)
  (bh : ∀ z, ‖z‖ < 1 → ‖h z‖ ≤ ‖h 0‖)

include dh hh bh

private theorem disc_cShell_mul {t} (ht : 0 < t) (vs) :
    Disc (fun z => cShell vs (f z) (x z) (t * h z)) :=
  hf.disc_cShell hp ((Disc.const t).mul dh) (fun z hz => mul_pos ht (hh z hz))
    (fun z hz => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (bh z hz) (norm_nonneg t)) vs

theorem disc_cLo (vs) :
    Disc (fun z => cds univ vs (cLo (h z) (f z)) (x z)) :=
  disc_cds_cLo_via_shell hh hf.reg hf.bounded fun _ ht =>
    hf.disc_cShell_mul hp dh hh bh (one_pos.trans_le ht) vs

theorem disc_cHi [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (cHi (h z) (f z)) (x z)) :=
  disc_cds_cHi_via_shell hh hf.reg hf.bounded fun _ ht =>
    hf.disc_cShell_mul hp dh hh bh ht.1 vs

end

end KernelChart

variable {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

theorem KernelChart.apply (hf : KernelChart S χ f) (i) :
    KernelChart S χ (fun z u => f z u i) where
  change := hf.change
  cover z hz := by
    obtain ⟨K, hK, hKS, h⟩ := hf.cover z hz
    exact ⟨K, hK, hKS, fun _ hu => h (fun he => hu (congrFun he i))⟩
  reg z hz := (hf.reg z hz).apply i
  pull y hy := (hf.pull y hy).apply i
  det := hf.det

theorem KernelPair.apply (hp : KernelPair S χ f x) (i) :
    KernelPair S χ (fun z u => f z u i) x := by
  rintro y hy ⟨z, hz, h⟩
  exact hp y hy ⟨z, hz, fun he => h (congrFun he i)⟩

namespace KernelChart

private theorem vector (rf : ∀ z, ‖z‖ < 1 → Regular (f z)) {vs}
    (df : ∀ i, Disc (fun z => cds univ vs (fun u => f z u i) (x z))) :
    Disc (fun z => cds univ vs (f z) (x z)) :=
  Disc.pi fun i => (df i).congr fun z hz => (rf z hz).atPoint.cdr.cds_apply i vs

private theorem discCurl (rf : ∀ z, ‖z‖ < 1 → Regular (f z))
    (df : ∀ vs, Disc (fun z => cds univ vs (f z) (x z)))
    {g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
      (he : ∀ z, ‖z‖ < 1 → ccurl univ (f z) = g z) (vs) :
    Disc (fun z => cds univ vs (g z) (x z)) := by
  have : Disc (fun z => ccurl univ (cds univ vs (f z)) (x z)) := by
    refine Disc.pi fun i => ?_
    simp only [ccurl_apply, ← cds_cons]
    exact ((df _).apply _).sub ((df _).apply _)
  exact this.congr fun z hz => by
    rw [← he z hz]
    exact ((rf z hz).atPoint.cds_ccurl vs).symm

variable (hf : KernelChart S χ f) (hp : KernelPair S χ f x)

include hf hp

theorem disc_vNewton [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (vNewton (f z)) (x z)) :=
  vector (fun z hz => regular_vNewton (hf.reg z hz) (hf.bounded z hz))
    (fun i => (hf.apply i).disc_cNewton (hp.apply i) vs)

theorem disc_cBs [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (cBs (f z)) (x z)) :=
  discCurl (fun z hz => regular_vNewton (hf.reg z hz) (hf.bounded z hz)) (hf.disc_vNewton hp)
    (fun z hz => ccurl_vNewton (hf.reg z hz) (hf.bounded z hz)) vs

theorem disc_cLeray [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (cLeray (f z)) (x z)) :=
  discCurl (fun z hz => cBs_op.reg (hf.reg z hz) (hf.bounded z hz)) (hf.disc_cBs hp)
    (fun z hz => ccurl_cBs (hf.reg z hz) (hf.bounded z hz)) vs

variable {h : 𝓡 → 𝓡} (dh : Disc h) (hh : ∀ z, ‖z‖ < 1 → 0 < h z)
  (bh : ∀ z, ‖z‖ < 1 → ‖h z‖ ≤ ‖h 0‖)

include dh hh bh

theorem disc_vLo (vs) :
    Disc (fun z => cds univ vs (vLo (h z) (f z)) (x z)) :=
  vector (fun z hz => regular_vLo (hh z hz) (hf.reg z hz) (hf.bounded z hz))
    (fun i => (hf.apply i).disc_cLo (hp.apply i) dh hh bh vs)

theorem disc_vHi [ColKernelTheory] (vs) :
    Disc (fun z => cds univ vs (vHi (h z) (f z)) (x z)) :=
  vector (fun z hz => regular_vHi (hh z hz) (hf.reg z hz) (hf.bounded z hz))
    (fun i => (hf.apply i).disc_cHi (hp.apply i) dh hh bh vs)

theorem disc_cBsLo (vs) :
    Disc (fun z => cds univ vs (cBsLo (h z) (f z)) (x z)) :=
  discCurl (fun z hz => regular_vLo (hh z hz) (hf.reg z hz) (hf.bounded z hz))
    (hf.disc_vLo hp dh hh bh) (fun _ _ => rfl) vs

end KernelChart
end

/-! ## Estimating velocity via normalized annular tests

A bridge from weak bounds on vorticity to pointwise bounds on the velocity and its
derivatives. Price `B` for the `n`-th derivative of potential: at radius `q`, test vorticity
against arbitrary unit-amplitude smooth kernels on the annulus; we ask that these
integrals are controlled by `B * q^(n+1)`, exactly compensating for the order
of the operator. If so we say the annulus is `Paid`. Then:

* `Paid.potential` bounds the high potential if all annuli within cutoff are paid;
* `Paid.high`, `Paid.low` and `Paid.full` bound the high, low and full velocity;
* `Paid.band` bounds the velocity between two cutoffs.

For annular tests only sharp norms of cutoffs enter; no loss even from combining annuli.
-/

namespace Annular

/-- Bounds on all directional derivatives of coordinates of a given order at one point. -/
def AtCost (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (n : ℕ) (B : ℝ) : Prop :=
  ∀ vs : List AsymptoticVector3, vs.length = n → (∀ v ∈ vs, ‖v‖ ≤ 1) →
    ∀ i, ‖cds univ vs (fun y => f y i) x‖ ≤ B

variable {f w : AsymptoticVector3 → AsymptoticVector3}
  {x : AsymptoticVector3} {n : ℕ} {B : ℝ} {t a b : 𝓡}

lemma AtCost.norm (h : AtCost f x 0 B) : ‖f x‖ ≤ B :=
  (pi_norm_le_iff_of_nonempty _).mpr (h [] rfl (by simp))

lemma AtCost.jacobian (h : AtCost f x 1 B) (hf : Regular f) : ‖jacobianWithin univ f x‖ ≤ B := by
  have h' (i j) : ‖jacobianWithin univ f x i j‖ ≤ B := by
    rw [jacobianWithin_apply, ← hf.atPoint.cdr.dirDerivWithin_apply]
    exact h [asymptoticUnitVec j] rfl (by simp [norm_asymptoticUnitVec]) i
  exact (Matrix.norm_le_iff ((norm_nonneg _).trans (h' 0 0))).mpr h'

lemma AtCost.curl (h : AtCost f x (n + 1) B) (hf : Regular f) :
    AtCost (ccurl univ f) x n B := by
  intro vs hl hv i
  have hr := hf.atPoint (x := x)
  have hi (i j) : ‖dirDerivWithin univ (asymptoticUnitVec i) (cds univ vs f) x j‖ ≤ B := by
    rw [← cds_cons, ← hr.cdr.cds_apply]
    exact h _ (by simp [hl]) (by simpa [norm_asymptoticUnitVec]) j
  rw [hr.ccurl.cdr.cds_apply, hr.cds_ccurl, ccurl_apply]
  exact um_sub (hi ..) (hi ..)

structure Test (g : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) (q : ℝ) : Prop where
  reg : Regular g
  support : ∀ y, g y ≠ 0 → ‖x - y‖ = q
  jetNorm : ∀ y, JetBound {v | ‖v‖ ≤ q} g y 1
  pos : 0 < q

def Paid (w : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (q : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g, Test g x q →
    ∀ i, ‖spaceIntegral (fun y => g y * w y i)‖ ≤ B * q ^ (n + 1)

lemma cBsLo_apply (hr : Regular w) (hc : BoundedSupport w)
    (ht : 0 < t) (x i) :
    cBsLo t w x i =
      cds univ [asymptoticUnitVec (i + 1)] (cLo t (fun y => w y (i + 2))) x -
      cds univ [asymptoticUnitVec (i + 2)] (cLo t (fun y => w y (i + 1))) x := by
  have h := ((regular_vLo ht hr hc).atPoint (x := x)).cdr
  rw [cBsLo, ccurl_apply, ← h.dirDerivWithin_apply, ← h.dirDerivWithin_apply]
  rfl

variable (hr : Regular w) (hc : BoundedSupport w)

include hr hc

lemma Paid.shell (h : Paid w x ‖t‖ n B) (ht : 0 < t)
    (vs : List AsymptoticVector3) (hl : vs.length = n) (hv : ∀ v ∈ vs, ‖v‖ ≤ 1) (i) :
    ‖cShell vs (fun y => w y i) x t‖ ≤ B := by
  have hp := norm_pos_iff.mpr ht.ne'
  let g y := cds univ vs (cAnn t) (x - y)
  have rg : Regular g := ((regular_cAnn ht).cds uniqueDiffOn_univ vs).after
    ((RegularOn.const _).sub RegularOn.id)
  have hg : Test (fun y => t ^ (n + 1) * g y) x ‖t‖ := by
    refine ⟨(RegularOn.const _).mul rg, fun y hy => ?_, fun y => ?_, hp⟩
    · exact not_ne_iff.mp fun he => right_ne_zero_of_mul hy (cds_cAnn_zero vs ht he)
    · have hj : JetBound {v | ‖v‖ ≤ ‖t‖} g y (‖t‖ ^ (n + 1))⁻¹ := by
        unfold g
        simp only [sub_eq_add_neg, ← hl]
        exact JetBound.comp_affine _ (-(ContinuousLinearMap.id _ _))
          (cjet_cds_cAnn ht vs hv _) (fun v hv => show ‖-v‖ ≤ ‖t‖ by rwa [norm_neg])
      exact ((JetBound.const _).mul hj).mono (by rw [norm_pow, mul_inv_cancel₀ (pow_pos hp _).ne'])
  have hs : Spaceable (fun y => g y * w y i) :=
    Spaceable.smul_left ⟨(hr.apply i).ni, hc.apply i⟩ rg.ni
  have hi := h _ hg i
  simp only [mul_assoc] at hi
  change ‖spaceIntegral (fun y => t ^ (n + 1) • (g y * w y i))‖ ≤ _ at hi
  rw [spaceIntegral_smul hs, norm_smul, norm_pow, mul_comm B] at hi
  exact le_of_mul_le_mul_left hi (pow_pos hp _)

lemma Paid.potential [ColKernelTheory] (ha : 0 < a) (h : ∀ q, 0 < q → q ≤ ‖a‖ → Paid w x q n B) :
    AtCost (vHi a w) x n B :=
  fun vs hl hv i => norm_cds_cHi ha (hr.apply i) (hc.apply i) fun _ ht =>
    (h _ (norm_pos_iff.mpr ht.1.ne') (norm_mono ht.1.le ht.2)).shell hr hc ht.1 vs hl hv i

lemma Paid.high [ColKernelTheory] (ha : 0 < a) (h : ∀ q, 0 < q → q ≤ ‖a‖ → Paid w x q (n + 1) B) :
    AtCost (cBs w - cBsLo a w) x n B := by
  rw [← ccurl_vHi ha hr hc]
  exact (Paid.potential hr hc ha h).curl (regular_vHi ha hr hc)

lemma Paid.low (ha : 0 < a) (h : ∀ q, ‖a‖ ≤ q → Paid w x q (n + 1) B) :
    AtCost (cBsLo a w) x n B :=
  AtCost.curl (fun vs hl hv i =>
    norm_cds_cLo ha (hr.apply i) (hc.apply i) fun _ ht =>
      (h _ (norm_mono ha.le ht)).shell hr hc (ha.trans_le ht) vs hl hv i)
    (regular_vLo ha hr hc)

lemma Paid.full [ColKernelTheory] (h : ∀ q, 0 < q → Paid w x q (n + 1) B) :
    AtCost (cBs w) x n B := by
  rw [← ccurl_vNewton hr hc]
  exact AtCost.curl (fun vs hl hv i =>
    norm_cds_cNewton (hr.apply i) (hc.apply i) fun _ ht =>
      (h _ (norm_pos_iff.mpr (ne_of_gt ht))).shell hr hc ht vs hl hv i)
    (regular_vNewton hr hc)

lemma Paid.band (ha : 0 < a) (hb : a ≤ b)
    (h : ∀ q, ‖a‖ ≤ q → q ≤ ‖b‖ → Paid w x q 1 B) :
    ‖cBsLo a w x - cBsLo b w x‖ ≤ B := by
  have hi (i j) := norm_sub_cds_cLo ha hb (hr.apply j) (hc.apply j)
    (fun _ ht => (h _ (norm_mono ha.le ht.1)
      (norm_mono (ha.le.trans ht.1) ht.2)).shell hr hc (ha.trans_le ht.1)
      [asymptoticUnitVec i] rfl (by simp [norm_asymptoticUnitVec]) j)
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [Pi.sub_apply, cBsLo_apply hr hc ha, cBsLo_apply hr hc (ha.trans_le hb),
    sub_sub_sub_comm]
  exact um_sub (hi ..) (hi ..)

end Annular

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
