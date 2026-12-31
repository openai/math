module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rank-one Hessian spikes in Einstein reduction

For a profile with fast gradient ξ (times frequency), the singular part
of the Hessian takes the form ξ⊗ξ times a metric component (twice-fast
derivative with scaling). Compute exactly what inserting such a spike
does to the local residual and its linearization. See in particular
`kick_F` and `kick_linF`. Shared identities for WKB analyses.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Spike

set_option autoImplicit false

open StableAttractors.Extensions

open Set _root_.Filter
open scoped Topology

open Wave

/-- Principal matrix at a metric value. -/
def sympat (g : Ten ℝ) := (wp g).ell

lemma sympat_norm {z : Ten ℝ} (t : Temporal (unpack z)) :
    sympat z = normalizer z • Mat.inv (unpack z) := by
  rw [sympat, wp, t.ell_wpOf, normalizer, invTen_unpack]

lemma smooth {g : Ten ℝ} (t : Temporal (unpack g)) : CAt ⊤ sympat g :=
  (WP.cAt_ell _).comp _ (wp_cAt t)

private lemma principal {g : Ten ℝ} (t : Temporal (unpack g))
    (q : Four (Four (Ten ℝ))) :
    normalizer g • Raw.wave (invTen g) q =
      ∑ i, ∑ j, sympat g i j • q i j := by
  ext
  simp [Raw.wave, sympat_norm t, invTen_unpack, Finset.mul_sum, mul_assoc]

variable {j : Inp ℝ}

/-- Coefficient decomposition of the local residual variation. -/
lemma linF_eq (t : Temporal (unpack j.g)) (δ : Inp ℝ) (hd : δ.data = 0) :
    j.linF j.u j.r δ =
      (∑ i, ∑ k, sympat j.g i k • δ.q i k) -
        j.eCoeff.lower (lo δ.g δ.p) := by
  rw [Inp.linF_eq_rhs t hd, Coeff.rhs, ← sub_sub, ← principal t, wave_eq_rhs t δ.g δ.p]
  rfl

def spike (ξ : X 4) (v : Ten ℝ) : Four (Four (Ten ℝ)) :=
  fun i j => (ξ i * ξ j) • v

/-- Add a Hessian spike. -/
def kick (j : Inp ℝ) (ξ : X 4) (v : Ten ℝ) :=
  j + Inp.mk 0 0 (spike ξ v) 0

lemma kick_g (j : Inp ℝ) (ξ : X 4) (v : Ten ℝ) :
    (kick j ξ v).g = j.g :=
  funext fun _ => add_zero _

lemma kick_F (t : Temporal (unpack j.g)) (ξ : X 4) (v : Ten ℝ) :
    (kick j ξ v).localF = j.localF + (sympat j.g).bil ξ ξ • v := by
  unfold Inp.localF Inp.u Inp.r
  rw [kick_g, kick, Inp.F_add_q, principal t]
  simp only [Mat.bil, Finset.sum_smul, spike, smul_smul, mul_assoc]

private def bil (ξ : X 4) : Mat 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a.bil ξ ξ
      map_add' := fun _ _ => Mat.add_bil ..
      map_smul' := fun _ _ => Mat.smul_bil .. }

/-- The change in linearized residual is a rank-one potential. -/
lemma kick_linF (t : Temporal (unpack j.g)) (ξ : X 4) (v : Ten ℝ) (δ : Inp ℝ) :
    let k := kick j ξ v
    k.linF k.u k.r δ = j.linF j.u j.r δ +
      (fderiv ℝ sympat j.g δ.g).bil ξ ξ • v := by
  have d (i : Inp ℝ) (h : Temporal (unpack i.g)) :
      HasDerivAt (fun s : ℝ => (i + s • δ).localF) (i.linF i.u i.r δ) 0 := by
    rw [← Inp.fderiv_localF (Inp.good_of_temporal h)]
    exact ((Inp.localF_cAt (Inp.good_of_temporal h)).differentiableAt (by simp)).along_line δ
  have a := ((bil ξ).hasFDerivAt.comp_hasDerivAt _
    (((smooth t).differentiableAt (by simp)).along_line δ.g)).smul_const v
  refine (d (kick j ξ v) (by rwa [kick_g])).unique
    (((d _ t).add a).congr_of_eventuallyEq ?_)
  have c : Tendsto (fun s : ℝ => j.g + s • δ.g) (𝓝 0) (𝓝 j.g) := by
    simpa using (hasDerivAt_affine j.g δ.g 0).continuousAt.tendsto
  filter_upwards [c (temporal_eventually t)] with s hs
  rw [kick, add_right_comm]
  exact kick_F (j := j + s • δ) hs ξ v

lemma kick_mass (t : Temporal (unpack j.g)) (ξ : X 4) (v : Ten ℝ) (n m : IdS) :
    -((kick j ξ v).eCoeff.low none n m) =
      -(j.eCoeff.low none n m) + (fderiv ℝ sympat j.g (Pi.single m 1)).bil ξ ξ * v n := by
  let b : Inp ℝ := Inp.mk (Pi.single m 1) 0 0 0
  have e (i : Inp ℝ) : -(i.eCoeff.low none n m) = i.linF i.u i.r b n :=
    neg_neg (i.linF i.u i.r b n)
  rw [e, e]
  exact congrFun (kick_linF t ξ v b) n

lemma add_drift (j : Inp ℝ) (q) (i : Fin 4) :
    (j + Inp.mk 0 0 q 0).eCoeff.low (some i) = j.eCoeff.low (some i) := by
  let k := j + Inp.mk 0 0 q 0
  have g : k.g = j.g := funext fun _ => add_zero _
  have p : k.p = j.p := funext fun _ => funext fun _ => add_zero _
  have a : k.a = j.a := by ext; exact add_zero _
  change k.eCoeff.low _ = _
  simp only [Inp.eCoeff, Coeff.low, mkCoeff, Inp.u, Inp.r, g, p, a]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Spike
