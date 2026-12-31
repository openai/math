module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Coordinate change: damping

Covariance of the pointwise damping test under time-preserving maps.
First compute the transformation of the norm matrices to first order;
`strict_one` transfers damping to the pulled-back norms given the drift
transformation, which we verify directly in `Strict.pull`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Tensor
open Raw

def pullNorm (j : Mat 4) (n : Norms) : Norms :=
  (pack (Mat.pull (unpack n.1) j), pack (Mat.pull (unpack n.2) j.inv.tp))

def pullNorms (φ : VecF) (n : X 4 → Norms) (x : X 4) : Norms :=
  pullNorm (jac φ x) (n (φ x))

lemma pullNorm_smooth {j : Mat 4} (hd : j.det ≠ 0) (n : Norms) :
    CAt ⊤ (Function.uncurry pullNorm) (j, n) := /-impl-/ by
  have h1 : CAt ⊤ Prod.fst (j, n) := contDiffAt_fst
  have h2 : CAt ⊤ Prod.snd (j, n) := contDiffAt_snd
  exact ((CAt.unpack h2.fst).pull h1).pack.prodMk
    ((CAt.unpack h2.snd).pull (h1.matInv hd).tp).pack

variable {g : TenF} {φ : VecF} {x : X 4} {n : X 4 → Norms}

-- begin internal

namespace TransportPull

/-- Gradient of a pulled-back tensor: pull by A, compose with a map
having Jacobian j. -/
private def dp (j A : Mat 4) (da : Four (Mat 4)) (m : Ten ℝ) (dm : Four (Ten ℝ))
    (i : Fin 4) : Ten ℝ :=
  pack (Mat.pull (unpack (∑ k, j k i • dm k)) A +
    (da i).tp.mm (Mat.mm (unpack m) A) + A.tp.mm (Mat.mm (unpack m) (da i)))

private lemma grad_pull {A : X 4 → Mat 4} (hφ : CAt 1 φ x) (hA : CAt 1 A x)
    (hg : CAt 1 g (φ x)) :
    grad4 (fun y => pack (Mat.pull (unpack (g (φ y))) (A y))) x =
      dp (jac φ x) (A x) (grad4 A x) (g (φ x)) (grad4 g (φ x)) := by
  have h : CAt 1 (fun y => unpack (g (φ y))) x := CAt.unpack (hg.chain hφ)
  funext i
  rw [grad4, pd_pack _ (h.pull hA).diff1, pd_pull i h.diff1 hA.diff1,
    pd_unpack, pd_comp i hg.diff1 hφ.diff1]
  rfl

private lemma strict_one {u m : Ten ℝ} {dm : Four (Ten ℝ)} {j A : Mat 4} {da : Four (Mat 4)}
    {d d' : X 4 → X 4 → X 4}
    (hd : StrictOne u m dm d) (hj : j.det ≠ 0) (ht : j 0 = dtCov) (ha : A.det ≠ 0)
    (he : ∀ ξ v, A.mv (d' ξ v) +
      (∑ i, mv (pack (Mat.pull (unpack u) j.inv.tp)) ξ i • (da i).mv v) =
      d (j.inv.tp.mv ξ) (A.mv v)) :
    StrictOne (pack (Mat.pull (unpack u) j.inv.tp)) (pack (Mat.pull (unpack m) A))
      (dp j A da m dm) d' := by
  intro ξ hn hp v hv
  let u' := pack (Mat.pull (unpack u) j.inv.tp)
  let ζ := j.inv.tp.mv ξ
  have vel : mv u ζ = j.mv (mv u' ξ) := by
    change Mat.mv (unpack u) (j.inv.tp.mv ξ) = j.mv (Mat.mv (unpack u') ξ)
    unfold u'
    rw [← pullSym_apply, unpack_pullSym, Mat.pull, Mat.tp_tp, Mat.mm_mv,
      Mat.mv_inv_mv hj, Mat.mm_mv]
  have vel0 : mv u ζ 0 = mv u' ξ 0 := by
    rw [vel, Mat.mv, ht]
    simp [dtCov, Pi.single_apply]
  have q (B : Mat 4) s w : quad (pack (Mat.pull (unpack s) B)) w = quad s (B.mv w) := by
    change Mat.bil (unpack _) w w = Mat.bil (unpack s) (B.mv w) (B.mv w)
    rw [← pullSym_apply, unpack_pullSym, Mat.pull_bil]
  rw [q] at hn
  have hnz : A.mv v ≠ 0 := fun h => hv (Mat.mv_injective ha (by simpa using h))
  have h := hd ζ hn (by rwa [vel0]) (A.mv v) hnz
  rw [vel0, ← he ξ v, gDrift, vel] at h
  rw [q]
  refine lt_of_eq_of_lt ?_ h
  change quad (gDrift u' _ ξ) v + _ = _
  ein_tensor [u', dp, quad, bil, gDrift, Mat.pull, Mat.mv, Mat.mm, Mat.tp, dotProduct]

local notation "J" => (jac φ x)

private lemma grad_norm (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0) (hn : CAt 1 n (φ x)) (i : Fin 4) :
    grad4 (pullNorms φ n) x i =
      (dp J J (grad4 (jac φ) x) (n (φ x)).1 (fun k => (grad4 n (φ x) k).1) i,
        dp J (jac φ x).inv.tp (grad4 (fun y => (jac φ y).inv.tp) x)
          (n (φ x)).2 (fun k => (grad4 n (φ x) k).2) i) := by
  have h1 : CAt 1 φ x := hφ.lower (by decide)
  have j := jac_reg (k := 1) hφ
  have j' := (j.matInv hj).tp
  have hf := (((CAt.unpack hn.fst).chain h1).pull j).pack
  have hs := (((CAt.unpack hn.snd).chain h1).pull j').pack
  have gf : grad4 (fun y => (n y).1) (φ x) = fun k => (grad4 n (φ x) k).1 :=
    funext fun k => pd_clm k (ContinuousLinearMap.fst ℝ (Ten ℝ) (Ten ℝ)) hn.diff1
  have gs : grad4 (fun y => (n y).2) (φ x) = fun k => (grad4 n (φ x) k).2 :=
    funext fun k => pd_clm k (ContinuousLinearMap.snd ℝ (Ten ℝ) (Ten ℝ)) hn.diff1
  rw [← gf, ← gs, ← grad_pull h1 j hn.fst, ← grad_pull h1 j' hn.snd]
  exact pd_prod i hf.diff1 hs.diff1

private lemma inv_pull (φ : VecF) (g : TenF) (x : X 4) :
    invTen (pullTen φ g x) =
      pack (Mat.pull (unpack (invTen (g (φ x)))) (jac φ x).inv.tp) := by
  rw [pullTen_eq, invTen_pullSym, pullSym_apply]

end TransportPull

open TransportPull

-- end internal

lemma Strict.pull {a : AuxF} {w : X 4}
    (h : Strict (g (φ x)) (a (φ x)) w (n (φ x)) (grad4 n (φ x)))
    (hn : CAt 1 n (φ x))
    (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0) (ht : jac φ x 0 = dtCov) :
    Strict (pullTen φ g x) (pullAux φ a x) ((jac φ x).tp.mv w)
      (pullNorms φ n x) (grad4 (pullNorms φ n) x) := /-impl-/ by
  have hj' : (jac φ x).inv.tp.det ≠ 0 := by rw [Mat.det_tp, Mat.det_inv]; exact inv_ne_zero hj
  have gjac (i k l) : grad4 (jac φ) x i k l = hes4 φ x i l k := pd_jac_apply hφ i k l
  constructor
  · dsimp only [pullNorms, pullNorm]
    rw [← pullSym_apply, unpack_pullSym]
    exact h.posX.pull hj
  · dsimp only [pullNorms, pullNorm]
    rw [← pullSym_apply, unpack_pullSym]
    exact h.posC.pull hj'
  · rw [inv_pull, funext (grad_norm hφ hj hn)]
    refine strict_one h.dampX hj ht hj ?_
    intro ξ v
    rw [xDrift_eq, xDrift_eq]
    ein_tensor [pullAux, aux, b, Raw.conn, pullCov, pullConn, Function.comp_apply, Parallel.act,
      Parallel.along, dotProduct, mv, bil, Mat.mv, Mat.tp, Mat.pull, Mat.mm, Mat.one, gjac]
      with [Mat.mm_inv hj, Mat.inv_mm_self hj, hes4_comm hφ]
  · rw [inv_pull, funext (grad_norm hφ hj hn)]
    refine strict_one h.dampC hj ht hj' ?_
    intro ξ v
    have dm (i : Fin 4) : grad4 (fun y => (jac φ y).inv.tp) x i =
        ((jac φ x).dInv (grad4 (jac φ) x i)).tp := by
      have j := jac_reg (k := 1) hφ
      rw [grad4, pd_tp i (j.matInv hj).diff1, pd_mat_inv i j.diff1 hj]
      rfl
    rw [cDrift_eq, cDrift_eq]
    ein_tensor [dm, Mat.dInv, pullTen, tensor, pullAux, aux, T, b, Raw.conn, pullCov, pullVec,
      pullConn, Function.comp_apply, Parallel.dual, Parallel.along, dotProduct, mv, bil,
      Mat.mv, Mat.tp, Mat.pull, Mat.mm, Mat.one, gjac]
      with [Mat.mm_inv hj, Mat.inv_mm_self hj, hes4_comm hφ]

lemma Frozen.Damped.pull {s : Frozen}
    (h : s.Damped g n (φ x))
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0) (hn : CAt 1 n (φ x))
    (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0) (ht : jac φ x 0 = dtCov) :
    (pullFrozen φ s).Damped (pullTen φ g) (pullNorms φ n) x := /-impl-/ by
  rw [Damped, C_pull hφ hj hg hd]
  exact Strict.pull h hn hφ hj ht

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
