module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalCommandsAsSolidHarmonics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-!
# Zonal command evaluation

Zonal harmonic commands of all degrees simultaneously form the
harmonic jet `zjet`. Evaluation of potential uses `zpot`.
Evaluation of velocity realizes the stream function built from
`zon` (`ceval_zjet_horizontal`, `ceval_zjet_vertical`):
in coordinates (transverse radius squared / 2, height), velocity
is the Hamiltonian vector field. No swirl. These identities hold
at every point, not just limited points.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField
open scoped FastNormed FastVector FastCol

variable [Scale] {b : ℕ}

/-- Cartesian to meridian coordinates, dropping azimuth. -/
def cyl (x : AsymptoticVector3) : 𝓡 × 𝓡 := (((x 0) ^ 2 + (x 1) ^ 2) / 2, x 2)

def zgrad (k : ℕ) (x : AsymptoticVector3) : AsymptoticVector3 := fun i =>
  if i = 2 then fderiv 𝓡 (zpot 𝓡 k).eval (cyl x) (0, 1)
  else x i * fderiv 𝓡 (zpot 𝓡 k).eval (cyl x) (1, 0)

theorem represents_cyl {x : AsymptoticVector3} {v : ℕ → R3} (h : VRep v x) :
    Represents (fun n => cylReal (v n)) (cyl x) :=
  ((((h 0).pow 2).add ((h 1).pow 2)).div repTwo (by norm_num)).prod (h 2)

variable [HarmTheory]

section

omit [Scale] in
theorem potential_zunit (i : Fin (b + 1)) (x : R3) :
    (zunit i).potential x = zscalar i.val x := by
  rw [VJet.potential_eq_sum, Finset.sum_eq_single i]
  · rw [zunit, Pi.single_eq_same, zsolid_eval]
  · intro j _ hj
    rw [zunit, Pi.single_eq_of_ne hj]
    simp [Solid.eval]
  · simp

variable [HarmColAlgebra]

theorem cpotential_zunit (i : Fin (b + 1)) (x : AsymptoticVector3) :
    VJet.cpotential (fixed (zunit i)) x = (zpot 𝓡 i.val).eval (cyl x) := by
  obtain ⟨v, h⟩ := VRep.exists_rep x
  apply (VJet.represents_cpotential (represents_fixed (zunit i)) h).eq
  simp only [potential_zunit]
  exact Bin.represents_eval (represents_zpot _) (represents_cyl h)

theorem cpotential_zjet (c : Fin (b + 1) → 𝓡) (x : AsymptoticVector3) :
    VJet.cpotential (zjet c) x = ∑ i, c i * (zpot 𝓡 i.val).eval (cyl x) := by
  let L := AddMonoidHom.mk'
    (fun j : Col (VJet b) => VJet.cpotential j x)
    (fun j k => VJet.cpotential_add j k x)
  change L (∑ _, _) = _
  simp [L, VJet.cpotential_smul, cpotential_zunit]

end

variable [HarmCol]

theorem ceval_zunit (i : Fin (b + 1)) (x : AsymptoticVector3) :
    VJet.ceval (fixed (zunit i)) x = zgrad i.val x := by
  obtain ⟨v, h⟩ := VRep.exists_rep x
  apply (VJet.represents_ceval (represents_fixed (zunit i)) h).eq
  intro j
  simp only [zunit, VJet.eval_single, zsolid_grad, zgrad]
  split
  · exact Bin.represents_fderiv_eval (represents_zpot _)
      (represents_cyl h) (Represents.zero.prod Represents.one)
  · exact (h j).mul (Bin.represents_fderiv_eval (represents_zpot _)
      (represents_cyl h) (Represents.one.prod Represents.zero))

theorem ceval_zjet (c : Fin (b + 1) → 𝓡) (x : AsymptoticVector3) :
    VJet.ceval (zjet c) x = ∑ i, c i • zgrad i.val x := by
  let L := AddMonoidHom.mk' (fun j : Col (VJet b) => VJet.ceval j x)
    (fun j k => VJet.ceval_add j k x)
  change L (∑ _, _) = _
  simp [L, VJet.ceval_smul, ceval_zunit]

variable (c : Fin (b + 1) → 𝓡)

section

omit [HarmTheory] [HarmCol]

theorem fieldPoly_eval : (Avg.fieldPoly c).eval =
    fun x => ∑ i, c i * (zon 𝓡 i.val).eval x := by
  ext x
  exact Finset.sum_congr rfl fun i _ => (zon 𝓡 i.val).eval_smul (c i) x

theorem fieldPoly_eval_smul (a : 𝓡) (c : Fin (b + 1) → 𝓡) :
    (Avg.fieldPoly (a • c)).eval = fun x => a * (Avg.fieldPoly c).eval x := by
  simp [fieldPoly_eval, Finset.mul_sum, mul_assoc]

private theorem dsum {p : Fin (b + 1) → 𝓡 × 𝓡 → 𝓡} (x v : 𝓡 × 𝓡)
    (h : ∀ i, DifferentiableAt 𝓡 (p i) x) :
    fderiv 𝓡 (fun y => ∑ i, c i * p i y) x v = ∑ i, c i * fderiv 𝓡 (p i) x v := by
  rw [fderiv_fun_sum (fun i _ => (h i).const_mul (c i)), sum_apply]
  simp [fderiv_const_mul, h]

end

theorem ceval_zjet_horizontal {i : Fin 3} (hi : i ≠ 2) (x : AsymptoticVector3) :
    VJet.ceval (zjet c) x i =
      -(fderiv 𝓡 (Avg.fieldPoly c).eval (cyl x) (0, 1)) / 2 * x i := by
  rw [ceval_zjet, fieldPoly_eval, dsum _ _ _ (fun i => (zon 𝓡 i.val).diff _),
    ← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zgrad, hi, zpot_radial]
  ring

theorem ceval_zjet_vertical (x : AsymptoticVector3) :
    VJet.ceval (zjet c) x 2 = fderiv 𝓡 (Avg.fieldPoly c).stream (cyl x) (1, 0) := by
  have he : (Avg.fieldPoly c).stream =
      fun y => ∑ k, c k * (y.1 * (zon 𝓡 k.val).eval y) := by
    ext y
    simp [PolyB.stream, fieldPoly_eval, Finset.mul_sum, mul_left_comm]
  rw [ceval_zjet, he, dsum]
  · simp [zgrad, zpot_axial]
  · exact fun i => differentiableAt_fst.mul ((zon 𝓡 i.val).diff _)

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
