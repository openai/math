module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DivisionReading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Theorem


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory Hodge
open scoped TensorProduct
variable (Y : GS ℚ) [Y.IsSemiAV] (p : Nat.Primes)
local notation "Yp" => Y.bc (algebraMap ℚ ℚ_[p])
variable [Algebra ℚ (Jet p 2)]

public lemma mem_division (v : Y.cof.ι → ℤ_[p]) (n : ℕ) (H : Y.pts (Jet p 2))
    (h : Y.mapPts (Jet.θ.restrictScalars ℚ) H =
        Y.mapPts (cpProlong p) (Y.tateCofEquiv p v n)) :
    p.val ^ n • H ∈ Y.reductionKernel (Jet.tangentIdeal p) := by
  apply Y.mem_reductionKernel_of_map_eq_zero Jet.θ.toRingHom (Jet.θ_surjective p)
    (Jet.θ.restrictScalars ℚ).comp_algebraMap
  change Y.mapPts (Jet.θ.restrictScalars ℚ) _ = 0
  rw [map_nsmul,h,← map_nsmul,Tate.pow_smul,map_zero]

private def upJet : Y.pts (Jet p 2) →+ (Yp).pts (Jet p 2) :=
  Y.map (.id _) (Subsingleton.elim ..)

omit [Y.IsSemiAV] in
private lemma up_bdd {ι : Type} (H : ι → Y.pts (Jet p 2))
    (hb : H ∈ Y.bddFamiliesOver _ _) :
    upJet Y p ∘ H ∈ (Yp).bddFamiliesOver _ _ :=
  Y.map_mem_bddFamilies (.id _) (fun c => ⟨c,fun _ h => h⟩) (Subsingleton.elim ..) hb

private lemma up_theta (v : Y.cof.ι → ℤ_[p]) (n : ℕ) (H : Y.pts (Jet p 2))
    (h : Y.mapPts (Jet.θ.restrictScalars ℚ) H =
        Y.mapPts (cpProlong p) (Y.tateCofEquiv p v n)) :
    (Yp).thetaPt (base p) (upJet Y p H) =
      (Yp).tpCp (base p) ((Y.tpCofIsoAt p p).hom v) n := by
  let t : Y.pts (Cp p) →+ (Yp).pts (Cp p) := Y.map (.id _) (Subsingleton.elim ..)
  refine Eq.trans ?_ ((congrArg t h).trans ?_)
  · refine (Y.map_map ..).trans ?_
    symm
    exact (Y.map_map ..)
  · rw [tpCp_apply]
    have hx : ((Y.tpCofIsoAt p p).hom v) n =
        Y.map (ratPlace p).prolong.toRingHom (Subsingleton.elim ..)
          (Y.tateCofEquiv p v n) := rfl
    rw [hx]
    refine (Y.map_map ..).trans ?_
    symm
    exact Y.map_map ..

variable {κ : Type} (b : Module.Basis κ ℚ Y.Lie) (k : κ)

private lemma up_delta (x : Y.reductionKernel (Jet.tangentIdeal p))
    (h : (Yp).thetaPt (base p) (upJet Y p x.val) = 0) :
    (Yp).jetDelta (base p) ((Y.lieBasisOver ℚ_[p] b).coord k) (upJet Y p x.val) =
      (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) (b.coord k) x).val := by
  rw [jetDelta_eq _ _ _ h]
  exact Y.sqCoord_bc (algebraMap ℚ ℚ_[p]) (.id _) (Subsingleton.elim ..)
    (Jet.tangentIdeal_sq p) (Jet.tangentIdeal_sq p) (fun _ h => h)
    (b.coord k) ((Y.lieBasisOver ℚ_[p] b).coord k)
    (fun w => Y.lieBasisOver_repr b w k) x

omit [Algebra ℚ (Jet p 2)] in
private lemma pair_match (q : Periods p (Y.cof.localRep p).V →ₗ[BDR p] BDR p)
    (l : Module.Dual ℚ_[p] (Y.LieOver ℚ_[p]))
    (hq : ∀ d : DR (base p) (Y.cof.localRep p).V,
      q d.val = algebraMap _ _ (l (Y.cofLieChart p (Tangent.mk (base p) _ d))))
    (v : Y.cof.ι → ℤ_[p]) :
    MatchesJet (q (Periods.pure p _ (fun i => v i)))
      ((Yp).qTate (base p) l ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoAt p p).hom v)) := by
  let e := (Y.vpCofIsoAt p p)
  let q' := q.comp (Periods.map p e.inv.hom)
  have he : ∀ d : DR (base p) ((Yp).VpRep p),
      q' d.val = algebraMap _ _
        (l ((Yp).lieChart (base p) (Tangent.mk (base p) _ d))) := by
    intro d
    refine (hq (DR.map (base p) e.inv d)).trans ?_
    rw [← Tangent.map_mk]
    have ht : Tangent.map (base p) e.hom (Tangent.map (base p) e.inv _) = _ :=
      Tangent.map_iso_pair (base p) e.symm (Tangent.mk (base p) _ d)
    exact congrArg (fun x => algebraMap _ _ (l ((Yp).lieChart (base p) x))) ht
  have hv : e.hom (fun i => v i) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoAt p p).hom v :=
    Y.vpCofIsoOver_coe p (L := ℚ_[p]) (ratPlace p).prolong v
  have h := ((Yp).hasDivision (base p)).matches ((Yp).lieComparison (base p)).isDR l q' he
    (e.hom (fun i => v i))
  rw [← hv]
  unfold q' at h
  rw [LinearMap.comp_apply,Periods.map_pure,← LinearMap.comp_apply e.inv.hom e.hom.hom,
    ← CRep.hom_comp,Iso.hom_inv_id] at h
  exact h

variable (q : Y.cof.ι → BDRPlus p)
  (hq : ∀ d : DR (base p) (Y.cof.localRep p).V,
    ∑ j, algebraMap _ (BDR p) (q j) * d.val (LinearMap.proj j) =
      algebraMap _ _ ((Y.lieBasisOver ℚ_[p] b).coord k
        (Y.cofLieChart p (Tangent.mk (base p) _ d))))

include hq

omit [Algebra ℚ (Jet p 2)] in
private lemma jet_pair (v : Y.cof.ι → ℤ_[p]) :
    (Yp).qTate (base p) ((Y.lieBasisOver ℚ_[p] b).coord k)
        ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoAt p p).hom v) =
      ∑ j, algebraMap _ _ (q j) * algebraMap _ _ (v j) := by
  let r : Periods p (Y.cof.localRep p).V →ₗ[BDR p] BDR p :=
    ∑ j, algebraMap _ (BDR p) (q j) • Periods.eval p (LinearMap.proj j)
  apply (pair_match Y p r ((Y.lieBasisOver ℚ_[p] b).coord k) (fun d => by
    simp only [r,LinearMap.sum_apply, LinearMap.smul_apply]
    exact hq d) v).unique
  refine ⟨∑ j, q j * algebraMap _ _ (v j), ?_, ?_⟩
  · simp only [map_sum,map_mul,r,LinearMap.sum_apply,LinearMap.smul_apply,
      Periods.eval_apply,Periods.pure_apply,LinearMap.proj_apply,smul_eq_mul,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (BDR p)]
    rfl
  · simp only [map_sum,map_mul, ← IsScalarTower.algebraMap_apply]

/-- **Division estimate with coefficient coordinates.**
Suppose the pairing row through period comparison for coordinate `k` is
`q`. On any bounded family of lifts `H i` of the division endpoints of
integral vectors `v i`, the displacement after multiplying back differs
from the **negative** of the jet pairing by a uniform `O(|p| ^ n)`. -/
public theorem cof_division {ι : Type} (v : ι → Y.cof.ι → ℤ_[p]) (n : ι → ℕ)
    (H : ι → Y.pts (Jet p 2)) (hb : H ∈ Y.bddFamiliesOver _ _)
    (hl : ∀ i, Y.mapPts (Jet.θ.restrictScalars ℚ) (H i) =
      Y.mapPts (cpProlong p) (Y.tateCofEquiv p (v i) (n i))) :
    ∃ C : ℝ, ∀ i,
      ‖(∑ j, algebraMap _ (Jet p 2) (q j) * algebraMap _ _ (v i j)) +
        (Y.sqLogCoord _ (Jet.tangentIdeal_sq p) (b.coord k)
          ⟨p.val ^ n i • H i,Y.mem_division p _ _ _ (hl i)⟩).val‖ ≤
          C * ‖(p : ℚ_[p])‖ ^ n i := by
  have he i := up_theta Y p (v i) (n i) (H i) (hl i)
  obtain ⟨C,hC⟩ := (Yp).qTate_error (base p) ((Y.lieBasisOver ℚ_[p] b).coord k)
    _ n _ (up_bdd Y p H hb) he
  refine ⟨C,fun i => ?_⟩
  rw [← jet_pair Y p b k q hq, ← up_delta Y p b k]
  · simpa using hC i
  · simp [he,Tate.pow_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
