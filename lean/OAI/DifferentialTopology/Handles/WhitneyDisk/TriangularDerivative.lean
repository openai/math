module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.LowerArc

namespace OAI

@[expose] public section

/-! Triangular derivative. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {f : ℝ → unitCircle}
def TriangularDifferential (A:complexTwoSpace→L[ℝ]complexTwoSpace)(x:unitCircle):Prop:=
 (∀ w, (A w).1 = w.1) ∧ ∀ t, A (0, t) = normalRotation x (0, t)

lemma rotateNormal_triangularDifferential (z : complexTwoSpace) (h :∀ x, SmoothAt f x) :
    TriangularDifferential (differential (rotateNormal f) z) (f z.1.re) := by
 have k := (rotateNormal_localDiffeoAt h z).smoothAt
 constructor
 · intro w
   let L := ContinuousLinearMap.fst ℝ ℂ ℂ
   have m := differential_apply_comp k (SmoothAt.lin L _) w
   change differential (⇑L) _ _ = _ at m
   erw [differential_lin L, differential_lin] at m
   exact m.symm
 intro t
 let i : ℂ → complexTwoSpace := fun r => (z.1, r)
 have m := differential_apply_comp (x := z.2) (f := i) (by unfold i; fun_prop) k t
 have v : differential i z.2 t = (0, t) := by
    dsimp [i]
    simp [differentialProc, tangentProjection_eq_id]
 rw[v] at m
 suffices differential (rotateNormal f ∘ i) z.2 t = _ from Eq.trans m.symm this
 let L := planeRotation (f z.1.re)
 change differential (fun r => (z.1, L r)) z.2 t = (0, L t)
 rw [differential_mk (by fun_prop) (SmoothAt.lin L _)]
 erw [ContinuousLinearMap.prod_apply, differential_lin]
 simp [differentialProc]

variable {x:unitCircle}{A:complexTwoSpace→L[ℝ] complexTwoSpace}
lemma TriangularDifferential.triangular_interpolation (v : TriangularDifferential A x) (s : ℝ) :
    TriangularDifferential (A+s • (normalRotation x - A)) x :=
  ⟨fun w => by
     simp [add_apply, smul_apply, sub_apply, v.1, normalRotation],
   fun t => by simp[v.2]⟩
lemma TriangularDifferential.framedCircle (v : TriangularDifferential A x) : A.IsInvertible :=
    iso_inj <| by
  suffices ∀ w, A w = 0 → w = 0 by
     exact fun a b h => sub_eq_zero.mp (this _ <|by rw [map_sub, h, sub_self])
  rintro ⟨z, t⟩ h
  have k := v.1 (z, t)
  rw[h] at k
  obtain rfl : z = 0 := k.symm
  rw[v.2] at h
  have l : planeRotation x t = 0 := congr_arg Prod.snd h
  rw [((map_eq_zero_iff _ (planeRotation_invertible _).injective).mp l)]
  rfl

lemma homotopicTo_normalRotation
   {δ r : ℝ} {F : unitCircle → unitCircle}
   (y :∀ x, straightenedBoundary r x ∈ rotationChartDomain δ)
   (c : Continuous F)
   (h : SupportedRotation δ f)
   (a :∀ x ∈ lowerArc r δ, f (axialCoordinate r x) = F x)
   (e :∀ x ∉ lowerArc r δ, F x = 1) :
   HomotopicOn (differential (localizedRotation δ f) ∘ straightenedBoundary r) (normalRotation ∘ F) univ (isomorphismLocus _ _) := by

 have p : Continuous (normalRotation ∘ F) := by
    unfold normalRotation
    change Continuous (fun x => ContinuousLinearMap.prodMapL ℝ ℂ ℂ ℂ ℂ (1, planeRotation (F x)))
    fun_prop
 change HomotopicOn _ (normalRotation ∘ F) _ (isomorphismLocus complexTwoSpace complexTwoSpace)
 refine HomotopicOn.linspace ?_ p.continuousOn (fun x _ t _ =>?_)
 · intro x _
   exact (((diffeoOn_localizedRotation h).smoothAt _ (y _)).differential_smooth.continuousAt.comp
      (f := straightenedBoundary r) (continuous_straightenedBoundary r).continuousAt).continuousWithinAt
 change ContinuousLinearMap.IsInvertible (differential (localizedRotation δ f) (straightenedBoundary r x) +
     t • (normalRotation (F x)- _))
 suffices u : TriangularDifferential (differential (localizedRotation δ f) (straightenedBoundary r x)) (F x) from (u.triangular_interpolation t).framedCircle
 by_cases m : x ∈ lowerArc r δ
 · erw [differential_congrNear (localizedRotation_at f (show straightenedBoundary r x ∈ ball 0 δ from m)),←a _ m]
   exact rotateNormal_triangularDifferential _ h.1
 erw [differential_congrNear (rotation_eq_id_near_exterior h (y _) m), e _ m]
 exact ⟨fun _ => by simp[differentialProc]; erw [tangentProjection_eq_id]; rfl,
     fun _ => by simp[differentialProc, normalRotation]; erw[tangentProjection_eq_id]; rfl⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
