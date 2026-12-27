module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.Covers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RET

/-!
# Path detectors via Riemann existence
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Analytic
open Plate

def sys {X : Type} [TopologicalSpace X] (a : X) (d m : ℕ) :
    PathSys (Image (ZMod m) d a) where
  along p v := v.trans (img _ _ p)
  along_refl _ := Image.trans_one _
  along_trans p q v := by rw [Image.img_trans, Image.trans_assoc]


public theorem exists_detector_impl {K : Type} [Field K] [IsAlgClosed K]
    (X : Sch K) [X.IsAffineCurve] (d m : ℕ) [NeZero m]
    (a : X.pts K) (e : K →+* ℂ) :
    ∃ (D : Cover X) (y : D.fiber a),
      ∀ p : SectArc X a a e, D.walk p y = y ↔ img (ZMod m) d p = 1 := by
  have := X.openLC_pt e
  let T := sys (X.geometric e a) d m
  obtain ⟨Y,f,h,j,hj⟩ := X.exists_etCover e T.proj (T.isFiniteCover_proj fun _ => inferInstance)
  let D : Cover X := ⟨Y,f,h.etale,h.finite⟩
  let change (x) : D.arch e ⁻¹' {x} ≃ T.proj ⁻¹' {x} :=
    j.toEquiv.subtypeEquiv (fun z => by change f.app e z = x ↔ (T.proj ∘ j) z = x; rw [hj])
  have k := (D.cov e).pathSys_maps T.isCoveringMap_proj continuous_id j.continuous (congrFun hj)
  rw [PathSys.comap_id] at k
  let w := (D.geom a e).trans (change _)
  obtain ⟨y,hy⟩ := w.surjective (T.fiber _ 1)
  refine ⟨D, y, fun p => ?_⟩
  have hh : w (D.walk p y) = T.isCoveringMap_proj.pathSys.along p (w y) := by
    unfold w; rw [Equiv.trans_apply,D.geom_walk]
    exact k p _
  rw [← w.injective.eq_iff,hh,hy, ← T.maps_fiber p 1, Equiv.apply_eq_iff_eq]
  change (1 : Image _ _ _ _).trans _ = 1 ↔ _
  rw [Image.one_trans]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
