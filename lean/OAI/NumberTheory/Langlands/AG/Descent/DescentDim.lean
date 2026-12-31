module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Studio
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Specializing points to the right dimension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Descent

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}

/-- Closed specialization lifts within fibers. -/
class DimLift (k : Type) [Field k] [ChowBM k] : Prop where
  down {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) (x : X.Pt) :
    ∃ z, x ≤ z ∧ ptMap f z = ptMap f x ∧ iDim z = iDim (ptMap f x)

private def Tight (f : X ⟶ Y) (x : X.Pt) : Prop :=
  ∀ z, x ≤ z → ptMap f z = ptMap f x → z = x

private lemma tight_scene [Scene X] [Scene Y] (f : X ⟶ Y) (x : X.Pt) (h : Tight f x) :
    dimCl x = dimCl (ptMap f x) := by
  let y := ptMap f x
  obtain ⟨z,hz⟩ := fiber.exists_pt f y x rfl
  have dz : dimCl z = 0 := by
    refine dimCl_eq_zero.mpr fun w hw => le_of_eq ((fiber.embedding f y).injective ?_)
    rw [hz]
    apply h _ _ (fiber.maps ..)
    apply hz.symm.le.trans
    exact (Pt.le_iff.mp hw).map (continuous_ptMap _)
  have hf : LocallyFiniteExpansion f := by
    refine .of_comp (g := toPt Y) ?_ Scene.expansion.representable
    rw [Subsingleton.elim (f ≫ _) (toPt _)]
    exact Scene.expansion
  have e := hf.dimCl_formula Scene.expansion Scene.expansion y z
  rw [dz,hz,add_zero] at e
  exact e

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
include p

private lemma qp_scene [QP X] : Scene (X.perfection p) :=
  (((Studio.point k).finiteType (QP.finiteType X)).perfection p).scene

variable [ChowBM k] [ChowModelAPI k]

private lemma tight_good [Good X] [Good Y] (f : X ⟶ Y) (x : X.Pt) (h : Tight f x) :
    iDim x = iDim (ptMap f x) := by
  obtain ⟨U,qu,i,hi⟩ := good_model p X
  obtain ⟨V,qv,j,hj⟩ := good_model p Y
  have := ChowModelAPI.zariski Y
  have : Scene (U.perfection p) := qp_scene p
  have : Scene (V.perfection p) := qp_scene p
  obtain ⟨g,e⟩ := (hj.hom _).surjective (i ≫ f)
  have comm (z) : ptMap f (ptMap i z) = ptMap j (ptMap g z) := by
    rw [← ptMap_comp, ← show g ≫ j = _ from e, ptMap_comp]
  obtain ⟨t,rfl⟩ := hi.isHomeomorph.surjective x
  have ht : Tight g t := fun z hz e => hi.isHomeomorph.injective
    (h _ ((Pt.le_iff.mp hz).map (continuous_ptMap i)) (by rw [comm,comm,e]))
  have d : dimCl (ptMap i t) = dimCl t := dimCl_of_homeo hi.isHomeomorph.homeomorph t
  have c : dimCl (ptMap j (ptMap g t)) = _ := dimCl_of_homeo hj.isHomeomorph.homeomorph _
  unfold iDim
  rw [comm,d,c,tight_scene g t ht]

theorem dimLift [BMLaws (Space k)] [CycleAPI k] : DimLift k where
  down {X Y} _ _ f x := by
    have := CycleAPI.t0 X
    induction x using (measure (fun t : X.Pt => (iDim t).toNat)).wf.induction with
    | h x IH =>
      by_cases h : Tight f x
      · exact ⟨x,le_rfl,rfl,tight_good p _ _ h⟩
      unfold Tight at h
      push Not at h
      obtain ⟨z,le,e,ne⟩ := h
      have lt := iDim_lt (CycleAPI.dim_finite X) (lt_of_le_of_ne le ne.symm)
      have := iDim_nonneg z
      obtain ⟨a,ha,ea,d⟩ := IH z (show (iDim z).toNat < (iDim x).toNat by omega)
      exact ⟨a,le.trans ha,ea.trans e,d.trans (congrArg _ e)⟩

end OAI.NumberTheory.Langlands.AG.Descent
