module

public import OAI.NumberTheory.Langlands.BUP
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Ultralimits of charges along arrows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP.Summable
open CategoryTheory DG Filter Topology

variable {I J : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {V : UFrame J} {D : J → DGCat.{0}}
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousAdd G] [T2Space G]
  {q : ∀ i, (C i).Obj → G} (h : K.Summable q) (k : K.Valid)
include h k

theorem exec {A : DGCat.{0}} {f : ∀ i, A ⟶ C i} {F}
    (t : K.Exec f F) (X : A.Obj) :
    Tendsto (fun i => q i ((f i).obj X)) U.f (𝓝 (K.take q (F.obj X))) := by
  obtain ⟨g,r,rfl⟩ := t
  rw [(h.isCharge k).iso (DMap.objComp g K.promote X ≪≫ DMap.objMk K.q _)]
  refine (h.tendsto k _).congr' ?_
  filter_upwards [h.eventually] with i hi
  rw [← r]
  exact hi.iso (DMap.objComp g _ X ≪≫ (K.eval i).hArr.app _).symm

variable [∀ j, Stable (D j)] {L : BUP V D}

theorem via {r : I → J} {f : ∀ i, D (r i) ⟶ C i} {F}
    (t : L.Via K r f F) (X : L.pre.Obj) :
    Tendsto (fun i => q i ((f i).obj (X.1 (r i)))) U.f
      (𝓝 (K.take q (F.obj (L.ob X)))) := by
  rw [← (h.isCharge k).iso (DMap.objComp L.promote F X ≪≫ F.h.mapIso (DMap.objMk L.q X))]
  refine (h.exec k t X).congr' ?_
  filter_upwards [h.eventually] with i hi
  exact hi.iso (DMap.objComp _ (f i) X ≪≫ (f i).h.mapIso ((L.eval (r i)).hArr.app _))

end OAI.NumberTheory.Langlands.BUP.Summable
