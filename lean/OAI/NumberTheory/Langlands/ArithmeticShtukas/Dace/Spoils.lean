module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Strong
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Press
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.ULPlan.TotalJump

/-!
# Spoils from Press
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {Ω : M} {v : JointWord a t}

def winRow (R : Row M (jointDock a t).D.Obj)
    (i : R.src ≅ cell (header v)) : Chest M v :=
  ⟨R.tgt, fun m => i.inv ≫ R.cash m, fun _ => 𝟙 _⟩

omit [GeneralizedBooleanAlgebra M] in
lemma winRow_visa (R : Row M (jointDock a t).D.Obj)
    (i : R.src ≅ cell (header v)) :
    (winRow R i).row.Visa R i.inv := by
  refine ⟨Row.isoMk i.symm (Iso.refl _) ?_, rfl⟩
  intro m
  exact Category.comp_id _

private theorem free (b : LotBatch a) (D : MintHere a) :
    D.up.map (mealMap a.U ((yd a).lamp a.recd) (.id _ b)) = 𝟙 _ := by
  have h : mealMap a.U ((yd a).lamp a.recd) (.id _ b) = aid _ := by
    unfold mealMap
    refine Eq.trans ?_ ((plank a.U ((yd a).lamp a.recd)).totalMap_aid _)
    exact ULPlan.totalMap_congr _ (.of_forall fun i => a.bow.M.fire_id i _)
  rw [h]
  exact D.up.map_id _

omit [Serre.Available] in
private lemma shorten {C E : Type} [SmallCategory C] [SmallCategory E] {X Y : C}
    (F : C ⥤ E) (i : X ≅ Y) {Z : E} (f : F.obj Y ⟶ Z) {g : Z ⟶ Z} (h : g = 𝟙 Z) :
    F.map i.inv ≫ F.map i.hom ≫ f ≫ g = f := by
  simp [h]

theorem spoils
    (h : Bear.Press (yd a) a.U t.face a.recd ρ Ω σ.Wide (vertex (header v))) :
    ∃ k : Chest M v, k.Loaded σ ρ Ω := by
  obtain ⟨R, i, h⟩ := h
  refine ⟨winRow R i, ⟨?_⟩⟩
  intro p hw D d w
  have hw' : σ.Wide ((book a t).plate (vertex (header v)) p.val).tag.width := by
    rwa [plate_width]
  obtain ⟨l, earn⟩ := h p hw'
  have k := ((winRow_visa R i).map (view D p)).comp (earn D d w)
  rw [← plate_width]
  refine ⟨(day_iff _ _).mpr l, ?_⟩
  have e := shorten (view D p) i (see w ((day_iff _ _).mpr l)).hom (free _ D)
  rw [← e]
  exact k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
