module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coord

/-!
# Projection for a composite étale map

For j, f = pj étale with p separated, we have a canonical
coordinate projection

pull p (left f A) → left j A.

If p is also universally closed, it exhibits left f as
the (raw) pushforward of left j.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {p : Y ⟶ X} {j : Z ⟶ Y} {f : Z ⟶ X}
  (h : j ≫ p = f) (hp : SepMap p) (hj : Et j) (hf : Et f) (A : Box Z)

namespace Project

def atFiber (y) : ((left hf A).stalk (p y)).Hom ((left hj A).stalk y) :=
  DG.prodAll.lift fun t ↦ leftCoord hf A t.val
    ((atPt h _).symm.trans (congrArg (fun y ↦ p y) t.property))

theorem coord (y z) (e : j z = y) (k : f z = p y) (t) :
    leftCoord hj A z e (atFiber h hj hf A y t) = leftCoord hf A z k t :=
  rfl

theorem ins_eq (z t) :
    atFiber h hj hf A (j z) ((left hf A).castStalk (atPt h z).symm (toLeft hf A z t)) =
      toLeft hj A z t := by
  apply leftCoord_ext hj
  intro w e
  erw [coord h hj hf A _ w e (by rw [← e]; exact (atPt h _).symm), leftCoord_cast]
  by_cases q : w = z
  · subst w; rw [leftCoord_to_same, leftCoord_to_same]
  · rw [leftCoord_to_ne hf q, leftCoord_to_ne hj q]

theorem ins_ne (y z) (k : f z = p y) (ne : j z ≠ y) (t) :
    atFiber h hj hf A y ((left hf A).castStalk k (toLeft hf A z t)) = 0 := by
  apply leftCoord_ext hj
  intro w e
  have q : w ≠ z := by rintro rfl; exact ne e
  rw [coord h hj hf A _ w e (by rw [← e]; exact (atPt h _).symm),
    leftCoord_cast, leftCoord_to_ne hf q, map_zero]

include hp in
theorem passes :
    Passes (pull p (left hf A)) (left hj A) (fun y ↦ atFiber h hj hf A y) := by
  let B := pull p (left hf A)
  let P := fun ⦃U⦄ (u : U ⟶ Y) s ↦ B.Gl u s ∧
    (left hj A).Gl u (fun w ↦ atFiber h hj hf A (u w) (s w))
  have wave : Wave B.stalk P :=
    (wave_gl B).and (Wave.test (fun y ↦ (atFiber h hj hf A y).toAddMonoidHom))
  apply passes_of_loud
  suffices k : ∀ x t, ∀ y (e : x = p y),
      Heard B.stalk P y ((left hf A).castStalk e t) from fun y t ↦ k (p y) t y rfl
  refine left_ind hf _ ?_ ?_ ?_
  · exact fun _ _ _ ↦ by rw [map_zero]; exact wave.heard_zero _
  · exact fun _ _ _ r s y e ↦ by rw [map_add]; exact wave.heard_add (r y e) (s y e)
  refine A.germ_ind _ ?_
  intro U u hu s hs w y e
  have ls : (left hf A).Gl (u ≫ f) _ := (toLeft hf A).gl hs
  by_cases pos : j (u w) = y
  · subst y
    have sq : u ≫ f = (u ≫ j) ≫ p := by rw [Category.assoc, h]
    refine ⟨_,u ≫ j,_,w,rfl,hu.comp hj,⟨ls.rebase sq, ?_⟩,rfl⟩
    exact (show (left hj A).Gl (u ≫ j) _ from (toLeft hj A).gl hs).congr
      (fun _ ↦ (ins_eq ..).symm)
  · obtain ⟨V,a,b,v,hb,q,rfl,rfl⟩ := (hu.comp hf).common p e
    have r : (a ≫ u ≫ j) ≫ p = b ≫ p := by
      rw [Category.assoc, Category.assoc, h, q]
    obtain ⟨C,c⟩ := hp.eq_locus r
    have ne t : t ∈ Set.range (V.ι C.compl) ↔ j (u (a t)) ≠ b t := by
      rw [V.range_ι]
      exact (c t).not.symm
    obtain ⟨z,rfl⟩ := (ne v).mpr pos
    refine ⟨_,_,_,z,rfl,(V.op_ι C.compl).et.comp hb,
      ⟨((ls.res a).rebase q).res (V.ι C.compl), ?_⟩,rfl⟩
    exact ((left hj A).gl_zero _).congr (fun z ↦
      (ins_ne _ _ _ _ _ _ _ ((ne _).mp ⟨z,rfl⟩) _).symm)

end Project

/-- Projection to the subfamily indexed by the j-fiber. -/
def project : (pull p (left hf A)).raw (left hj A) :=
  raw.ofHom (Project.atFiber h hj hf A) (Project.passes h hp hj hf A)

theorem closed_project : (project h hp hj hf A).Closed 0 := raw.closed_ofHom ..

theorem coord_project (y z) (e : j z = y) (k : f z = p y) (t) :
    leftCoord hj A z e (project h hp hj hf A y t) = leftCoord hf A z k t :=
  rfl

theorem project_natural {A A' : Box Z} (u : A.raw A') :
    (project h hp hj hf A').comp (rp p (leftMap hf u)) =
      (leftMap hj u).comp (project h hp hj hf A) := by
  apply raw.ext'
  intro y t
  apply leftCoord_ext hj
  intro z e
  have r : f z = p y := by rw [← e]; exact (atPt h _).symm
  rw [raw.comp_apply, raw.comp_apply, DG.iHom.comp_apply, DG.iHom.comp_apply,
    coord_project _ _ _ _ _ _ _ e r, leftCoord_map, coord_project _ _ _ _ _ _ _ e r]
  exact leftCoord_map ..

theorem project_peek (x y) (e : p y = x) (z) (k : j z = y) (l : f z = x) (t) :
    leftCoord hj A z k
      (fan.coord y e ((closed_project h hp hj hf A).peek x t)) =
      leftCoord hf A z l t := by
  subst x; rfl

theorem bij_project_peek (x) :
    Function.Bijective ((closed_project h hp hj hf A).peek x) := by
  have eq z (e : f z = x) : p (j z) = x := (atPt h z).trans e
  constructor
  · intro t t' q
    apply leftCoord_ext hf
    intro z e
    rw [← project_peek h hp hj hf A _ _ (eq z e) z rfl e,
      ← project_peek h hp hj hf A _ _ (eq z e) z rfl e, q]
  · intro t
    obtain ⟨s,r⟩ := exists_leftCoord (A := A) hf
      (fun z e ↦ leftCoord hj A z rfl (fan.coord (j z) (eq z e) t))
    refine ⟨s, fan.ext (fun y e ↦ leftCoord_ext hj (fun z k ↦ ?_))⟩
    subst y
    rw [project_peek _ _ _ _ _ _ _ _ _ _ ((atPt h z).symm.trans e), r]

theorem rawCart_project (c : UC p) : RawCart p (project h hp hj hf A) :=
  rawCart_of_peek c (closed_project ..) (bij_project_peek h hp hj hf A)

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
