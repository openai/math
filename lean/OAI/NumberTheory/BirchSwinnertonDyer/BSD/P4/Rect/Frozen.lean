module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open BSD.Bound

namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)

variable {A B : Plate}

/-- Physical extension by zero between rectangles. -/
def inset (h : A ≤ B) (e : A.face = B.face) : D.cell Y B ⟶ D.cell Y A :=
  (D.sight_law Y).inset h e

@[reassoc] theorem inset_act (h : A ≤ B) (e : A.face = B.face) :
    D.inset Y h e ≫ D.act Y h = 𝟙 _ :=
  (D.sight_law Y).inset_act h e

@[reassoc] theorem inset_act_off (h : A ≤ B) (e : A.face = B.face)
    {E} (k : A ≤ E) (d : Disjoint B.set E.set) :
    D.inset Y h e ≫ D.act Y k = 0 :=
  (D.sight_law Y).inset_act_off h e k d


theorem eq_inset (h : A ≤ B) (e : A.face = B.face)
    {f : D.cell Y B ⟶ D.cell Y A} (hf : f ≫ D.act Y h = 𝟙 _)
    (off : ∀ E (k : A ≤ E), A.face = E.face → Disjoint B.set E.set → f ≫ D.act Y k = 0) :
    f = D.inset Y h e :=
  (D.sight_law Y).joint_boundary h e (hf.trans (D.inset_act Y h e).symm)
    (fun E k g d ↦ (off E k g d).trans (D.inset_act_off Y h e k d).symm)

theorem map_inset {R : Type*} [Category* R] [HasZeroMorphisms R] (F : QA C ⥤ R)
    [F.PreservesZeroMorphisms]
    (x : SightLaw ((D.sight Y).post F)) (h : A ≤ B) (e : A.face = B.face) :
    F.map (D.inset Y h e) = x.inset h e := by
  refine x.joint_boundary h e ?_ ?_
  · rw [x.inset_act]
    exact (F.map_comp ..).symm.trans ((congrArg F.map (D.inset_act Y h e)).trans (F.map_id _))
  · intro E k _ d
    rw [x.inset_act_off h e k d]
    exact (F.map_comp ..).symm.trans
      ((congrArg F.map (D.inset_act_off Y h e k d)).trans (F.map_zero _ _))


end Backdrop


variable {C : Context}

abbrev payΛ (C : Context) := Log.Raw.baseChange C.R.W.aqΛ

/-- Strong AQ prices tested in Λ. -/
abbrev hard (C : Context) : TameSys (QA C) :=
  C.R.W.tameΛ.strong.pull (payΛ C)

example : (hard C).Law := inferInstance

theorem paysHard (C : Context) : C.R.W.tameA.PreservesAll (hard C) (payQ C) where
  obj := C.R.W.preserves_extend.obj
  map_all h := (C.R.W.preserves_extend.map_all h).strong

namespace Backdrop

variable {D E : Backdrop C}

/-- Isomorphism for a rise where no spectators change. -/
def riseIso (b : D ≤ E) (Y : Primary) (p : Packet) (e : D.SameOff E p.face) :
    D.K Y p ≅ E.K Y p :=
  haveI := rise_iso b Y p e
  asIso (rise b Y p)

@[simp] theorem riseIso_hom (b : D ≤ E) (Y : Primary) (p : Packet)
    (e : D.SameOff E p.face) :
    (riseIso b Y p e).hom = rise b Y p := rfl

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
