module

public import OAI.NumberTheory.Langlands.DG.DGCat.Word
public import OAI.NumberTheory.Langlands.DG.DGCat.Weak
public import OAI.NumberTheory.Langlands.DG.ChainLift.Lift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat.Obj

open CategoryTheory

variable {C : DGCat.{0}} {D : DGCat} (F : Enh C D)

@[instance_reducible]
def liftChain : ChainLift F.h where
  app := F.first
  pi := F.h_map_π
  comp := F.first_comp

section

variable {X Y} {f : C.Z X Y} (c : C.Cone f)
  (d : D.Cone (F.first.cycles 0 f))

def cmpCone : D.Z d.obj (F.ob c.obj) :=
  d.outZ (F.first.cycles 0 c.i) (homJ F c) (deg_homJ F c) (d_homJ F c)

theorem cmpCone_q :
    Homotopic (D.comp (F.first c.q) (cmpCone F c d).1) d.q := by
  suffices Homotopic (D.comp (F.first (C.id X)) d.q)
      (D.comp (F.first c.q) (cmpCone F c d).1) by
    refine this.symm.trans ?_
    have e := (F.first_id X).pre d.d_q
    rwa [D.id_comp] at e
  refine ⟨D.comp (F.second c.q c.i.1) d.p + D.comp (homQJ F c) d.q,?_⟩
  have ds : Deg 0 (F.second c.q c.i.1) := F.second_deg c.q_deg c.i.2.1
  have s : (D.hom _ _).d (F.second c.q c.i.1) = - D.comp (F.first c.q) (F.first c.i.1) := by
    rw [F.second_relation c.q_deg,c.d_q,c.i.2.2,c.qi]; simp

  rw [map_add,D.d_comp _ ds,s,d.d_p,D.d_comp_closed _ d.d_q,d_homQJ]
  rw [show (F.first.cycles 0 f).1 = F.first f.1 from rfl]
  rw [show (cmpCone F c d).1 =
    D.comp (F.first c.i.1) d.p + D.comp (homJ F c) d.q from rfl]
  simp [D.assoc]
  abel

theorem cmpCone_boundary [Stable C] [Stable D] :
    D.π (cmpCone F c d) ≫ F.h.map c.boundary ≫ F.liftChain.cmp 1 X = d.boundary := by
  rw [Cone.boundary,Cone.boundary,F.h_map_π,ChainLift.cmp,
    ← D.π_zcomp,← D.π_zcomp,D.π_eq_homotopic]
  refine ((F.liftChain.cmp_boundary c).pre (cmpCone F c d).2.2).trans ?_
  rw [D.assoc]
  exact (cmpCone_q F c d).post (Shift.to_deg _) (Shift.d_to _)

end

variable [Stable C] [Stable D]

theorem fullTri' {X Y Z : C.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ C.S.obj X}
    (t : C.FullTri f g h) :
    D.FullTri (F.h.map f) (F.h.map g) (F.h.map h ≫ F.liftChain.cmp 1 X) := by
  have := F.liftChain.cmp_iso 1
  refine WeakTri.full_map F.h (fun X => asIso (F.liftChain.cmp 1 X))
    (fun f => F.liftChain.cmp_nat 1 f) ?_ t
  rintro X Y T _ _ h ⟨f,c,e,rfl,rfl,l⟩
  let d := D.cone (F.first.cycles 0 f)
  rw [F.h_map_π]
  refine ⟨_,_,_,D.π (cmpCone F c d) ≫ F.h.map e.hom,d.fullTri,?_,?_⟩
  · have i : D.π d.i ≫ D.π (cmpCone F c d) = D.π (F.first.cycles 0 c.i) :=
      d.π_outZ ..
    rw [← Category.assoc,i,F.h.map_comp,F.h_map_π]
  · rw [Category.assoc,← Category.assoc (F.h.map _),← F.h.map_comp,l]
    exact cmpCone_boundary F c d

end DGCat.Obj
end OAI.NumberTheory.Langlands.DG
