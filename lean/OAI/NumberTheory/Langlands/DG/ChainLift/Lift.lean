module

public import OAI.NumberTheory.Langlands.DG.Boundary
public import OAI.NumberTheory.Langlands.DG.DGCat.Complete
public import OAI.NumberTheory.Langlands.DG.Chain.Homology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {C D : DGCat}

/-- A lift to complexes inducing a graded functor on cohomology. -/
structure ChainLift (F : C.Obj ⥤ D.Obj) where
  app {X Y} : Chain (C.hom X Y) (D.hom (F.obj X) (F.obj Y))
  pi {X Y} (f : C.Z X Y) : F.map (C.π f) = D.π (app.cycles 0 f)
  comp {X Y Z} {a : C.hom X Y} {b : C.hom Y Z}
    {n} (hb : Deg n b) (db : (C.hom _ _).d b = 0) (da : (C.hom _ _).d a = 0) :
    Homotopic (app (C.comp b a)) (D.comp (app b) (app a))

namespace ChainLift

variable {F : C.Obj ⥤ D.Obj} (M : ChainLift F)

theorem id (X : C.Obj) : Homotopic (M.app (C.id X)) (D.id _) :=
  D.π_eq_homotopic.mp (show D.π (M.app.cycles 0 (C.zid X)) = D.π (D.zid _) by
    rw [← M.pi,C.π_zid,D.π_zid,F.map_id])

variable [Stable C] [Stable D] (n : ℤ)

local notation "s(" X ")" => C.shift X n
local notation "t(" X ")" => D.shift (F.obj X) n

def cmpZ (X) : D.Z (F.obj (s(X)).obj) (t(X)).obj :=
  ⟨D.comp (t(X)).to_ (M.app (s(X)).from_),
    by simpa using D.comp_deg (t(X)).to_deg (M.app.deg (s(X)).from_deg),
    by
      show (D.hom _ _).d _ = 0
      rw [D.d_comp _ (t(X)).to_deg,(t(X)).d_to,M.app.d,(s(X)).d_from]; simp⟩

def cmp (X) : F.obj ((C.shiftF n).obj X) ⟶ (D.shiftF n).obj (F.obj X) :=
  D.π (M.cmpZ n X)

theorem cmp_iso (X) : IsIso (M.cmp n X) := by
  let inv : D.Z (t(X)).obj (F.obj (s(X)).obj) :=
    ⟨D.comp (M.app (s(X)).to_) (t(X)).from_,
      by simpa using D.comp_deg (M.app.deg (s(X)).to_deg) (t(X)).from_deg,
      by
        show (D.hom _ _).d _ = 0
        rw [D.d_comp _ (M.app.deg (s(X)).to_deg),M.app.d,(s(X)).d_to,(t(X)).d_from]; simp⟩
  change IsIso (D.π (M.cmpZ n X))
  refine ⟨D.π inv,?_,?_⟩
  · rw [← D.π_zcomp,← D.π_zid,D.π_eq_homotopic]
    dsimp only [DGCat.zcomp,cmpZ,inv,DGCat.zid]
    rw [D.assoc,← D.assoc (t(X)).from_,(t(X)).left_inv,D.id_comp]
    refine (M.comp (s(X)).to_deg (s(X)).d_to (s(X)).d_from).symm.trans ?_
    rw [(s(X)).right_inv]; exact M.id _
  · rw [← D.π_zcomp,← D.π_zid,D.π_eq_homotopic]
    have h := (M.comp (s(X)).from_deg (s(X)).d_from (s(X)).d_to).symm
    rw [(s(X)).left_inv] at h
    have h' := (((h.trans (M.id X)).pre (t(X)).d_from).post (t(X)).to_deg (t(X)).d_to)
    rw [D.id_comp,(t(X)).right_inv,D.assoc _ (M.app (s(X)).to_),
      ← D.assoc (t(X)).to_] at h'
    exact h'

theorem cmp_comp {X Y} (a : C.Z X (s(Y)).obj) :
    Homotopic (D.comp (M.cmpZ n Y).1 (M.app a.1))
      (D.comp (t(Y)).to_ (M.app (C.comp (s(Y)).from_ a.1))) := by
  dsimp only [cmpZ]
  rw [D.assoc]
  exact (M.comp (s(Y)).from_deg (s(Y)).d_from a.2.2).symm.post (t(Y)).to_deg (t(Y)).d_to

theorem cmp_nat {X Y} (a : X ⟶ Y) :
    F.map ((C.shiftF n).h.map a) ≫ M.cmp n Y =
      M.cmp n X ≫ (D.shiftF n).h.map (F.map a) := by
  obtain ⟨a,rfl⟩ := C.π_surjective a
  rw [Strict.h_map_π,M.pi,M.pi,Strict.h_map_π,cmp,cmp,
    ← D.π_zcomp,← D.π_zcomp,D.π_eq_homotopic]
  refine (M.cmp_comp n ((C.shiftF n).zmap a)).trans ?_
  dsimp only [DGCat.zcomp,cmpZ]
  rw [DGCat.shiftF_zmap,DGCat.shiftF_zmap,← C.assoc,(s(Y)).left_inv,C.id_comp,
    D.assoc,D.assoc,← D.assoc (t(X)).from_,(t(X)).left_inv,D.id_comp]
  exact (M.comp a.2.1 a.2.2 (s(X)).d_from).post (t(Y)).to_deg (t(Y)).d_to

theorem cmp_boundary {X Y} {a : C.Z X Y} (c : C.Cone a) :
    Homotopic
      (D.comp (M.cmpZ 1 X).1 (M.app (c.boundaryZ (C.shift X 1)).1))
      (D.comp (D.shift (F.obj X) 1).to_ (M.app c.q)) := by
  refine (M.cmp_comp 1 _).trans ?_
  dsimp only [DGCat.Cone.boundaryZ]
  rw [← C.assoc,(C.shift X 1).left_inv,C.id_comp]

end ChainLift
end OAI.NumberTheory.Langlands.DG
