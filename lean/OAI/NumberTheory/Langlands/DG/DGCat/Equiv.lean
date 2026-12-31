module

public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.DGCat.Obj.FirstBoundary
import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Enhanced equivalences.
-/

open CategoryTheory

namespace DGCat.Obj

variable {C : DGCat.{0}} {D : DGCat} [Stable C] [Stable D] (F : Enh C D)

theorem shift_target (X Y : C.Obj) (n) (f) :
    (D.shift (F.ob Y) n).target (F.ob X) (F.first.homology n f) =
      F.h.map ((C.shift Y n).target X f) ≫ F.shiftMap n Y := by
  obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ f
  let w : n = 0 + n := by omega
  let s := C.shift Y n
  let t := D.shift (F.ob Y) n
  let a := s.postCycles X w x
  change D.π (t.postCycles _ w (F.first.cycles _ x)) = F.h.map (C.π a) ≫ _
  rw [F.h_map_π,shiftMap,← D.π_zcomp,D.π_eq_homotopic]
  change Homotopic (D.comp t.to_ (F.first x.1))
    (D.comp (D.comp t.to_ (F.first s.from_)) (F.first a.1))
  rw [D.assoc]
  have h := F.first_comp s.from_deg s.d_from a.2.2
  have e : C.comp s.from_ a.1 = x.1 := by
    change C.comp s.from_ (C.comp s.to_ x.1) = _
    rw [← C.assoc,s.left_inv,C.id_comp]
  rw [e] at h
  exact h.post t.to_deg t.d_to


theorem bijective_of_shift (X Y : C.Obj) (n)
    (h : Function.Bijective (F.h.map (X := X) (Y := (C.shift Y n).obj))) :
    Function.Bijective ((F.first (X := X) (Y := Y)).homology n) := by
  refine bijective_transfer ((C.shift Y n).target X).toEquiv
    ((D.shift (F.ob Y) n).target (F.ob X)).toEquiv
    (g := fun x => F.h.map x ≫ F.shiftMap n Y) (F.shift_target X Y n) ?_
  exact (asIso (F.shiftMap n Y)).homToEquiv.bijective.comp h

theorem qff [F.h.Full] [F.h.Faithful] : F.QFF :=
  fun X Y n => F.bijective_of_shift X Y n ⟨F.h.map_injective,F.h.map_surjective⟩

end DGCat.Obj

namespace DGCat

variable {C D : DGCat} [Stable D]

theorem Generates.of_essSurj {A : Type*} [Category* A] (F : A ⥤ D.Obj) [F.EssSurj] :
    D.Generates F.obj := by
  intro p hp h d
  exact hp.via_iso (F.objObjPreimageIso d) (h _)

theorem Generates.map [Stable C] {I : Type*} {X : I → C.Obj} (g : C.Generates X)
    {F : C.Obj ⥤ D.Obj} (h : D.Generates F.obj) (ex : Exact F) :
    D.Generates (fun i => F.obj (X i)) :=
  fun _ hp q => h hp (g (hp.comap ex) q)

theorem Obj.pre_of_isEquivalence [MoritaLaw]
    {A B : DGCat.{0}} [Stable A] [Stable B] (F : Enh A B) [F.h.IsEquivalence] :
    (F.pre D).QEquiv :=
  F.qff.pre (Generates.of_essSurj F.h) D

end DGCat
end OAI.NumberTheory.Langlands.DG
