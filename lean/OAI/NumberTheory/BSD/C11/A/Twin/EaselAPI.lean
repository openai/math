module

public import OAI.NumberTheory.BSD.C11.A.Twin.Easel
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.BSD.Cat.LinkPreCompat
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.C11.A.Twin.PadAPI

/-!
# Easel API

The whole-path links `all` are compatible with `pre`, `sheet`, `tens`.
(For `via` and `gen` individually this holds by definition.)
Also, can peel off padding to get raw links (`viaRaw`, `allRaw`);
they're still compatible with the operations via interchange isos.

For the most part there's no need to unfold links: rely on the
relational APIs of `AddFun.Link`, even for padding (`PadAPI`).

## Copying and padding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open Obj BSD C11
variable {C D : Stage} [C.Tensor] {F : AddFun C D}
variable {X X' Y : C.Obj} {x y : D.Obj}
variable {b : Bool} {p : Padder C b}
variable {ι : Type} [Finite ι] {A : ι → C.Obj} {a : ι → D.Obj}

theorem padRaw_pre (l : (F.comp p.functor).Link X x) (e : X' ≅ₒ X) :
    (l.pre e).padRaw = l.padRaw.pre (p.functor.mapIso e) := rfl

theorem padRaw_pi
    (l : ∀ i, (F.comp p.functor).Link (A i) (a i)) :
    (pi l).padRaw = (pi (fun i => (l i).padRaw)).pre (p.functor.piIso A) := by
  symm
  apply (pre_eq ..).mpr
  apply rel_into_pi
  exact fun i => (rel_eval l i).padRaw

theorem padRaw_copy_false {p : Padder C false}
    (l : (F.comp p.functor).Link X x) (s : Sheet X) :
    (l.copy s).padRaw = l.padRaw.copy s := rfl

theorem padRaw_copy_true {p : Padder C true}
    (l : (F.comp p.functor).Link X x) (s : Sheet X) :
    (l.copy s).padRaw =
      (pi (fun _ : s.idx => l.padRaw)).pre
        ((s.repr.tens (.refl p.1)).trans (piTens _ _)) := by
  rw [copy, padRaw_pre, padRaw_pi, pre_pre]
  rfl

omit [C.Tensor] in
theorem rel_into_copy {l : F.Link X x} (s : Sheet X) {m : F.Link Y y}
    {f : Y ⟶ₒ s.obj} {g : y ⟶ₒ D.copies s.idx x}
    (h : ∀ i, m.relHom l (s.coord i ∘ₒ f) (eval _ i ∘ₒ g)) :
    m.relHom (l.copy s) f g := by
  rw [← sheet_copy]
  exact rel_to_sheet _ _ _ _ _ h

omit [C.Tensor] in
theorem rel_copy_one (l : F.Link X x) :
    (l.copy (.one X)).relIso l (.refl X) (x.copiesUnique Unit) := by
  have h := l.rel_copy_coord (.one X) ()
  rw [Sheet.coord_one_hom] at h
  exact h

variable [D.Tensor] [F.Monoidal] [C.TensorVol] {q : Padder C b}

theorem rel_pad_copy_tens (l : (F.comp p.functor).Link X x)
    (m : (F.comp q.functor).Link Y y)
    (s : Sheet X) (t : Sheet Y) :
    ((l.copy s).padTens (m.copy t)).relIso ((l.padTens m).copy (s.tens t (.refl _)))
      (.refl _) (piTensPi _ _) := by
  apply rel_into_copy
  intro i
  rw [Sheet.coord_tens]
  -- Reduce the `idx` projection for this rewrite.
  erw [eval_piTensPi (fun _ : s.idx => x) (fun _ : t.idx => y) i]
  exact (l.rel_copy_coord s i.1).padTens (m.rel_copy_coord t i.2)

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

/-! ## Whole-path links -/

namespace OAI.NumberTheory.BSD.C11.Easel

open ShaFiniteness Stage Obj
variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable {b : Bool} {E : D.Shop I} {X X' X'' Y Y' : E.M.Obj}

section
variable (e : Easel b E X) (f : Easel b E Y)

theorem all_tens : (e.tens f).all = e.all.padTens f.all :=
  e.gen.tens_comp_padTens f.gen e.via f.via

theorem all_sheet (s : Sheet X) : (e.sheet s).all = e.all.copy s :=
  e.via.comp_copy s e.gen

theorem all_pre (i : X' ≅ₒ X) : (e.pre i).all = e.all.pre i :=
  e.gen.comp_pre e.via i

theorem embed_image : Embed 1 e.image :=
  e.all.embed

theorem image_apply (U : X.Cut) : e.image U = e.gen.cut (e.via.cut U) :=
  e.gen.comp_cut e.via U

theorem image_pre (i : X' ≅ₒ X) (U : X'.Cut) :
    (e.pre i).image U = e.image (i.cut U) := by
  rw [image, all_pre, AddFun.Link.pre_cut]
  rfl

theorem image_tens (U : X.Cut) (V : Y.Cut) :
    (e.tens f).image (U ⊗ₛ V) = e.image U ⊗ₛ f.image V := by
  rw [image, all_tens]
  exact e.all.cut_padTens f.all U V

theorem image_cross (U : X.Cut) (V : Y.Cut) :
    (e.tens f).image (U.cross V) = (e.image U).cross (f.image V) := by
  rw [image, all_tens]
  exact e.all.cut_padCross f.all U V

/-! ## Precomposition -/

theorem pre_pre (i : X' ≅ₒ X) (j : X'' ≅ₒ X') :
    (e.pre i).pre j = e.pre (j.trans i) :=
  congrArg (fun v => { e with via := v : Easel b E X'' }) (e.via.pre_pre i j)

theorem pre_tens (i : X' ≅ₒ X) (j : Y' ≅ₒ Y) :
    (e.pre i).tens (f.pre j) = (e.tens f).pre (i.tens j) :=
  congrArg (fun v => { e.tens f with via := v : Easel b E (X' ⊗ₒ Y') })
    (e.via.pre_padTens f.via i j)

theorem pre_sheet (i : X' ≅ₒ X) (s : Sheet X') :
    (e.pre i).sheet s = e.sheet (s.along i) :=
  congrArg (fun v => { e.sheet (s.along i) with via := v }) (e.via.copy_along s i).symm

/-! ## Raw links -/

theorem viaRaw_pre (i : X' ≅ₒ X) :
    (e.pre i).viaRaw = e.viaRaw.pre (e.pad.functor.mapIso i) := rfl

theorem allRaw_pre (i : X' ≅ₒ X) :
    (e.pre i).allRaw = e.allRaw.pre (e.pad.functor.mapIso i) := by
  rw [allRaw, all_pre, AddFun.Link.padRaw_pre]

theorem allRaw_eq : e.allRaw = e.gen.comp e.viaRaw := rfl

end

section
variable (e : Easel false E X) (f : Easel false E Y)

theorem viaRaw_tens_false :
    (e.tens f).viaRaw = e.viaRaw.tens f.viaRaw := rfl

theorem viaRaw_sheet_false (s : Sheet X) :
    (e.sheet s).viaRaw = e.viaRaw.copy s := rfl

theorem allRaw_tens_false :
    (e.tens f).allRaw = e.allRaw.tens f.allRaw := by
  rw [allRaw, all_tens, AddFun.Link.padRaw_padTens_false]

theorem allRaw_sheet_false (s : Sheet X) :
    (e.sheet s).allRaw = e.allRaw.copy s := by
  rw [allRaw, all_sheet, AddFun.Link.padRaw_copy_false]

theorem image_apply_false (U : X.Cut) :
    e.image U = e.gen.cut (e.viaRaw.cut U) :=
  e.image_apply U

end

variable (e : Easel true E X) (f : Easel true E Y)

theorem viaRaw_tens_true :
    (e.tens f).viaRaw =
      (e.viaRaw.tens f.viaRaw).pre (interchange X Y e.pad.1 f.pad.1) := rfl

theorem viaRaw_sheet_true (s : Sheet X) :
    (e.sheet s).viaRaw =
      (AddFun.Link.pi (fun _ : s.idx => e.viaRaw)).pre
        ((s.repr.tens (.refl e.pad.1)).trans (piTens _ _)) :=
  e.via.padRaw_copy_true s

theorem allRaw_tens_true :
    (e.tens f).allRaw =
      (e.allRaw.tens f.allRaw).pre (interchange X Y e.pad.1 f.pad.1) := by
  rw [allRaw, all_tens, AddFun.Link.padRaw_padTens_true]

theorem allRaw_sheet_true (s : Sheet X) :
    (e.sheet s).allRaw =
      (AddFun.Link.pi (fun _ : s.idx => e.allRaw)).pre
        ((s.repr.tens (.refl e.pad.1)).trans (piTens _ _)) := by
  rw [allRaw, all_sheet, AddFun.Link.padRaw_copy_true]

theorem image_apply_true (U : X.Cut) :
    e.image U = e.gen.cut (e.viaRaw.cut (U ⊗ₛ ⊤)) :=
  (e.image_apply U).trans (congrArg _ (e.via.rel_cut U).padRaw_true.eq.symm)

end OAI.NumberTheory.BSD.C11.Easel
