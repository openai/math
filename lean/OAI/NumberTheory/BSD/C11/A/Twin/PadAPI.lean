module

public import OAI.NumberTheory.BSD.C11.A.Twin.Padder
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.LinkPreCompat
import OAI.NumberTheory.BSD.Cat.SquareTensor
import OAI.NumberTheory.BSD.Cat.InterchangeMore

/-!
# Padding with monoidal functors

See `Padder` for the definitions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open Obj BSD.C11
variable {C D E : Stage} [C.Tensor]
variable {b : Bool} {p q : Padder C b}
variable {F : AddFun C D}
variable {X X' Y Y' : C.Obj} {x x' y y' : D.Obj}
variable (l : (F.comp p.functor).Link X x) (l' : (F.comp p.functor).Link X' x')
variable (m : (F.comp q.functor).Link Y y) (m' : (F.comp q.functor).Link Y' y')

theorem padRaw_comp_root :
    l.padRaw.comp (p.functor.root X) = l := by
  apply Link.ext
  simp only [comp_iso, root_iso, AddFun.mapIso_refl, Iso.refl_trans]
  exact rfl

theorem padRaw_map (f : X ⟶ₒ X') :
    l.padRaw.map l'.padRaw (p.functor.map f) = l.map l' f := rfl

theorem padRaw_cut [F.RExact] (U : X.Cut) :
    l.padRaw.cut (p.functor.cut U) = l.cut U := by
  let k := (F.comp p.functor).root U.sub
  rw [AddFun.cut, l.padRaw.cut_range k.padRaw, padRaw_map]
  exact (l.cut_eq_map_incl k).symm

section
variable {l l'}

theorem relHom.padRaw {f : X ⟶ₒ X'} {g : x ⟶ₒ x'} (h : l.relHom l' f g) :
    l.padRaw.relHom l'.padRaw (p.functor.map f) g := h

theorem relIso.padRaw {f : X ≅ₒ X'} {g : x ≅ₒ x'} (h : l.relIso l' f g) :
    l.padRaw.relIso l'.padRaw (p.functor.mapIso f) g := h

theorem relCut.padRaw [F.RExact] {U : X.Cut} {u : x.Cut} (h : l.relCut U u) :
    l.padRaw.relCut (p.functor.cut U) u := (l.padRaw_cut U).trans h

theorem relHom.padRaw_true {p : Padder C true}
    {l : (F.comp p.functor).Link X x} {l' : (F.comp p.functor).Link X' x'}
    {f : X ⟶ₒ X'} {g : x ⟶ₒ x'} (h : l.relHom l' f g) :
    l.padRaw.relHom l'.padRaw (f ⊗ₕ p.1.id) g := h

theorem relCut.padRaw_true [F.RExact] {p : Padder C true}
    {l : (F.comp p.functor).Link X x} {U : X.Cut} {u : x.Cut} (h : l.relCut U u) :
    l.padRaw.relCut (U ⊗ₛ ⊤) u := by
  rw [← tensRight_cut]
  exact h.padRaw

end

variable {K : AddFun D E} {xx yy : E.Obj}

/-- Keep inference of the composite in the form `_.comp p.functor`. -/
abbrev padComp (k : K.Link x xx) (l : (F.comp p.functor).Link X x) :
    ((K.comp F).comp p.functor).Link X xx := k.comp l

theorem padRaw_comp (k : K.Link x xx) :
    (k.padComp l).padRaw = k.comp l.padRaw := rfl

theorem padRaw_inj {l l' : (F.comp p.functor).Link X x} :
    l.padRaw = l'.padRaw ↔ l = l' := by
  constructor
  · intro h
    calc
      _ = l.padRaw.comp (p.functor.root X) := l.padRaw_comp_root.symm
      _ = l'.padRaw.comp (p.functor.root X) := by rw [h]
      _ = _ := l'.padRaw_comp_root
  · rintro rfl; rfl

variable [D.Tensor] [F.Monoidal] [C.TensorVol]

theorem padRaw_padTens_true {p q : Padder C true}
    (l : (F.comp p.functor).Link X x) (m : (F.comp q.functor).Link Y y) :
    (l.padTens m).padRaw = (l.padRaw.tens m.padRaw).pre (interchange X Y p.1 q.1) := rfl

theorem padRaw_padTens_false {p q : Padder C false}
    (l : (F.comp p.functor).Link X x) (m : (F.comp q.functor).Link Y y) :
    (l.padTens m).padRaw = l.padRaw.tens m.padRaw := rfl

theorem rel_padTens_interchange {p q : Padder C true}
    (l : (F.comp p.functor).Link X x) (m : (F.comp q.functor).Link Y y) :
    (l.padTens m).padRaw.relIso (l.padRaw.tens m.padRaw)
      (interchange X Y p.1 q.1) (.refl _) := rel_pre _ _

theorem tens_comp_padTens [E.Tensor] [K.Monoidal]
    (k : K.Link x xx) (j : K.Link y yy)
    (l : (F.comp p.functor).Link X x) (m : (F.comp q.functor).Link Y y) :
    (k.tens j).padComp (l.padTens m) = (k.padComp l).padTens (j.padComp m) := by
  apply padRaw_inj.mp
  cases b
  · exact tens_comp k j l.padRaw m.padRaw
  · rw [padRaw_comp, padRaw_padTens_true, padRaw_padTens_true, padRaw_comp, padRaw_comp,
      comp_pre, tens_comp]

section
variable {l l' m m'}

theorem relHom.padTens {f : X ⟶ₒ X'} {g : x ⟶ₒ x'} {f' : Y ⟶ₒ Y'} {g' : y ⟶ₒ y'}
    (h : l.relHom l' f g) (h' : m.relHom m' f' g') :
    (l.padTens m).relHom (l'.padTens m') (f ⊗ₕ f') (g ⊗ₕ g') := by
  cases b
  · exact h.padRaw.tens h'.padRaw
  · change (l.padTens m).padRaw.relHom (l'.padTens m').padRaw
      ((f ⊗ₕ f') ⊗ₕ (p.1 ⊗ₒ q.1).id) (g ⊗ₕ g')
    rw [padRaw_padTens_true, padRaw_padTens_true]
    apply (h.padRaw_true.tens h'.padRaw_true).pre
    rw [← id_tens_id]
    exact interchange_nat ..

theorem relIso.padTens {f : X ≅ₒ X'} {g : x ≅ₒ x'} {f' : Y ≅ₒ Y'} {g' : y ≅ₒ y'}
    (h : l.relIso l' f g) (h' : m.relIso m' f' g') :
    (l.padTens m).relIso (l'.padTens m') (f.tens f') (g.tens g') :=
  h.hom.padTens h'.hom

-- Exactness used here only for preservation of ranges.
theorem relCut.padTens [C.TensorFlat] [F.Exact]
    {U : X.Cut} {u : x.Cut} {V : Y.Cut} {v : y.Cut}
    (h : l.relCut U u) (k : m.relCut V v) :
    (l.padTens m).relCut (U ⊗ₛ V) (u ⊗ₛ v) := by
  let a := (F.comp p.functor).root U.sub
  let b' := (F.comp q.functor).root V.sub
  rw [← h.eq, ← k.eq, l.cut_eq_map_incl a, m.cut_eq_map_incl b', ← Hom.range_tens]
  exact ((a.rel_map l U.incl).padTens (b'.rel_map m V.incl)).range

theorem relCut.padCross [C.TensorFlat] [F.Exact]
    {U : X.Cut} {u : x.Cut} {V : Y.Cut} {v : y.Cut}
    (h : l.relCut U u) (k : m.relCut V v) :
    (l.padTens m).relCut (U.cross V) (u.cross v) :=
  (h.padTens m.rel_top).sup (l.rel_top.padTens k)

end

theorem map_padTens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (l.padTens m).map (l'.padTens m') (f ⊗ₕ g) = l.map l' f ⊗ₕ m.map m' g :=
  ((l.rel_map l' f).padTens (m.rel_map m' g)).eq

theorem cut_padTens [C.TensorFlat] [F.Exact] (U : X.Cut) (V : Y.Cut) :
    (l.padTens m).cut (U ⊗ₛ V) = l.cut U ⊗ₛ m.cut V :=
  ((l.rel_cut U).padTens (m.rel_cut V)).eq

theorem cut_padCross [C.TensorFlat] [F.Exact] (U : X.Cut) (V : Y.Cut) :
    (l.padTens m).cut (U.cross V) = (l.cut U).cross (m.cut V) :=
  ((l.rel_cut U).padCross (m.rel_cut V)).eq

theorem pre_padTens (a : X' ≅ₒ X) (a' : Y' ≅ₒ Y) :
    (l.pre a).padTens (m.pre a') = (l.padTens m).pre (a.tens a') := by
  symm
  apply (pre_eq ..).mpr
  simpa only [Iso.refl_tens_refl] using (l.rel_pre a).padTens (m.rel_pre a')

theorem relink_padTens (a : x ≅ₒ x') (a' : y ≅ₒ y') :
    (l.relink a).padTens (m.relink a') = (l.padTens m).relink (a.tens a') := by
  apply (eq_relink ..).mpr
  simpa only [Iso.refl_tens_refl] using (l.rel_relink a).padTens (m.rel_relink a')

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
