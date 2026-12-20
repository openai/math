module
public import OAI.NumberTheory.BSD.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.LinkPre
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Transport of direct sum decompositions

* `l.direct m d`: image of `d : Direct X Y` along AddFun links.
* `l.relDirect m d d'`: specifies such an image, with API e.g.
  `.proj`, `.inj`, `.iso`, `.cut`, `.pull`, `.change`, `.tens`.
* `d.copies j`: taking copies.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C D E : Stage} {F : AddFun C D} {ι κ : Type} [Finite ι] [Finite κ]
variable {X X' : C.Obj} {Y Y' : ι → C.Obj}
variable {x x' : D.Obj} {y y' : ι → D.Obj}

/-- Direct sum decomposition repeated on copies. -/
def Direct.copies (d : Direct X Y) (j : Type) [Finite j] :
    Direct (C.copies j X) (fun i => C.copies j (Y i)) :=
  d.map { obj := C.copies j
          map := fun f => Hom.piMap (fun _ => f)
          map_id := fun _ => Hom.ext (fun _ => rfl)
          map_comp := fun _ _ => Hom.ext (fun _ => rfl)
          map_add := fun _ _ => Hom.ext (fun _ => rfl) }

@[simp]
lemma Direct.inj_copies (d : Direct X Y) (j : Type) [Finite j] (i) :
    (d.copies j).inj i = Hom.piMap (fun _ => d.inj i) := rfl

@[simp]
lemma Direct.proj_copies (d : Direct X Y) (j : Type) [Finite j] (i) :
    (d.copies j).proj i = Hom.piMap (fun _ => d.proj i) := rfl

namespace AddFun.Link

variable (l : F.Link X x) (m : ∀ i, F.Link (Y i) (y i))

def direct (d : Direct X Y) : Direct x y :=
  ((d.map F).change (fun i => (m i).iso)).pull l.iso.symm

def relDirect (d : Direct X Y) (d' : Direct x y) : Prop :=
  l.direct m d = d'

@[simp]
lemma inj_direct (d : Direct X Y) (i) :
    (l.direct m d).inj i = (m i).map l (d.inj i) := by
  simp only [direct, Direct.inj_pull, Iso.symm_symm]
  rfl

@[simp]
lemma proj_direct (d : Direct X Y) (i) :
    (l.direct m d).proj i = l.map (m i) (d.proj i) := rfl

lemma rel_direct (d : Direct X Y) : l.relDirect m d (l.direct m d) := rfl

variable {l m} {d : Direct X Y} {d' : Direct x y}

namespace relDirect

lemma eq (h : l.relDirect m d d') : l.direct m d = d' := h

lemma proj (h : l.relDirect m d d') (i) :
    l.relHom (m i) (d.proj i) (d'.proj i) := by
  rw [← h.eq, proj_direct]
  rfl

lemma inj (h : l.relDirect m d d') (i) :
    (m i).relHom l (d.inj i) (d'.inj i) := by
  rw [← h.eq, inj_direct]
  rfl

lemma of_proj (h : ∀ i, l.relHom (m i) (d.proj i) (d'.proj i)) :
    l.relDirect m d d' :=
  Direct.ext fun i => (l.proj_direct m d i).trans (h i).eq

lemma of_inj (h : ∀ i, (m i).relHom l (d.inj i) (d'.inj i)) :
    l.relDirect m d d' :=
  Direct.ext_inj fun i => (l.inj_direct m d i).trans (h i).eq

lemma iso (h : l.relDirect m d d') :
    l.relIso (pi m) d.iso d'.iso :=
  rel_pi h.proj

lemma cut {U : ∀ i, (Y i).Cut} {u : ∀ i, (y i).Cut} (h : l.relDirect m d d')
    (hu : ∀ i, (m i).relCut (U i) (u i)) :
    l.relCut (d.cut U) (d'.cut u) :=
  le_antisymm
    (d'.le_cut.mpr fun i =>
      (h.proj i).map_le (l.rel_cut _) (hu i) (d.map_proj_cut U i).le)
    (d'.cut_le.mpr fun i =>
      (h.inj i).map_le (hu i) (l.rel_cut _) (d.map_inj_le U i))

lemma unique {d'' : Direct x y} (h : l.relDirect m d d') (h' : l.relDirect m d d'') :
    d' = d'' :=
  h.eq.symm.trans h'.eq

lemma trans {K : AddFun D E} {z : E.Obj} {w : ι → E.Obj} {k : K.Link x z}
    {n : ∀ i, K.Link (y i) (w i)} {d'' : Direct z w}
    (h : l.relDirect m d d') (h' : k.relDirect n d' d'') :
    (k.comp l).relDirect (fun i => (n i).comp (m i)) d d'' :=
  of_proj fun i => (h.proj i).trans (h'.proj i)

lemma pull {l' : F.Link X' x'} {e : X' ≅ₒ X} {f : x' ≅ₒ x}
    (h : l.relDirect m d d') (he : l'.relIso l e f) :
    l'.relDirect m (d.pull e) (d'.pull f) :=
  of_proj fun i => (h.proj i).comp he.hom

lemma pre (h : l.relDirect m d d') (e : X' ≅ₒ X) :
    (l.pre e).relDirect m (d.pull e) d' :=
  of_proj fun i => (h.proj i).comp (l.rel_pre e).hom

lemma change {m' : ∀ i, F.Link (Y' i) (y' i)}
    {e : ∀ i, Y i ≅ₒ Y' i} {f : ∀ i, y i ≅ₒ y' i}
    (h : l.relDirect m d d') (he : ∀ i, (m i).relIso (m' i) (e i) (f i)) :
    l.relDirect m' (d.change e) (d'.change f) :=
  of_proj fun i => (he i).hom.comp (h.proj i)

lemma reindex (h : l.relDirect m d d') (e : κ ≃ ι) :
    l.relDirect (fun j => m (e j)) (d.reindex e) (d'.reindex e) :=
  of_proj fun j => h.proj (e j)

lemma copies (h : l.relDirect m d d') (j : Type) [Finite j] :
    (pi (fun _ : j => l)).relDirect (fun i => pi (fun _ : j => m i)) (d.copies j) (d'.copies j) :=
  of_proj fun i => rel_piMap (fun _ => h.proj i)

variable [C.Tensor] [D.Tensor] [F.Monoidal]

lemma tens {Z : κ → C.Obj} {z : κ → D.Obj}
    {t : Direct X' Z} {t' : Direct x' z} {k : F.Link X' x'}
    {n : ∀ j, F.Link (Z j) (z j)} (h : l.relDirect m d d') (h' : k.relDirect n t t') :
    (l.tens k).relDirect (fun i : ι × κ => (m i.1).tens (n i.2))
      (d.tens t) (d'.tens t') :=
  of_proj fun i => (h.proj i.1).tens (h'.proj i.2)

lemma tensRight (h : l.relDirect m d d') (k : F.Link X' x') :
    (l.tens k).relDirect (fun i => (m i).tens k) (d.tensRight X') (d'.tensRight x') :=
  of_proj fun i => (h.proj i).tens k.rel_id

lemma tensLeft (h : l.relDirect m d d') (k : F.Link X' x') :
    (k.tens l).relDirect (fun i => k.tens (m i)) (d.tensLeft X') (d'.tensLeft x') :=
  of_proj fun i => k.rel_id.tens (h.proj i)

end relDirect

lemma rel_direct_pi (m : ∀ i, F.Link (Y i) (y i)) :
    (pi m).relDirect m (Direct.pi Y) (Direct.pi y) :=
  .of_proj (rel_eval m)

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage
