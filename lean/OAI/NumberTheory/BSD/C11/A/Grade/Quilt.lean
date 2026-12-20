module
public import OAI.NumberTheory.BSD.Cat.Direct.Link
public import OAI.NumberTheory.BSD.Cat.InterchangeMore
public import OAI.NumberTheory.BSD.Cat.TensPiBasic
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.C11.Mural.Tens
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSq
public import OAI.NumberTheory.BSD.C11.GradeColumn.Defs

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage Obj

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable {ι κ : Type} [Finite ι] [Finite κ]

structure Socket (X Y P : C.Obj) (Z : ι → C.Obj) where
  q : ∀ i, X.Subquot (Z i)
  d : Direct Y (fun i => Z i ⊗ₒ P)

namespace Socket

variable {X X' Y Y' P P' : C.Obj} {Z : ι → C.Obj} {Z' : κ → C.Obj}
variable (s : Socket X Y P Z)

/-- Map cuts, one per cell, to a single cut of the output. -/
def plug (a : ι → X.Cut) : Y.Cut :=
  s.d.cut fun i => ((s.q i).part (a i)) ⊗ₛ ⊤

/-- Relabel cells. -/
def reindex (e : κ ≃ ι) : Socket X Y P (fun j => Z (e j)) :=
  ⟨fun j => s.q (e j), s.d.reindex e⟩

/-- Change of output by isomorphism. -/
def pull (e : Y' ≅ₒ Y) : Socket X Y' P Z :=
  ⟨s.q, s.d.pull e⟩

def copies (j : Type) [Finite j] :
    Socket (C.copies j X) (C.copies j Y) P (fun i => C.copies j (Z i)) :=
  ⟨fun i => Subquot.pi (fun _ : j => s.q i),
   (s.d.copies j).change (fun _ => (piTens _ _).symm)⟩

def tens [C.TensorFlat] (t : Socket X' Y' P' Z') :
    Socket (X ⊗ₒ X') (Y ⊗ₒ Y') (P ⊗ₒ P') (fun i : ι × κ => Z i.1 ⊗ₒ Z' i.2) :=
  ⟨fun i => (s.q i.1).tens (t.q i.2),
   (s.d.tens t.d).change (fun _ => (interchange _ _ _ _).symm)⟩

theorem ext {s s' : Socket X Y P Z} (hq : ∀ i, s.q i = s'.q i) (hd : s.d = s'.d) :
    s = s' := by
  have := funext hq
  cases s; cases s'; cases this; cases hd; rfl

/-! ## Pushforward -/

variable {F : AddFun C D} [F.Exact] [F.Monoidal]
variable {x x' y y' p p' : D.Obj} {z : ι → D.Obj} {z' : κ → D.Obj}

def map (l : F.Link X x) (m : F.Link Y y)
    (k : F.Link P p) (r : ∀ i, F.Link (Z i) (z i)) : Socket x y p z :=
  ⟨fun i => l.subquot (r i) (s.q i),
   m.direct (fun i => (r i).tens k) s.d⟩

structure Rel (s : Socket X Y P Z) (t : Socket x y p z)
    (l : F.Link X x) (m : F.Link Y y)
    (k : F.Link P p) (r : ∀ i, F.Link (Z i) (z i)) : Prop where
  q : ∀ i, l.relSubquot (r i) (s.q i) (t.q i)
  d : m.relDirect (fun i => (r i).tens k) s.d t.d

lemma rel_map (l : F.Link X x) (m : F.Link Y y)
    (k : F.Link P p) (r : ∀ i, F.Link (Z i) (z i)) :
    s.Rel (s.map l m k r) l m k r :=
  ⟨fun _ => rfl, rfl⟩

namespace Rel
variable {s} {l : F.Link X x} {m : F.Link Y y}
    {k : F.Link P p} {r : ∀ i, F.Link (Z i) (z i)}
    {t : Socket x y p z}
variable (h : s.Rel t l m k r)
include h

lemma eq : s.map l m k r = t := ext (fun i => h.q i) h.d.eq

lemma plug {a : ι → X.Cut} {b : ι → x.Cut} (ha : ∀ i, l.relCut (a i) (b i)) :
    m.relCut (s.plug a) (t.plug b) :=
  h.d.cut (fun i => ((h.q i).part (ha i)).tens k.rel_top)

lemma reindex (e : κ ≃ ι) :
    (s.reindex e).Rel (t.reindex e) l m k (fun j => r (e j)) :=
  ⟨fun j => h.q (e j), h.d.reindex e⟩

lemma pre (e : Y' ≅ₒ Y) : (s.pull e).Rel t l (m.pre e) k r :=
  ⟨h.q, h.d.pre e⟩

lemma copies (j : Type) [Finite j] :
    (s.copies j).Rel (t.copies j) (.pi fun _ => l) (.pi fun _ => m) k
      (fun i => .pi fun _ => r i) :=
  ⟨fun i => AddFun.Link.rel_subquot_pi (fun _ : j => h.q i),
   (h.d.copies j).change (fun i =>
      (AddFun.Link.rel_piTens (fun _ : j => r i) k).symm)⟩

lemma tens [C.TensorFlat] [D.TensorFlat]
    {s' : Socket X' Y' P' Z'} {t' : Socket x' y' p' z'}
    {l' : F.Link X' x'} {m' : F.Link Y' y'}
    {k' : F.Link P' p'} {r' : ∀ j, F.Link (Z' j) (z' j)}
    (h' : s'.Rel t' l' m' k' r') :
    (s.tens s').Rel (t.tens t') (l.tens l') (m.tens m') (k.tens k')
      (fun i => (r i.1).tens (r' i.2)) :=
  ⟨fun i => ((h.q i.1).incl.tens (h'.q i.2).incl).ofSpan
      ((h.q i.1).proj.tens (h'.q i.2).proj) _ _,
   (h.d.tens h'.d).change (fun i =>
      (AddFun.Link.rel_interchange (r i.1) (r' i.2) k k').symm)⟩

end Rel

end Socket
end OAI.NumberTheory.BSD.C11

/-!
# Frames of cell decompositions

Using explicit cell spans as well as decomposition into a direct sum,
`Quilt` presents the cell objects as upper-then-quotient subquotients
of the original. It is compatible with the tensor product decomposition,
and with lifting to columns. Its padded socket is the input to direct
transport, e.g. to the realization stage.
-/

namespace OAI.NumberTheory.BSD.Mural
open ShaFiniteness Stage Obj C11

variable {C : Stage} {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
variable {X X' Y Y' : C.Obj} {m : Mural ι X Y} {Z : ι → C.Obj}

structure Quilt (m : Mural ι X Y) (Z : ι → C.Obj) where
  q : ∀ i, X.Subquot (Z i)
  d : Direct Y Z
  ink (i : ι) (x : X) (y : Y) :
    m.Ink i x y ↔ ∃ z, (q i).r x z ∧ d.inj i z = y

def quilt (m : Mural ι X Y) : m.Quilt m.net.cell where
  q i := .interval _ _
  d := .ofIso m.iso.symm
  ink i x y := by
    simp only [Subquot.r_interval]
    classical
    simp only [Direct.ofIso, Direct.inj_pull, Direct.inj_pi, Iso.symm_symm]
    constructor
    · rintro ⟨t,rfl,rfl⟩
      exact ⟨_,⟨t,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl,rfl⟩,rfl⟩
      exact ⟨t,rfl,rfl⟩

namespace Quilt
variable (k : m.Quilt Z)

lemma hi (i : ι) : (k.q i).pull ⊤ = m.net.hi i := by
  ext x
  simp only [Subquot.mem_pull, ← m.dom_ink, k.ink]
  exact ⟨by rintro ⟨z,h,_⟩; exact ⟨_,z,h,rfl⟩,
    by rintro ⟨_,z,h,_⟩; exact ⟨z,h,trivial⟩⟩

lemma lo (i : ι) : (k.q i).pull ⊥ = m.net.lo i := by
  ext x
  rw [Subquot.mem_pull, ← m.ker_ink, k.ink]
  simp [(map_eq_zero_iff _ (k.d.injective_inj i))]

lemma presents (i : ι) :
    m.Presents i (k.q i).incl (k.d.inj i ∘ₒ (k.q i).proj) where
  marks s := (k.ink ..).mpr ⟨_,((k.q i).canonical.iff ..).mpr ⟨s,rfl,rfl⟩,rfl⟩
  dom := by
    rw [← k.hi]
    exact (k.q i).canonical.pull_top.symm

lemma pack [C.Full] (a : m.net.Gr) :
    m.pack a = k.d.cut (fun i => (k.q i).part (a i)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [Mural.pack, iSup_le_iff, Direct.cut_le]
  refine forall_congr' fun i => ?_
  rw [(k.presents i).apply_eq, Hom.comp_map]
  rfl

def reindex {n : Mural κ X Y} (e : κ ≃o ι)
    (h : n.Matches m e (.refl _) (.refl _)) :
    n.Quilt (fun j => Z (e j)) where
  q j := k.q (e j)
  d := k.d.reindex e.toEquiv
  ink _ _ _ := (h.ink_iff ..).symm.trans (k.ink ..)

/-- Lift to columns: plain input copies (sufficient here),
framed output copies on any sheet. -/
def sheet (t : Sheet Y) {n}
    (h : m.Columns (.copies _ t.idx) t (.refl _) n) :
    n.Quilt (fun i => C.copies t.idx (Z i)) where
  q i := .pi fun _ => k.q i
  d := (k.d.copies t.idx).pull t.repr
  ink i x y := by
    rw [h]
    constructor
    · intro h
      choose z hz he using fun j => (k.ink ..).mp (h j)
      refine ⟨z,hz,t.repr.injective ?_⟩
      rw [Direct.inj_pull, Hom.comp_apply, Iso.hom_apply, Iso.apply_symm_apply]
      exact funext he
    · rintro ⟨z,hz,rfl⟩ j
      apply (k.ink ..).mpr
      refine ⟨z j,hz j,?_⟩
      rw [Sheet.coord, Direct.inj_pull]
      simp [Iso.hom_apply]

private lemma ink_of_presents {i} (q : X.Subquot (Z i)) (d : Direct Y Z) {W : C.Obj}
    {a : W ⟶ₒ X} {b : W ⟶ₒ Z i} (hq : q.Span a b)
    (hp : m.Presents i a (d.inj i ∘ₒ b)) (x : X) (y : Y) :
    m.Ink i x y ↔ ∃ z, q.r x z ∧ d.inj i z = y := by
  rw [hp.ink_iff]
  simp only [hq.iff]
  exact ⟨by rintro ⟨t,rfl,rfl⟩; exact ⟨_,⟨t,rfl,rfl⟩,rfl⟩,
    by rintro ⟨_,⟨t,rfl,rfl⟩,rfl⟩; exact ⟨t,rfl,rfl⟩⟩

variable [C.Tensor]
variable {Z' : κ → C.Obj} {m' : Mural κ X' Y'}

def tens [C.TensorFlat] (k' : m'.Quilt Z') :
    (m.tens m').Quilt (fun i => Z i.1 ⊗ₒ Z' i.2) where
  q i := (k.q i.1).tens (k'.q i.2)
  d := k.d.tens k'.d
  ink i := by
    rcases i with ⟨i,j⟩
    refine ink_of_presents (i := (i,j)) (m := m.tens m')
      ((k.q i).tens (k'.q j)) (k.d.tens k'.d) ((k.q i).canonical.tens (k'.q j).canonical) ?_
    rw [Direct.inj_tens, ← Hom.tens_comp]
    exact (k.presents i).tens (k'.presents j)

variable (P : C.Obj)

def socket : Socket X (Y ⊗ₒ P) P Z :=
  ⟨k.q, k.d.tensRight P⟩

lemma plug [C.Full] (a : m.net.Gr) :
    (k.socket P).plug (fun i => a i) = m.pack a ⊗ₛ ⊤ := by
  simp only [Socket.plug, socket, Direct.tensRight]
  rw [k.pack]
  simpa only [tensRight_cut] using
    k.d.cut_map P.tensRight (fun i => (k.q i).part (a i))

lemma socket_reindex {n : Mural κ X Y} (e : κ ≃o ι)
    (h : n.Matches m e (.refl _) (.refl _)) :
    (k.reindex e h).socket P = (k.socket P).reindex e.toEquiv := rfl

omit [C.Tensor] in
private lemma cancel {A B D : C.Obj} (e : A ≅ₒ B) (f : D ⟶ₒ A) :
    e.symm.hom ∘ₒ e.hom ∘ₒ f = f :=
  Hom.ext fun x => e.symm_apply_apply (f x)

lemma socket_tens [C.TensorFlat] (k' : m'.Quilt Z') (P' : C.Obj) :
    (k.tens k').socket (P ⊗ₒ P') =
      ((k.socket P).tens (k'.socket P')).pull (interchange _ _ _ _) := by
  refine Socket.ext (fun _ => rfl) (Direct.ext fun i => ?_)
  simp only [socket, tens, Socket.pull, Socket.tens, Direct.proj_tensRight,
    Direct.proj_tens, Direct.proj_pull, Direct.proj_change]
  rw [← id_tens_id, Hom.assoc]
  rw [← (interchange_sq (k.d.proj i.1) (k'.d.proj i.2) P.id P'.id).w]
  rw [cancel]

lemma socket_sheet (t : Sheet Y) {n}
    (h : m.Columns (.copies _ t.idx) t (.refl _) n) :
    (k.sheet t h).socket P =
      ((k.socket P).copies t.idx).pull
        ((t.repr.tens (.refl P)).trans (piTens _ _)) := by
  refine Socket.ext (fun _ => rfl) (Direct.ext fun i => ?_)
  simp only [socket, sheet, Socket.pull, Socket.copies, Direct.proj_tensRight,
    Direct.proj_copies, Direct.proj_pull, Direct.proj_change, Iso.trans_hom]
  rw [Hom.assoc,
    ← (piTens_sq (fun _ : t.idx => k.d.proj i) P.id).w_assoc]
  rw [cancel]
  simp

end Quilt
end OAI.NumberTheory.BSD.Mural
