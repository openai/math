module

public import OAI.NumberTheory.BSD.C09.Chart.Column
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Sheets along transport

A Page gives sheets (copies of one letter, up to specified isomorphism)
for stages indexed by `I` and for one limit stage, all with the
same index set `idx` of copies. Given transport with a link on the
letter, we get a link on the page. We give transfer rules and coherence,
using the coordinate maps.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {I : Type*} {C : I → Stage} {D : Stage}
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}

namespace OAI.NumberTheory.BSD

/-- Sheets on stages and on limit with a shared index set. -/
structure Page (X : ∀ i, (C i).Obj) (x : D.Obj) where
  idx : Type
  [finite : Finite idx]
  hiObj (i : I) : (C i).Obj
  loObj : D.Obj
  hiRepr (i : I) : hiObj i ≅ₒ (C i).copies idx (X i)
  loRepr : loObj ≅ₒ D.copies idx x

attribute [instance] Page.finite

/-- Extend limit sheet canonically to stages. -/
@[implicit_reducible]
def Sheet.page (X : ∀ i, (C i).Obj) (s : Sheet x) : Page X x where
  idx := s.idx
  hiObj i := (C i).copies s.idx (X i)
  loObj := s.obj
  hiRepr _ := .refl _
  loRepr := s.repr

namespace Page

section
variable (X x)

/-- Use copies presentation on both levels. -/
@[implicit_reducible]
def copies (ι : Type) [Finite ι] : Page X x :=
  Sheet.page X (Sheet.copies x ι)

@[implicit_reducible]
def one : Page X x where
  idx := Unit
  finite := inferInstance
  hiObj i := X i
  loObj := x
  hiRepr i := (Sheet.one (X i)).repr
  loRepr := (Sheet.one x).repr

end

variable (s t : Page X x)

/-- Sheet at stage. -/
abbrev hi (i : I) : Sheet (X i) where
  idx := s.idx
  obj := s.hiObj i
  repr := s.hiRepr i

/-- Sheet at limit. -/
abbrev lo : Sheet x where
  idx := s.idx
  obj := s.loObj
  repr := s.loRepr

@[implicit_reducible]
def pair : Page X x where
  idx := s.idx ⊕ t.idx
  finite := inferInstance
  hiObj i := s.hiObj i ×ₒ t.hiObj i
  loObj := s.loObj ×ₒ t.loObj
  hiRepr i := ((s.hi i).pair (t.hi i)).repr
  loRepr := (s.lo.pair t.lo).repr

@[implicit_reducible]
def along (e : ∀ i, X i ≅ₒ Y i) (p : x ≅ₒ y) : Page Y y where
  idx := s.idx
  finite := inferInstance
  hiObj := s.hiObj
  loObj := s.loObj
  hiRepr i := ((s.hi i).along (e i)).repr
  loRepr := (s.lo.along p).repr

end Page
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD

variable {P : Transport C D} (l : P.Link X x) (m : P.Link Y y) (s t : Page X x)

/-- Canonical link induced by a page. -/
@[xfer]
def page : P.Link s.hiObj s.loObj :=
  (pi (fun _ : s.idx => l)).move (fun i => (s.hiRepr i).symm) s.loRepr.symm

@[xfer]
theorem rel_page_repr :
    (l.page s).relIso (pi (fun _ : s.idx => l)) s.hiRepr s.loRepr := by
  have h := ((pi (fun _ : s.idx => l)).rel_move (fun i => (s.hiRepr i).symm) s.loRepr.symm).symm
  simp only [Iso.symm_symm] at h
  exact h

@[xfer]
theorem rel_page_coord (j : s.idx) :
    (l.page s).relHom l (fun i => (s.hi i).coord j) (s.lo.coord j) :=
  (rel_eval (fun _ : s.idx => l) j).comp (l.rel_page_repr s).hom

theorem rel_of_page_coord {f : ∀ i, Y i ⟶ₒ s.hiObj i} {g : y ⟶ₒ s.loObj}
    (h : ∀ j, m.relHom l (fun i => (s.hi i).coord j ∘ₒ f i) (s.lo.coord j ∘ₒ g)) :
    m.relHom (l.page s) f g :=
  Hom.ext fun a => s.lo.coord_ext fun j =>
    DFunLike.congr_fun (((l.rel_page_coord s j).comp (m.rel_map _ f)).unique (h j)) a

theorem eq_page {p : P.Link s.hiObj s.loObj}
    (h : ∀ j, p.relHom l (fun i => (s.hi i).coord j) (s.lo.coord j)) :
    p = l.page s :=
  eq_of_rel_id (l.rel_of_page_coord p s h)

private theorem coordCongr {l m} {f f' : ∀ i, X i ⟶ₒ Y i} {g g' : x ⟶ₒ y}
    (h : relHom (P := P) l m f g)
    (hf : ∀ i a, f' i a = f i a)
    (hg : ∀ a, g' a = g a) :
    l.relHom m f' g' := by
  rw [funext (fun i => Hom.ext (hf i)), Hom.ext hg]
  exact h

theorem page_copies (ι : Type) [Finite ι] :
    l.page (.copies X x ι) = pi (fun _ : ι => l) :=
  (l.eq_page _ (rel_eval (fun _ : ι => l))).symm

theorem page_one : l.page (.one X x) = l := by
  refine (l.eq_page _ fun j => coordCongr l.rel_id ?_ ?_).symm
  · exact fun i => Sheet.coord_one j
  · exact Sheet.coord_one j

theorem page_pair : l.page (s.pair t) = (l.page s).prod (l.page t) := by
  refine (l.eq_page _ ?_).symm
  rintro (j|j)
  · refine coordCongr ((l.rel_page_coord s j).comp (rel_fst ..)) ?_ ?_
    · exact fun i => Sheet.coord_pair_inl (s.hi i) (t.hi i) j
    · exact Sheet.coord_pair_inl s.lo t.lo j
  · refine coordCongr ((l.rel_page_coord t j).comp (rel_snd ..)) ?_ ?_
    · exact fun i => Sheet.coord_pair_inr (s.hi i) (t.hi i) j
    · exact Sheet.coord_pair_inr s.lo t.lo j

@[xfer]
theorem rel_page_perm (e : s.idx ≃ t.idx) :
    (l.page s).relIso (l.page t)
      (fun i => (s.hi i).perm (t.hi i) e) (s.lo.perm t.lo e) := by
  apply rel_of_page_coord
  exact fun j => coordCongr (l.rel_page_coord s (e.symm j))
    (fun i => Sheet.coord_perm (s.hi i) (t.hi i) e j)
    (Sheet.coord_perm s.lo t.lo e j)

variable {l m} in
theorem relIso.page_along {e : ∀ i, X i ≅ₒ Y i} {p : x ≅ₒ y}
    (h : l.relIso m e p) :
    m.page (s.along e p) = l.page s :=
  (m.eq_page _ fun j => h.hom.comp (l.rel_page_coord s j)).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
