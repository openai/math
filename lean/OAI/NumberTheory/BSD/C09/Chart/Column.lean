module

public import OAI.NumberTheory.BSD.C09.Chart.Defs
public import OAI.NumberTheory.BSD.C09.Chart.Copies

/-!
# Column charts

For a single object `X`, use as palette expressions (called sheets) all sets
of columns of `X`. To allow change of presentation, include any object with
a chosen identification with such columns. Thus even `X` itself and literal
biproducts of sheets are sheets.

The axiom of permutation invariance + diagonal axiom can be easier to check
than invariance under arbitrary scalar basis changes, and they suffice
given integrality of scalar multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage}

structure Sheet (X : G.Obj) where
  idx : Type
  [finite : Finite idx]
  obj : G.Obj
  repr : obj ≅ₒ G.copies idx X

attribute [instance] Sheet.finite

namespace Sheet

variable (X : G.Obj)

@[implicit_reducible] def copies (ι : Type) [Finite ι] : Sheet X where
  idx := ι
  obj := G.copies ι X
  repr := Iso.refl _

@[implicit_reducible] def one : Sheet X where
  idx := Unit
  obj := X
  repr := (X.copiesUnique Unit).symm

variable {X} (s t v : Sheet X) {Y : G.Obj}

@[implicit_reducible] def pair : Sheet X where
  idx := s.idx ⊕ t.idx
  obj := s.obj ×ₒ t.obj
  repr := (s.repr.prod t.repr).trans (X.copiesSum _ _).symm

def perm (e : s.idx ≃ t.idx) : s.obj ≅ₒ t.obj :=
  s.repr.trans <| (X.copiesEquiv e).trans t.repr.symm

@[implicit_reducible] def along (e : X ≅ₒ Y) : Sheet Y where
  idx := s.idx
  obj := s.obj
  repr := s.repr.trans (Iso.pi (fun _ => e))

@[implicit_reducible] def transport (e : Y ≅ₒ s.obj) : Sheet X where
  idx := s.idx
  obj := Y
  repr := e.trans s.repr

def coord (i : s.idx) : s.obj ⟶ₒ X :=
  (eval _ i).comp s.repr.hom

lemma coord_apply (i a) : s.coord i a = s.repr a i := rfl

lemma coord_ext {a b} (h : ∀ i, s.coord i a = s.coord i b) : a = b :=
  s.repr.injective (funext h)

@[simp] lemma coord_perm (e : s.idx ≃ t.idx) (i : t.idx) (a) :
    t.coord i (s.perm t e a) = s.coord (e.symm i) a := by
  rw [coord_apply, perm, Iso.trans_apply, Iso.trans_apply, Iso.apply_symm_apply]
  rfl

lemma perm_eq (e : s.idx ≃ t.idx) (f : s.obj ≅ₒ t.obj)
    (h : ∀ i a, t.coord i (f a) = s.coord (e.symm i) a) :
    s.perm t e = f :=
  Iso.ext fun _ => t.coord_ext fun i => by rw [coord_perm, h]

@[simp] lemma coord_copies (ι : Type) [Finite ι] (i : ι) (a) :
    (copies X ι).coord i a = a i := rfl

@[simp] lemma coord_one (i : Unit) (a) : (one X).coord i a = a :=
  X.copiesUnique_symm_apply Unit a i

@[simp] lemma coord_pair_inl (i) (p) :
    (s.pair t).coord (Sum.inl i) p = s.coord i p.1 :=
  X.copiesSum_symm_inl s.idx t.idx ((s.repr.prod t.repr) p) i

@[simp] lemma coord_pair_inr (i) (p) :
    (s.pair t).coord (Sum.inr i) p = t.coord i p.2 :=
  X.copiesSum_symm_inr s.idx t.idx ((s.repr.prod t.repr) p) i

@[simp] lemma coord_along (e : X ≅ₒ Y) (i) (a) :
    (s.along e).coord i a = e (s.coord i a) := rfl

@[simp] lemma coord_transport (e : Y ≅ₒ s.obj) (i) (a) :
    (s.transport e).coord i a = s.coord i (e a) := rfl

lemma perm_sumComm :
    (s.pair t).perm (t.pair s) (Equiv.sumComm _ _) = prodComm s.obj t.obj := by
  apply perm_eq
  rintro (i|i) a
  · rw [coord_pair_inl]
    exact (coord_pair_inr s t i a).symm
  · rw [coord_pair_inr]
    exact (coord_pair_inl s t i a).symm

lemma perm_sumAssoc :
    ((s.pair t).pair v).perm (s.pair (t.pair v)) (Equiv.sumAssoc _ _ _) =
    prodAssoc s.obj t.obj v.obj := by
  apply perm_eq
  rintro (i|i|i) a
  · rw [coord_pair_inl]
    change _ = (((s.pair t).pair v).coord (Sum.inl (Sum.inl i))) a
    rw [coord_pair_inl, coord_pair_inl]; rfl
  · rw [coord_pair_inr, coord_pair_inl]
    change _ = (((s.pair t).pair v).coord (Sum.inl (Sum.inr i))) a
    rw [coord_pair_inl, coord_pair_inr]; rfl
  · rw [coord_pair_inr, coord_pair_inr]
    exact (coord_pair_inr (s.pair t) v i a).symm

end Sheet

abbrev Palette.sheets (X : G.Obj) : Palette G where
  Expr := Sheet X
  obj := Sheet.obj
  pair := Sheet.pair
  pairIso _ _ := Iso.refl _

variable [G.Full] {X Y : G.Obj}

structure IsColumnChart (d : (s : Sheet X) → Degree s.obj.Cut) : Prop where
  add (s t : Sheet X) (U : s.obj.Cut) (V : t.obj.Cut) :
    (d (s.pair t)).extd (U.prod V) = (d s).extd U + (d t).extd V
  diag (s : Sheet X) :
    (d (s.pair s)).extd s.obj.id.graph = (d s).extd ⊤
  perm (s t : Sheet X) (e : s.idx ≃ t.idx) (U : s.obj.Cut) :
    (d t).extd ((s.perm t e).cut U) = (d s).extd U

structure ColumnChart (X : G.Obj) where
  d : (s : Sheet X) → Degree s.obj.Cut
  valid : IsColumnChart d

namespace ColumnChart

variable (D : ColumnChart X)

lemma ext (E : ColumnChart X) (h : ∀ s, D.d s = E.d s) : D = E := by
  cases D
  cases E
  congr
  exact funext h

def base : Degree X.Cut := D.d (.one X)

def copies (ι : Type) [Finite ι] : Degree (G.copies ι X).Cut :=
  D.d (.copies X ι)

def Closed : Prop := ∀ s, (D.d s).Closed

/-- Agreement of column charts across a specified isomorphism. -/
def Follows (E : ColumnChart Y) (e : X ≅ₒ Y) : Prop :=
  ∀ s, E.d (s.along e) = D.d s

omit [G.Full] in
private lemma rev (s t : Sheet X) :
    ((Palette.sheets X).pairIso s t).symm = Iso.refl (s.obj ×ₒ t.obj) :=
  Iso.ext fun p => (Iso.refl _).symm_apply_apply p

def chart : Chart (.sheets X) where
  d := D.d
  add s t U V := by
    rw [Palette.pairCut, rev, Iso.cut_refl]
    exact D.valid.add s t U V
  diag s := by
    rw [Palette.graph, rev, Iso.cut_refl]
    exact D.valid.diag s
  swap s t U := by
    rw [Palette.swapIso, rev]
    have h := D.valid.perm (s.pair t) (t.pair s) (Equiv.sumComm ..) U
    rw [Sheet.perm_sumComm] at h
    exact h
  assoc s t v U := by
    rw [Palette.assocIso, rev, rev]
    have h := D.valid.perm ((s.pair t).pair v) (s.pair (t.pair v)) (Equiv.sumAssoc ..) U
    rw [Sheet.perm_sumAssoc] at h
    exact h

/-- Integrality on the single sheet. -/
def Integral (f : X ⟶ₒ X) : Prop := D.chart.Integral (.one X) (.one X) f

/-- Integrality of all given scalars. -/
def Scalars {K : Type*} [Semiring K] (S : G.Scalars K) : Prop :=
  ∀ r, D.Integral (S.map X r)

end ColumnChart
end OAI.NumberTheory.BSD
