module

public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.C11.Word
public import OAI.NumberTheory.BSD.C11.Script.QColumn

/-!
# Framed words and their columns

Constructing words (`Word`) and aligned words (`Duo`); changing
positions, objects, or probes; grouping.
The assignment `Script` of quaternionic degree columns to all words.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion

variable {G : Stage} [G.Tensor] {X Y : G.Obj}
variable {ι κ : Type}

namespace Word

section Framing

variable {I J : Type} [Finite I] [Finite J]
variable {A B : G.Obj}

def oneRepr (X : G.Obj) : X ≅ₒ tensor (fun _ : Unit => X) :=
  (tensorOne (fun _ : Unit => X)).symm

def addRepr
    (a : A ≅ₒ tensor (fun _ : I => X))
    (b : B ≅ₒ tensor (fun _ : J => X)) :
    A ⊗ₒ B ≅ₒ tensor (fun _ : I ⊕ J => X) :=
  (a.tens b).trans (tensorSum (fun _ => X)).symm

def bindRepr
    (a : A ≅ₒ tensor (fun _ : I => X))
    (b : B ≅ₒ tensor (fun _ : J => A)) :
    B ≅ₒ tensor (fun _ : J × I => X) :=
  b.trans ((Iso.tensor (fun _ : J => a)).trans (tensorProd (fun _ => X)).symm)

def permRepr
    (a : A ≅ₒ tensor (fun _ : I => X))
    (b : B ≅ₒ tensor (fun _ : J => X))
    (e : I ≃ J) : A ≅ₒ B :=
  a.trans ((tensorEquiv e (fun _ => X)).trans b.symm)

end Framing

/-- Word consisting of a single letter (with object X). -/
abbrev one (X : G.Obj) (ι : Type) [Fintype ι] [DecidableEq ι] : Word X ι where
  toShape := .one ι
  obj := X
  repr := oneRepr X

/-- Concatenate. -/
abbrev add (w v : Word X ι) : Word X ι where
  toShape := w.toShape.add v.toShape
  obj := w.obj ⊗ₒ v.obj
  repr := addRepr w.repr v.repr

/-- Splice w into each position of v. The object and axes of v are retained. -/
abbrev bind (w : Word X ι) (v : Word w.obj w.axis) : Word X ι where
  toShape := w.toShape.bind v.toShape
  obj := v.obj
  repr := bindRepr w.repr v.repr

/-- Reindex the positions. -/
def permObj (w v : Word X ι) (e : w.idx ≃ v.idx) : w.obj ≅ₒ v.obj :=
  permRepr w.repr v.repr e

theorem permObj_rebase (w v : Word X ι) (κ : Type) [Fintype κ] [DecidableEq κ]
    (e : w.idx ≃ v.idx) :
    (w.rebase κ).permObj (v.rebase κ) e = w.permObj v e := rfl

end Word

/-- A pair of words on the same positioned frame (for grading). -/
structure Duo (X Y : G.Obj) (ι : Type) extends Shape ι where
  leftObj : G.Obj
  leftRepr : leftObj ≅ₒ tensor (fun _ : idx => X)
  rightObj : G.Obj
  rightRepr : rightObj ≅ₒ tensor (fun _ : idx => Y)

instance : CoeOut (Duo X Y ι) (Shape ι) := ⟨Duo.toShape⟩

abbrev Word.onRight (w : Word X ι) (Y : G.Obj) : Duo X Y ι where
  toShape := w.toShape
  leftObj := w.obj
  leftRepr := w.repr
  rightObj := tensor (fun _ : w.idx => Y)
  rightRepr := Iso.refl _

abbrev Word.onLeft (w : Word Y ι) (X : G.Obj) : Duo X Y ι where
  toShape := w.toShape
  leftObj := tensor (fun _ : w.idx => X)
  leftRepr := Iso.refl _
  rightObj := w.obj
  rightRepr := w.repr

abbrev Shape.duo (s : Shape ι) (X Y : G.Obj) : Duo X Y ι :=
  (s.word X).onRight Y

namespace Duo

variable (w v : Duo X Y ι)

abbrev left : Word X ι where
  toShape := w.toShape
  obj := w.leftObj
  repr := w.leftRepr

abbrev right : Word Y ι where
  toShape := w.toShape
  obj := w.rightObj
  repr := w.rightRepr

abbrev of (X Y : G.Obj) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] :
    Duo X Y ι := (Shape.of ι j).duo X Y

abbrev rebase (κ : Type) [Fintype κ] [DecidableEq κ] : Duo X Y κ where
  toShape := w.toShape.rebase κ
  leftObj := w.leftObj
  leftRepr := w.leftRepr
  rightObj := w.rightObj
  rightRepr := w.rightRepr

abbrev one (X Y : G.Obj) (ι : Type) [Fintype ι] [DecidableEq ι] : Duo X Y ι where
  toShape := .one ι
  leftObj := X
  leftRepr := Word.oneRepr X
  rightObj := Y
  rightRepr := Word.oneRepr Y

abbrev add : Duo X Y ι where
  toShape := w.toShape.add v.toShape
  leftObj := w.leftObj ⊗ₒ v.leftObj
  leftRepr := Word.addRepr w.leftRepr v.leftRepr
  rightObj := w.rightObj ⊗ₒ v.rightObj
  rightRepr := Word.addRepr w.rightRepr v.rightRepr

abbrev bind (u : Duo w.leftObj w.rightObj w.axis) : Duo X Y ι where
  toShape := w.toShape.bind u.toShape
  leftObj := u.leftObj
  leftRepr := Word.bindRepr w.leftRepr u.leftRepr
  rightObj := u.rightObj
  rightRepr := Word.bindRepr w.rightRepr u.rightRepr

end Duo

section Induction
variable [Fintype ι] [DecidableEq ι]

@[elab_as_elim]
theorem Duo.induction {motive : Duo X Y ι → Prop} (w : Duo X Y ι)
    (one : motive (.one X Y ι))
    (add : ∀ u v, motive u → motive v → motive (u.add v))
    (perm : ∀ (u v : Duo X Y ι), (u.idx ≃ v.idx) → motive u → motive v) :
    motive w := by
  have mk (n : ℕ) : ∃ u : Duo X Y ι, Fintype.card u.idx = n+1 ∧ motive u := by
    induction n with
    | zero =>
      exact ⟨.one X Y ι, Fintype.card_unit, one⟩
    | succ n ih =>
      obtain ⟨u, hc, hu⟩ := ih
      refine ⟨u.add (.one X Y ι), ?_, add _ _ hu one⟩
      change Fintype.card (u.idx ⊕ Unit) = _
      rw [Fintype.card_sum, Fintype.card_unit, hc]
  obtain ⟨u, hc, hu⟩ := mk (Fintype.card w.idx - 1)
  exact perm u w (Fintype.equivOfCardEq (hc.trans (Nat.sub_add_cancel Fintype.card_pos))) hu

@[elab_as_elim]
theorem Word.induction {motive : Word X ι → Prop} (w : Word X ι)
    (one : motive (.one X ι))
    (add : ∀ u v, motive u → motive v → motive (u.add v))
    (perm : ∀ (u v : Word X ι), (u.idx ≃ v.idx) → motive u → motive v) :
    motive w :=
  Duo.induction (motive := fun d => motive d.left) (w.onRight X)
    one (fun u v => add u.left v.left) (fun u v => perm u.left v.left)

end Induction

namespace Word

/-- The fragment of symmetric tensor coherence and naturality
needed for word operations. -/
class Coherence : Prop where
  permObj_refl {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type} (w : Word X ι) :
    w.permObj w (.refl _) = Iso.refl _
  permObj_trans {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}
    (u v w : Word X ι) (e : u.idx ≃ v.idx) (f : v.idx ≃ w.idx) :
    u.permObj w (e.trans f) = (u.permObj v e).trans (v.permObj w f)
  add_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}
    (s t s' t' : Word X ι) (e : s.idx ≃ s'.idx) (f : t.idx ≃ t'.idx) :
    (s.add t).permObj (s'.add t') (e.sumCongr f) =
      (s.permObj s' e).tens (t.permObj t' f)
  swap_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type} (u v : Word X ι) :
    (u.add v).permObj (v.add u) (Equiv.sumComm ..) = braid u.obj v.obj
  assoc_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type} (u v w : Word X ι) :
    ((u.add v).add w).permObj (u.add (v.add w)) (Equiv.sumAssoc ..) = assoc u.obj v.obj w.obj
  bind_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}
    (s : Word X ι) (t t' : Word s.obj s.axis) (e : t.idx ≃ t'.idx) :
    (s.bind t).permObj (s.bind t') (e.prodCongr (.refl _)) = t.permObj t' e
  bind_one_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type} (s : Word X ι) :
    (s.bind (.one ..)).permObj s (Equiv.punitProd _) = Iso.refl s.obj
  bind_add_permObj {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}
    (s : Word X ι) (t t' : Word s.obj s.axis) :
    (s.bind (t.add t')).permObj ((s.bind t).add (s.bind t')) (Equiv.sumProdDistrib ..) =
      Iso.refl (t.obj ⊗ₒ t'.obj)

export Coherence (permObj_refl permObj_trans add_permObj swap_permObj assoc_permObj
  bind_permObj bind_one_permObj bind_add_permObj)


theorem permObj_symm [Coherence] (u v : Word X ι) (e : u.idx ≃ v.idx) :
    v.permObj u e.symm = (u.permObj v e).symm := by
  apply Iso.ext
  intro a
  apply (u.permObj v e).injective
  rw [Iso.apply_symm_apply, ← Iso.trans_apply, ← permObj_trans,
    Equiv.symm_trans_self, permObj_refl]
  rfl

end Word

/-! ## Scripts -/

variable [G.Full]

/-- Assignment of quaternionic degree columns to all words. -/
structure Script (X : G.Obj) (ι : Type) where
  col (w : Word X ι) : QColumn w.axis w.obj

namespace Script

variable (S : Script X ι)

theorem ext (T : Script X ι) (h : ∀ w, S.col w = T.col w) : S = T := by
  cases S
  cases T
  congr
  exact funext h

/-- Covariance under simultaneous permutation of positions in tensor object
and in probe coordinates. -/
structure Covariant : Prop where
  perm (w v : Word X ι) (e : w.idx ≃ v.idx) (x : QCol v.axis) :
    ((S.col w).probe (x.submatrix (w.permAxis v e) id)).Follows
      ((S.col v).probe x) (w.permObj v e)

/-- Take w as new letter, splicing it into each position. -/
def group (w : Word X ι) : Script w.obj w.axis where
  col v := S.col (w.bind v)

theorem group_col (w : Word X ι) (v : Word w.obj w.axis) :
    (S.group w).col v = S.col (w.bind v) := rfl

variable [Fintype ι] [DecidableEq ι]

def base : QColumn ι X := S.col (.one ..)

/-- Change (e.g. restrict) letter probe coordinates. -/
def rebase (M : Matrix ι κ ℍ) : Script X κ where
  col w := (S.col (w.rebase ι)).rebase (w.up M)

theorem rebase_col (M : Matrix ι κ ℍ) (w : Word X κ) :
    (S.rebase M).col w = (S.col (w.rebase ι)).rebase (w.up M) := rfl

theorem Covariant.rebase {S : Script X ι} (h : S.Covariant) [Fintype κ] (M : Matrix ι κ ℍ) :
    (S.rebase M).Covariant where
  perm w v e x := by
    rw [rebase_col, rebase_col, QColumn.probe_rebase, QColumn.probe_rebase]
    rw [Shape.up_mul_perm]
    have he := h.perm (w.rebase ι) (v.rebase ι) e (v.up M * x)
    rw [show (w.rebase ι).permAxis (v.rebase ι) e = _ from
      Shape.rebase_permAxis ι w.toShape v.toShape e] at he
    exact he

end Script

omit [G.Tensor] in
private theorem eq_of_follows {D E : ColumnChart X} (h : D.Follows E (.refl _)) :
    D = E := (E.ext D h).symm

namespace Script.Covariant

variable {S : Script X ι}

theorem perm_of_localize (h : S.Covariant) (w v : Word X ι) (e : w.idx ≃ v.idx)
    {x : QCol w.axis} {y : QCol v.axis}
    (hxy : ∀ i, w.localize x i = v.localize y (e i)) :
    ((S.col w).probe x).Follows ((S.col v).probe y) (w.permObj v e) := by
  have eq : x = y.submatrix (w.permAxis v e) id :=
    w.localize_ext fun i => (hxy i).trans (w.localize_perm v e y i).symm
  rw [eq]
  exact h.perm w v e y

variable [Word.Coherence]

theorem group_base (h : S.Covariant) (w : Word X ι) :
    (S.group w).base = S.col w := by
  refine QColumn.ext_probe _ _ fun z => eq_of_follows ?_
  rw [← w.bind_one_permObj]
  exact h.perm_of_localize _ _ _ (fun _ => rfl)

theorem group_add (h : S.Covariant) (w : Word X ι) (u v : Word w.obj w.axis) :
    (S.group w).col (u.add v) = S.col ((w.bind u).add (w.bind v)) := by
  refine QColumn.ext_probe _ _ fun z => eq_of_follows ?_
  rw [← w.bind_add_permObj u v]
  refine h.perm_of_localize _ _ _ ?_
  rintro ⟨_ | _, _⟩ <;> rfl

theorem group (h : S.Covariant) (w : Word X ι) : (S.group w).Covariant where
  perm u v e x := by
    have he := h.perm (w.bind u) (w.bind v) (e.prodCongr (.refl _)) x
    have haxis : (w.bind u).permAxis (w.bind v) (e.prodCongr (.refl _)) =
        u.permAxis v e := Shape.bind_permAxis _ _ _ e
    rw [haxis, Word.bind_permObj] at he
    exact he

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem rebase_base [DecidableEq κ] (h : S.Covariant) (M : Matrix ι κ ℍ) :
    (S.rebase M).base = S.base.rebase M := by
  refine QColumn.ext_probe _ _ fun z => ?_
  rw [base, rebase_col, QColumn.probe_rebase, QColumn.probe_rebase]
  refine eq_of_follows ?_
  have hw : ((Word.one X κ).rebase ι).permObj (.one ..) (.refl _) = Iso.refl X :=
    Word.permObj_refl (.one X ι)
  rw [← hw]
  exact h.perm_of_localize _ _ _ (fun i => (Shape.one κ).localize_up_mul M z i)

theorem rebase_add (h : S.Covariant) (M : Matrix ι κ ℍ)
    (u v : Word X κ) (x : QCol u.axis) (y : QCol v.axis) :
    ((S.rebase M).col (u.add v)).probe (Matrix.fromRows x y) =
      (S.col ((u.rebase ι).add (v.rebase ι))).probe
        (Matrix.fromRows (u.up M * x) (v.up M * y)) := by
  rw [rebase_col, QColumn.probe_rebase]
  refine eq_of_follows ?_
  have hw : ((u.add v).rebase ι).permObj ((u.rebase ι).add (v.rebase ι)) (.refl _) =
      Iso.refl (u.obj ⊗ₒ v.obj) := Word.permObj_refl ((u.rebase ι).add (v.rebase ι))
  rw [← hw]
  refine h.perm_of_localize _ _ _ fun i =>
    ((u.add v).localize_up_mul M (Matrix.fromRows x y) i).trans ?_
  cases i with
  | inl i => exact (u.localize_up_mul M x i).symm
  | inr i => exact (v.localize_up_mul M y i).symm

end Script.Covariant
end OAI.NumberTheory.BSD.C11
