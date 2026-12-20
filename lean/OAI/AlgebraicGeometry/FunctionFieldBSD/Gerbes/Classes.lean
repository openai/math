module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor

/-!
# Multiplicative calculus of twisted bundle classes

Forget indexing and gauges by passing to the quotient for isomorphism
(preserving rank even on an empty scheme). We need only multiplication,
rank, line classes, and pullback.
-/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace TC

/-- An existentially indexed TB. -/
structure Rep (X : Scheme.{0}) where
  index : Type
  [fin : Fintype index]
  [dec : DecidableEq index]
  tb : X.TB index

attribute [instance] Rep.fin Rep.dec

def Rep.rank (a : Rep X) := Fintype.card a.index

instance : Setoid (Rep X) where
  r a b := a.tb.Isomorphic b.tb ∧ a.rank = b.rank
  iseqv :=
    { refl := fun _ => ⟨.refl _, rfl⟩
      symm := fun h => ⟨h.1.symm, h.2.symm⟩
      trans := fun h k => ⟨h.1.trans k.1, h.2.trans k.2⟩ }

end TC

def TC (X : Scheme.{0}) := Quotient (α := TC.Rep X) inferInstance

/-- Class of a twisted bundle. -/
def TB.cls (a : X.TB ι) : X.TC :=
  Quotient.mk _ ⟨_,a⟩

lemma TB.cls_eq_iff {a : X.TB ι} {b : X.TB κ} :
    a.cls = b.cls ↔ a.Isomorphic b ∧ Fintype.card ι = Fintype.card κ :=
  Quotient.eq

lemma TB.isomorphic_of_cls_eq {a : X.TB ι} {b : X.TB κ} (h : a.cls = b.cls) :
    a.Isomorphic b := (cls_eq_iff.mp h).1

lemma TB.Isomorphic.cls_eq [Nonempty X] {a : X.TB ι} {b : X.TB κ}
    (h : a.Isomorphic b) : a.cls = b.cls :=
  TB.cls_eq_iff.mpr ⟨h,h.card_eq⟩

@[simp] lemma TB.cls_reindex (a : X.TB ι) (e : ι ≃ κ) :
    (a.reindex e).cls = a.cls :=
  (TB.cls_eq_iff.mpr ⟨a.isomorphic_reindex e, Fintype.card_congr e⟩).symm

namespace TC

@[elab_as_elim]
lemma induction {P : X.TC → Prop} (A : X.TC)
    (h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (a : X.TB ι), P a.cls) : P A :=
  Quotient.inductionOn A (fun r => h r.tb)

def rep (A : X.TC) : Rep X := Quotient.out A

@[simp] lemma cls_rep (A : X.TC) : A.rep.tb.cls = A := Quotient.out_eq _

instance : One X.TC := ⟨(1 : X.TB Unit).cls⟩

instance : Mul X.TC where
  mul := Quotient.lift₂ (fun a b => (a.tb.tensor b.tb).cls) (by
    intro a b c d ha hb
    refine TB.cls_eq_iff.mpr ⟨ha.1.tensor hb.1, ?_⟩
    simp only [Fintype.card_prod]
    exact congrArg₂ (· * ·) ha.2 hb.2)

@[simp] lemma cls_tensor (a : X.TB ι) (b : X.TB κ) :
    (a.tensor b).cls = a.cls * b.cls := rfl

@[simp] lemma cls_one : (1 : X.TB Unit).cls = 1 := rfl

instance : CommMonoid X.TC where
  mul_assoc A B C := by
    induction A using induction with | _ a =>
    induction B using induction with | _ b =>
    induction C using induction with | _ c =>
    exact TB.cls_eq_iff.mpr ⟨TB.tensor_assoc a b c, by simp [mul_assoc]⟩
  one_mul A := by
    induction A using induction with | _ a =>
    exact TB.cls_eq_iff.mpr ⟨TB.one_tensor a, by simp⟩
  mul_one A := by
    induction A using induction with | _ a =>
    exact TB.cls_eq_iff.mpr ⟨TB.tensor_one a, by simp⟩
  mul_comm A B := by
    induction A using induction with | _ a =>
    induction B using induction with | _ b =>
    exact TB.cls_eq_iff.mpr ⟨TB.tensor_comm a b, by simp [mul_comm]⟩

def rank : X.TC →* ℕ where
  toFun := Quotient.lift Rep.rank (fun _ _ h => h.2)
  map_one' := Fintype.card_unit
  map_mul' A B := by
    induction A using induction
    induction B using induction
    exact Fintype.card_prod ..

@[simp] lemma rank_cls (a : X.TB ι) : a.cls.rank = Fintype.card ι := rfl

/-- A condition on the transport, invariant under isomorphisms. -/
def Charge (A : X.TC) (g : X.Gerb) : Prop :=
  Quotient.lift (s := (inferInstance : Setoid (Rep X))) (fun r => r.tb.Charge g)
    (fun _ _ h => propext h.1.charge_iff) A

abbrev Neutral (A : X.TC) : Prop := A.Charge 1

@[simp] lemma charge_cls (a : X.TB ι) (g : X.Gerb) : a.cls.Charge g ↔ a.Charge g := Iff.rfl
@[simp] lemma neutral_cls (a : X.TB ι) : a.cls.Neutral ↔ a.Neutral := Iff.rfl
@[simp] lemma neutral_one : (1 : X.TC).Neutral := TB.neutral_one

variable {A B : X.TC} {g h : X.Gerb}

lemma Charge.mul (ha : A.Charge g) (hb : B.Charge h) : (A * B).Charge (g*h) := by
  induction A using induction
  induction B using induction
  exact TB.Charge.tensor ha hb

lemma Neutral.mul (ha : A.Neutral) (hb : B.Neutral) : (A * B).Neutral := by
  simpa using Charge.mul ha hb

lemma charge_prod {α : Type*} {s : Finset α} {A : α → X.TC} {g : α → X.Gerb}
    (ha : ∀ i ∈ s, (A i).Charge (g i)) :
    (∏ i ∈ s, A i).Charge (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

def ofTL : X.TL →* X.TC where
  toFun L := L.bundle.cls
  map_one' := by rw [TL.bundle_one, cls_one]
  map_mul' L M := by
    rw [← cls_tensor, ← TL.tw_bundle]
    exact TB.cls_eq_iff.mpr ⟨(L.bundle.tensor_bundle M).symm, by simp⟩

def ofLine : X.Line →* X.TC := ofTL.comp X.tl

@[simp] lemma cls_bundle (L : X.TL) : L.bundle.cls = ofTL L := rfl

@[simp] lemma rank_ofTL (L : X.TL) : (ofTL L).rank = 1 := Fintype.card_unit

@[simp] lemma rank_ofLine (L : X.Line) : (ofLine L).rank = 1 := Fintype.card_unit

lemma charge_ofTL (L : X.TL) : (ofTL L).Charge L.curv := L.charge_bundle

@[simp] lemma neutral_ofLine (L : X.Line) : (ofLine L).Neutral := by
  simpa only [ofLine, MonoidHom.comp_apply, Neutral, curv_tl] using charge_ofTL (X.tl L)

@[simp] lemma cls_tw (a : X.TB ι) (L : X.TL) :
    (a.tw L).cls = a.cls * ofTL L :=
  (TB.cls_eq_iff.mpr ⟨(a.tensor_bundle L).symm, by simp⟩)

@[simp] lemma cls_twist (a : X.TB ι) (L : X.Line) :
    (a.twist L).cls = a.cls * ofLine L :=
  cls_tw a (X.tl L)

end TC

open TC

def Hom.tcMap (f : X ⟶ Y) : Y.TC →* X.TC where
  toFun := Quotient.lift (fun r => (r.tb.pull f).cls)
    (fun _ _ h => TB.cls_eq_iff.mpr ⟨h.1.pull f, h.2⟩)
  map_one' := by
    change ((1 : Y.TB Unit).pull f).cls = _
    rw [TB.pull_one, cls_one]
  map_mul' a b := by
    induction a using TC.induction with | _ a =>
    induction b using TC.induction with | _ b =>
    change ((a.tensor b).pull f).cls = (a.pull f).cls * (b.pull f).cls
    rw [TB.pull_tensor, cls_tensor]

namespace TC

@[simp] lemma cls_pull (a : Y.TB ι) (f : X ⟶ Y) : (a.pull f).cls = f.tcMap a.cls := rfl

@[simp] lemma id_tcMap (A : X.TC) : Hom.tcMap (𝟙 X) A = A := by
  induction A using induction
  rw [← cls_pull, TB.pull_id]

lemma comp_tcMap (f : X ⟶ Y) (g : Y ⟶ Z) (A : Z.TC) :
    (f ≫ g).tcMap A = f.tcMap (g.tcMap A) := by
  induction A using induction
  rw [← cls_pull, TB.pull_comp, cls_pull, cls_pull]

@[simp] lemma rank_tcMap (f : X ⟶ Y) (A : Y.TC) : (f.tcMap A).rank = A.rank := by
  induction A using induction
  rfl

lemma Charge.pull {A : Y.TC} {g : Y.Gerb} (ha : A.Charge g) (f : X ⟶ Y) :
    (f.tcMap A).Charge (f.gerbMap g) := by
  induction A using induction
  exact TB.Charge.pull ha f

lemma Neutral.pull {A : Y.TC} (ha : A.Neutral) (f : X ⟶ Y) : (f.tcMap A).Neutral := by
  simpa using Charge.pull ha f

@[simp] lemma tcMap_ofTL (f : X ⟶ Y) (L : Y.TL) :
    f.tcMap (ofTL L) = ofTL (f.tlMap L) := by
  rw [← cls_bundle, ← cls_pull, TL.pull_bundle, cls_bundle]

@[simp] lemma tcMap_ofLine (f : X ⟶ Y) (L : Y.Line) :
    f.tcMap (ofLine L) = ofLine (f.lineMap L) := by
  simp [ofLine, Hom.tlMap_tl]

end TC
end AlgebraicGeometry.Scheme
