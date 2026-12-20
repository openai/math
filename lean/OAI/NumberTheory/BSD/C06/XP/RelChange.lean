module

public import OAI.NumberTheory.BSD.C06.XP.Change
public import OAI.NumberTheory.BSD.C06.XP.RelOps
public import OAI.NumberTheory.BSD.C06.Lex.WidthThrough
import OAI.NumberTheory.BSD.C06.XP.BoxBasic
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-! Linked changes of widths for external products. Also one-sided changes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)

variable {C D : Stage} [C.Tensor] [D.Tensor] {E : Geo}
variable [stage.GradeAPI]

namespace XP

variable {P : AddFun C D} [P.LExact]
variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {u : WidthAffine t t'}
variable {F : ∀ i, LexMod (widthChart E (s' i)) C}
variable {F' : ∀ i, LexMod (widthChart E (s' i)) D}
variable {G : LexMod (widthChart E t') C} {G' : LexMod (widthChart E t') D}
variable {x : IsBox F G} {y : IsBox F' G'} {m : Link P G G'}

@[xfer] theorem Rel.change [P.Monoidal]
    {l : ∀ i, Link P (F i) (F' i)}
    (r : Rel l m x y) (a : WidthAffine.IsSum c u) :
    Rel (fun i => (l i).changeWidth (c i)) (m.changeWidth u) (x.change a) (y.change a) :=
  r.pre (a.preSplit E)

end XP

namespace XP₂

variable {P : AddFun C D} [P.LExact]
variable {s₁ s₁' : Scope} {s₂ s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {u : WidthAffine t t'}
variable {F₁ : LexMod (widthChart E s₁') C} {F₂ : LexMod (widthChart E s₂') C}
variable {F₁' : LexMod (widthChart E s₁') D} {F₂' : LexMod (widthChart E s₂') D}
variable {G : LexMod (widthChart E t') C} {G' : LexMod (widthChart E t') D}
variable {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'} {m : Link P G G'}

theorem PairRel.change {Q₁ Q₂ : AddFun C D} [Q₁.LExact] [Q₂.LExact] {d : P.Pairing Q₁ Q₂}
    {l₁ : Link Q₁ F₁ F₁'} {l₂ : Link Q₂ F₂ F₂'}
    (r : PairRel d l₁ l₂ m x y) (a : WidthAffine.IsAdd c₁ c₂ u) :
    PairRel d (l₁.changeWidth c₁) (l₂.changeWidth c₂) (m.changeWidth u) (x.change a) (y.change a) :=
  r.pre (a.preSplit E)

@[xfer] theorem Rel.change [P.Monoidal]
    {l₁ : Link P F₁ F₁'} {l₂ : Link P F₂ F₂'}
    (r : Rel l₁ l₂ m x y) (a : WidthAffine.IsAdd c₁ c₂ u) :
    Rel (l₁.changeWidth c₁) (l₂.changeWidth c₂) (m.changeWidth u) (x.change a) (y.change a) :=
  r.pre (a.preSplit E)

end XP₂


variable [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]

namespace XP₂

variable {s s' b t t' : Scope}
variable {c : WidthAffine s s'} {d : WidthAffine t t'}
variable {F : LexMod (widthChart E s') C} {G : LexMod (widthChart E b) C}
  {H : LexMod (widthChart E t') C}
variable (x : IsBox₂ F G H) (a : WidthAffine.IsAdd c (.id b) d)

def changeLeft : IsBox₂ (F.change c) G (H.change d) :=
  (x.change a).congr (.refl _) G.changeIdIso (.refl _)

theorem changeLeft_splitTo
    (U V W : Width) (hu : GoodWidthIn s U) (hv : GoodWidthIn b V) (hw : W = U + V) :
    (x.changeLeft a).splitTo a.src U V W hu hv hw =
      x.splitTo a.tgt (c.wt U) V (d.wt W) (c.wt_valid hu) hv (a.wt_of_eq hu hv hw) := by
  rw [changeLeft, congr_splitTo, changeIdIso_eval, change_splitTo]
  erw [Obj.Iso.refl_tens_refl, Obj.Iso.trans_refl, Obj.Iso.symm_refl]
  exact Obj.Iso.refl_trans _

theorem changeLeft_split (U V : Width) (hu : GoodWidthIn s U) (hv : GoodWidthIn b V) :
    (x.changeLeft a).split a.src U V hu hv =
      x.splitTo a.tgt (c.wt U) V (d.wt (U+V)) (c.wt_valid hu) hv (a.wt hu hv) :=
  x.changeLeft_splitTo a U V (U+V) hu hv rfl

variable {x} in
@[xfer] theorem Rel.changeLeft {F' : LexMod (widthChart E s') D} {G' : LexMod (widthChart E b) D}
    {H' : LexMod (widthChart E t') D} {y : IsBox₂ F' G' H'}
    {P : AddFun C D} [P.LExact] [P.Monoidal]
    {l : Link P F F'} {n : Link P G G'} {m : Link P H H'}
    (h : Rel l n m x y) :
    Rel (l.changeWidth c) n (m.changeWidth d) (x.changeLeft a) (y.changeLeft a) :=
  (h.change a).congr (l.changeWidth c).rel_refl n.rel_changeIdIso (m.changeWidth d).rel_refl

abbrev shiftLeft (p : FParts₂ s' b t') {W : Width} (hw : GoodWidthIn s' W) :
    IsBox₂ (F.shift hw) G (H.shift (hw.mono p.left)) :=
  x.changeLeft (c := .shift hw) (d := .shift (hw.mono p.left)) ⟨p,p,p.add_proj.symm,(add_zero W).symm⟩

abbrev shrinkLeft (p : FParts₂ s' b t') (q : FParts₂ s b t)
    (hs : s ⊆ s') (ht : t ⊆ t') :
    IsBox₂ (F.shrink hs) G (H.shrink ht) :=
  x.changeLeft (c := .incl hs) (d := .incl ht) ⟨q,p,q.add_proj.symm,(add_zero _).symm⟩

end XP₂
end OAI.NumberTheory.BSD.LexMod
