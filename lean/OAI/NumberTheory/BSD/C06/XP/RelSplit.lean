module

public import OAI.NumberTheory.BSD.C06.XP.RelBasic
public import OAI.NumberTheory.BSD.C06.XP.SplitAction
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush

/-!
# External product relations at split widths

And detection of relations via cogenerating probes.
-/

public section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)

variable {C D : Stage} [C.Tensor] [D.Tensor]

section
variable {T : LexChart} [XPUpgradeAPI]

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F : ∀ i, LexMod (S i) C} {F' : ∀ i, LexMod (S i) D}
variable {G : LexMod T C} {G' : LexMod T D}
variable {x : XP p F G} {y : XP p F' G'}
variable {J : ι → Type}
variable {P : AddFun C D} [P.LExact] {m : Link P G G'}

theorem rel_of_cogen [P.Monoidal]
    {l : ∀ i, Link P (F i) (F' i)}
    (U : ∀ i, (J i) → (S i).Obj) (cogen : ∀ i, Cogen (U i))
    (h : ∀ (a : ∀ i, (J i)),
      (m.link (.ofVB _)).relIso (AddFun.Link.tensor fun i => (l i).link ((U i) (a i)))
        (x.iso (fun i => (U i) (a i))) (y.iso (fun i => (U i) (a i)))) :
    Rel l m x y := by
  suffices e : x.pushAlong l m = y from e ▸ x.rel_pushAlong l m
  exact ext_of_cogen U cogen fun a => (h a).eq

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ : LexMod S₁ C} {F₂ : LexMod S₂ C} {F₁' : LexMod S₁ D} {F₂' : LexMod S₂ D}
variable {G : LexMod T C} {G' : LexMod T D}
variable {x : XP₂ p₁ p₂ F₁ F₂ G} {y : XP₂ p₁ p₂ F₁' F₂' G'}
variable {J₁ J₂ : Type}
variable {P : AddFun C D} [P.LExact] {m : Link P G G'}

theorem pairRel_of_cogen {Q₁ Q₂ : AddFun C D} [Q₁.LExact] [Q₂.LExact] {d : P.Pairing Q₁ Q₂}
    {l₁ : Link Q₁ F₁ F₁'} {l₂ : Link Q₂ F₂ F₂'}
    (U₁ : J₁ → S₁.Obj) (U₂ : J₂ → S₂.Obj) (cogen₁ : Cogen U₁) (cogen₂ : Cogen U₂)
    (h : ∀ (a₁ : J₁) (a₂ : J₂),
      (m.link (.ofVB _)).relIso (d.link (l₁.link (U₁ a₁)) (l₂.link (U₂ a₂)))
        (x.iso (U₁ a₁) (U₂ a₂)) (y.iso (U₁ a₁) (U₂ a₂))) :
    PairRel d l₁ l₂ m x y := by
  suffices e : x.pushPairAlong d l₁ l₂ m = y from e ▸ x.pairRel_pushPairAlong d l₁ l₂ m
  exact ext_of_cogen U₁ U₂ cogen₁ cogen₂ fun a₁ a₂ => (h a₁ a₂).eq

theorem rel_of_cogen [P.Monoidal]
    {l₁ : Link P F₁ F₁'} {l₂ : Link P F₂ F₂'}
    (U₁ : J₁ → S₁.Obj) (U₂ : J₂ → S₂.Obj) (cogen₁ : Cogen U₁) (cogen₂ : Cogen U₂)
    (h : ∀ (a₁ : J₁) (a₂ : J₂),
      (m.link (.ofVB _)).relIso ((l₁.link (U₁ a₁)).tens (l₂.link (U₂ a₂)))
        (x.iso (U₁ a₁) (U₂ a₂)) (y.iso (U₁ a₁) (U₂ a₂))) :
    Rel l₁ l₂ m x y := by
  suffices e : x.pushAlong l₁ l₂ m = y from e ▸ x.rel_pushAlong l₁ l₂ m
  exact ext_of_cogen U₁ U₂ cogen₁ cogen₂ fun a₁ a₂ => (h a₁ a₂).eq

end XP₂

end

variable {E : Geo} [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, LexMod (widthChart E (s i)) C}
variable {F' : ∀ i, LexMod (widthChart E (s i)) D}
variable {G : LexMod (widthChart E t) C} {G' : LexMod (widthChart E t) D}
variable {x : IsBox F G} {y : IsBox F' G'}
variable {P : AddFun C D} [P.LExact] {m : Link P G G'}
variable (h : FParts s t)

section

variable [P.Monoidal]
variable {l : ∀ i, Link P (F i) (F' i)}

section
variable (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

@[xfer] theorem Rel.splitTo (r : Rel l m x y) :
    (m.evalLink V).relIso (AddFun.Link.tensor fun i => (l i).evalLink (W i))
      (x.splitTo h W V hW hv) (y.splitTo h W V hW hv) :=
  r.via ..

@[xfer] theorem Rel.split (r : Rel l m x y) :
    (m.evalLink _).relIso (AddFun.Link.tensor fun i => (l i).evalLink (W i))
      (x.split h W hW) (y.split h W hW) :=
  r.splitTo ..

end

variable [XPUpgradeAPI]
variable {J : ι → Type}
variable (W : ∀ i, (J i) → Width)
  (hW : ∀ i, ∀ j, GoodWidthIn (s i) ((W i) j))
  (cg : ∀ i, LexMod.Cogen (fun j => widthTag E (s i) ((W i) j)))
include cg

theorem rel_of_split
    (r : ∀ (j : ∀ i, (J i)),
      (m.evalLink _).relIso (AddFun.Link.tensor fun i => (l i).evalLink ((W i) (j i)))
        (x.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i)))
        (y.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i)))) :
    Rel l m x y := by
  have e := x.rel_pushAlong l m
  suffices f : x.pushAlong l m = y from f ▸ e
  exact ext_of_split h W hW cg
    fun j => (e.split ..).unique (r j)

end

end XP

namespace XP₂

variable {s₁ s₂ : Scope} {t : Scope}
variable {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}
variable {F₁' : LexMod (widthChart E s₁) D} {F₂' : LexMod (widthChart E s₂) D}
variable {G : LexMod (widthChart E t) C} {G' : LexMod (widthChart E t) D}
variable {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'}
variable {P : AddFun C D} [P.LExact] {m : Link P G G'}
variable (h : FParts₂ s₁ s₂ t)

section

variable {Q₁ Q₂ : AddFun C D} [Q₁.LExact] [Q₂.LExact] {d : P.Pairing Q₁ Q₂}
variable {l₁ : Link Q₁ F₁ F₁'} {l₂ : Link Q₂ F₂ F₂'}

section
variable (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)

theorem PairRel.splitTo (r : PairRel d l₁ l₂ m x y) :
    (m.evalLink V).relIso (d.link (l₁.evalLink W₁) (l₂.evalLink W₂))
      (x.splitTo h W₁ W₂ V hW₁ hW₂ hv) (y.splitTo h W₁ W₂ V hW₁ hW₂ hv) :=
  r.via ..

theorem PairRel.split (r : PairRel d l₁ l₂ m x y) :
    (m.evalLink _).relIso (d.link (l₁.evalLink W₁) (l₂.evalLink W₂))
      (x.split h W₁ W₂ hW₁ hW₂) (y.split h W₁ W₂ hW₁ hW₂) :=
  r.splitTo ..

end

variable [XPUpgradeAPI]
variable {J₁ J₂ : Type}
variable (W₁ : J₁ → Width) (W₂ : J₂ → Width)
  (hW₁ : ∀ j, GoodWidthIn s₁ (W₁ j)) (hW₂ : ∀ j, GoodWidthIn s₂ (W₂ j))
  (cg₁ : LexMod.Cogen (fun j => widthTag E s₁ (W₁ j))) (cg₂ : LexMod.Cogen (fun j => widthTag E s₂ (W₂ j)))
include cg₁ cg₂

theorem pairRel_of_split
    (r : ∀ (j₁ : J₁) (j₂ : J₂),
      (m.evalLink _).relIso (d.link (l₁.evalLink (W₁ j₁)) (l₂.evalLink (W₂ j₂)))
        (x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂))
        (y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂))) :
    PairRel d l₁ l₂ m x y := by
  have e := x.pairRel_pushPairAlong d l₁ l₂ m
  suffices f : x.pushPairAlong d l₁ l₂ m = y from f ▸ e
  exact ext_of_split h W₁ W₂ hW₁ hW₂ cg₁ cg₂
    fun j₁ j₂ => (e.split ..).unique (r j₁ j₂)

end

section

variable [P.Monoidal]
variable {l₁ : Link P F₁ F₁'} {l₂ : Link P F₂ F₂'}

section
variable (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)

@[xfer] theorem Rel.splitTo (r : Rel l₁ l₂ m x y) :
    (m.evalLink V).relIso ((l₁.evalLink W₁).tens (l₂.evalLink W₂))
      (x.splitTo h W₁ W₂ V hW₁ hW₂ hv) (y.splitTo h W₁ W₂ V hW₁ hW₂ hv) :=
  r.via ..

@[xfer] theorem Rel.split (r : Rel l₁ l₂ m x y) :
    (m.evalLink _).relIso ((l₁.evalLink W₁).tens (l₂.evalLink W₂))
      (x.split h W₁ W₂ hW₁ hW₂) (y.split h W₁ W₂ hW₁ hW₂) :=
  r.splitTo ..

end

variable [XPUpgradeAPI]
variable {J₁ J₂ : Type}
variable (W₁ : J₁ → Width) (W₂ : J₂ → Width)
  (hW₁ : ∀ j, GoodWidthIn s₁ (W₁ j)) (hW₂ : ∀ j, GoodWidthIn s₂ (W₂ j))
  (cg₁ : LexMod.Cogen (fun j => widthTag E s₁ (W₁ j))) (cg₂ : LexMod.Cogen (fun j => widthTag E s₂ (W₂ j)))
include cg₁ cg₂

theorem rel_of_split
    (r : ∀ (j₁ : J₁) (j₂ : J₂),
      (m.evalLink _).relIso ((l₁.evalLink (W₁ j₁)).tens (l₂.evalLink (W₂ j₂)))
        (x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂))
        (y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂))) :
    Rel l₁ l₂ m x y := by
  have e := x.rel_pushAlong l₁ l₂ m
  suffices f : x.pushAlong l₁ l₂ m = y from f ▸ e
  exact ext_of_split h W₁ W₂ hW₁ hW₂ cg₁ cg₂
    fun j₁ j₂ => (e.split ..).unique (r j₁ j₂)

end

end XP₂

end OAI.NumberTheory.BSD.LexMod
