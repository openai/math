module

public import OAI.NumberTheory.BSD.C12.BLex.Push
public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C03.Strong.Tens
import OAI.NumberTheory.BSD.C06.XP.RelBasic

/-!
# External product and arithmetic map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG

variable {A B E : AC} [A.Tensor] [B.Tensor] [E.Tensor] {T : LexChart}

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, BLex (S i) A}
variable {G G' : ∀ i, BLex (S i) B}
variable {X X' : BLex T A} {Y Y' : BLex T B}
variable {x : XP p F X} {y : XP p G Y}
variable {x' : XP p F' X'} {y' : XP p G' Y'}
variable {P : AC.Map A B} [P.Monoidal]
variable {l : ∀ i, Link P (F i) (G i)} {l' : ∀ i, Link P (F' i) (G' i)}
variable {m : Link P X Y} {m' : Link P X' Y'}

/-- Compatibility of external products along links. -/
def Rel (l : ∀ i, Link P (F i) (G i)) (m : Link P X Y)
    (x : XP p F X) (y : XP p G Y) : Prop :=
  LexMod.XP.Rel (fun i => (l i).over) m.over x.over y.over

theorem Rel.over (h : Rel l m x y) :
    LexMod.XP.Rel (fun i => (l i).over) m.over x.over y.over := h

theorem Rel.iso (h : Rel l m x y) (U : ∀ i, (S i).Obj) :
    (m.on _).relIso (AC.Map.Link.tensor fun i => (l i).link (U i)) (x.iso U) (y.iso U) :=
  h.over.iso U

theorem Rel.gen (h : Rel l m x y) :
    LexMod.XP.Rel (fun i => (l i).gen) m.gen x.gen y.gen :=
  fun U => (h.iso U).fiber

theorem Rel.unique (h : Rel l m x y) {z} (k : Rel l m x z) : y = z :=
  ext (h.over.unique k.over)

section
variable (x l m)

def pushAlong : XP p G Y where
  over := x.over.pushAlong (fun i => (l i).over) m.over
  gen := x.gen.pushAlong (fun i => (l i).gen) m.gen
  comm := fun U => ((m.on _).mapIso (AC.Map.Link.tensor fun i => (l i).link (U i)) (x.iso U)).comm

@[simp] theorem pushAlong_over :
    (x.pushAlong l m).over = x.over.pushAlong (fun i => (l i).over) m.over := rfl
@[simp] theorem pushAlong_gen :
    (x.pushAlong l m).gen = x.gen.pushAlong (fun i => (l i).gen) m.gen := rfl

theorem rel_pushAlong : Rel l m x (x.pushAlong l m) :=
  x.over.rel_pushAlong (fun i => (l i).over) m.over

end

theorem Rel.eq (h : Rel l m x y) : x.pushAlong l m = y :=
  (x.rel_pushAlong l m).unique h

section
variable (x P)

def push : XP p (fun i => (F i).push P) (X.push P) where
  over := x.over.push P.C
  gen := x.gen.push P.G
  comm := by
    have e := (x.pushAlong (fun i => (F i).rootLink P) (X.rootLink P)).comm
    have hov : (x.pushAlong (fun i => (F i).rootLink P) (X.rootLink P)).over = x.over.push P.C :=
      (x.over.rel_push P.C).eq
    have hgen : (x.pushAlong (fun i => (F i).rootLink P) (X.rootLink P)).gen = x.gen.push P.G :=
      (x.gen.rel_push P.G).eq
    rw [hov, hgen] at e
    exact e

@[simp] theorem push_over : (x.push P).over = x.over.push P.C := rfl
@[simp] theorem push_gen : (x.push P).gen = x.gen.push P.G := rfl

theorem rel_push : Rel (fun i => (F i).rootLink P) (X.rootLink P) x (x.push P) :=
  x.over.rel_push P.C

end

theorem rel_iff :
    Rel l m x y ↔ (x.push P).IsMap y (fun i => (l i).iso.hom) m.iso.hom :=
  LexMod.XP.rel_iff

theorem Rel.via (h : Rel l m x y)
    (U : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ VB.prodTensor fun i => (U i).vb.pull (p i)) :
    (m.link V).relIso (AC.Map.Link.tensor fun i => (l i).link (U i))
      (x.via U V e) (y.via U V e) :=
  h.over.via U V e

theorem Rel.base (h : Rel l m x y) :
    (m.link T.baseObj).relIso
      (AC.Map.Link.tensor fun i => (l i).link (S i).baseObj) x.base y.base :=
  h.via ..

theorem Rel.mapApp
    (h : Rel l m x y) (h' : Rel l' m' x' y')
    {f : ∀ i, (F i).Hom (F' i)} {g : ∀ i, (G i).Hom (G' i)}
    (k : ∀ i, (l i).relHom (l' i) (f i) (g i))
    (U : ∀ i, (S i).Obj) :
    (m.link (.ofVB _)).relHom (m'.link (.ofVB _))
      (x.mapApp x' f U) (y.mapApp y' g U) :=
  h.over.mapApp h'.over (fun i => (k i).over) U

theorem IsMap.of_rel
    {f : ∀ i, (F i).Hom (F' i)} {t : X.Hom X'}
    {g : ∀ i, (G i).Hom (G' i)} {u : Y.Hom Y'}
    (w : x.IsMap x' f t)
    (h : Rel l m x y) (h' : Rel l' m' x' y')
    (k : ∀ i, (l i).relHom (l' i) (f i) (g i)) (r : m.relHom m' t u) :
    y.IsMap y' g u :=
  w.over.of_rel h.over h'.over (fun i => (k i).over) r.over

theorem IsMap.push
    {f : ∀ i, (F i).Hom (F' i)} {t : X.Hom X'}
    (w : x.IsMap x' f t)
    (P : AC.Map A B) [P.Monoidal] :
    (x.push P).IsMap (x'.push P) (fun i => (f i).push P) (t.push P) :=
  w.over.push P.C

theorem Rel.congr
    (h : Rel l m x y)
    {f : ∀ i, (F i).Iso (F' i)} {t : X.Iso X'}
    {g : ∀ i, (G i).Iso (G' i)} {u : Y.Iso Y'}
    (k : ∀ i, (l i).relIso (l' i) (f i) (g i)) (r : m.relIso m' t u) :
    Rel l' m' (x.congr f t) (y.congr g u) :=
  h.over.congr (fun i => (k i).over) r.over

section trans

variable {Q : AC.Map B E} [Q.Monoidal]
variable {H : ∀ i, BLex (S i) E} {Z : BLex T E}
variable {n : ∀ i, Link Q (G i) (H i)} {r : Link Q Y Z}
variable {z : XP p H Z}

theorem Rel.trans (h : Rel l m x y) (k : Rel n r y z) :
    Rel (fun i => (n i).comp (l i)) (r.comp m) x z :=
  h.over.trans k.over

theorem Rel.trans_iff (h : Rel l m x y) :
    Rel (fun i => (n i).comp (l i)) (r.comp m) x z ↔ Rel n r y z :=
  h.over.trans_iff

end trans

theorem rel_id (x : XP p F X) :
    Rel (fun i => Link.id (F i)) (Link.id X) x x :=
  x.over.rel_id

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : BLex S₁ A} {F₂ F₂' : BLex S₂ A}
variable {G₁ G₁' : BLex S₁ B} {G₂ G₂' : BLex S₂ B}
variable {X X' : BLex T A} {Y Y' : BLex T B}
variable {x : XP₂ p₁ p₂ F₁ F₂ X} {y : XP₂ p₁ p₂ G₁ G₂ Y}
variable {x' : XP₂ p₁ p₂ F₁' F₂' X'} {y' : XP₂ p₁ p₂ G₁' G₂' Y'}
variable {P : AC.Map A B} [P.Monoidal]
variable {l₁ : Link P F₁ G₁} {l₂ : Link P F₂ G₂} {l₁' : Link P F₁' G₁'} {l₂' : Link P F₂' G₂'}
variable {m : Link P X Y} {m' : Link P X' Y'}

/-- Compatibility of external products along links. -/
def Rel (l₁ : Link P F₁ G₁) (l₂ : Link P F₂ G₂) (m : Link P X Y)
    (x : XP₂ p₁ p₂ F₁ F₂ X) (y : XP₂ p₁ p₂ G₁ G₂ Y) : Prop :=
  LexMod.XP₂.Rel l₁.over l₂.over m.over x.over y.over

theorem Rel.over (h : Rel l₁ l₂ m x y) :
    LexMod.XP₂.Rel l₁.over l₂.over m.over x.over y.over := h

theorem Rel.iso (h : Rel l₁ l₂ m x y) (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (m.on _).relIso ((l₁.link U₁).tens (l₂.link U₂)) (x.iso U₁ U₂) (y.iso U₁ U₂) :=
  h.over.iso U₁ U₂

theorem Rel.gen (h : Rel l₁ l₂ m x y) :
    LexMod.XP₂.Rel l₁.gen l₂.gen m.gen x.gen y.gen :=
  fun U₁ U₂ => (h.iso U₁ U₂).fiber

theorem Rel.unique (h : Rel l₁ l₂ m x y) {z} (k : Rel l₁ l₂ m x z) : y = z :=
  ext (h.over.unique k.over)

section
variable (x l₁ l₂ m)

def pushAlong : XP₂ p₁ p₂ G₁ G₂ Y where
  over := x.over.pushAlong l₁.over l₂.over m.over
  gen := x.gen.pushAlong l₁.gen l₂.gen m.gen
  comm := fun U₁ U₂ => ((m.on _).mapIso ((l₁.link U₁).tens (l₂.link U₂)) (x.iso U₁ U₂)).comm

@[simp] theorem pushAlong_over :
    (x.pushAlong l₁ l₂ m).over = x.over.pushAlong l₁.over l₂.over m.over := rfl
@[simp] theorem pushAlong_gen : (x.pushAlong l₁ l₂ m).gen = x.gen.pushAlong l₁.gen l₂.gen m.gen := rfl

theorem rel_pushAlong : Rel l₁ l₂ m x (x.pushAlong l₁ l₂ m) :=
  x.over.rel_pushAlong l₁.over l₂.over m.over

end

theorem Rel.eq (h : Rel l₁ l₂ m x y) : x.pushAlong l₁ l₂ m = y :=
  (x.rel_pushAlong l₁ l₂ m).unique h

section
variable (x P)

def push : XP₂ p₁ p₂ (F₁.push P) (F₂.push P) (X.push P) where
  over := x.over.push P.C
  gen := x.gen.push P.G
  comm := by
    have e := (x.pushAlong (F₁.rootLink P) (F₂.rootLink P) (X.rootLink P)).comm
    have hov : (x.pushAlong (F₁.rootLink P) (F₂.rootLink P) (X.rootLink P)).over = x.over.push P.C :=
      (x.over.rel_push P.C).eq
    have hgen : (x.pushAlong (F₁.rootLink P) (F₂.rootLink P) (X.rootLink P)).gen = x.gen.push P.G :=
      (x.gen.rel_push P.G).eq
    rw [hov, hgen] at e
    exact e

@[simp] theorem push_over : (x.push P).over = x.over.push P.C := rfl
@[simp] theorem push_gen : (x.push P).gen = x.gen.push P.G := rfl

theorem rel_push : Rel (F₁.rootLink P) (F₂.rootLink P) (X.rootLink P) x (x.push P) :=
  x.over.rel_push P.C

end

theorem rel_iff :
    Rel l₁ l₂ m x y ↔ (x.push P).IsMap y l₁.iso.hom l₂.iso.hom m.iso.hom :=
  LexMod.XP₂.rel_iff

theorem Rel.via (h : Rel l₁ l₂ m x y)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂)) :
    (m.link V).relIso ((l₁.link U₁).tens (l₂.link U₂))
      (x.via U₁ U₂ V e) (y.via U₁ U₂ V e) :=
  h.over.via U₁ U₂ V e

theorem Rel.base (h : Rel l₁ l₂ m x y) :
    (m.link T.baseObj).relIso
      ((l₁.link S₁.baseObj).tens (l₂.link S₂.baseObj)) x.base y.base :=
  h.via ..

theorem Rel.mapApp
    (h : Rel l₁ l₂ m x y) (h' : Rel l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (m.link (.ofVB _)).relHom (m'.link (.ofVB _))
      (x.mapApp x' f₁ f₂ U₁ U₂) (y.mapApp y' g₁ g₂ U₁ U₂) :=
  h.over.mapApp h'.over k₁.over k₂.over U₁ U₂

theorem IsMap.of_rel
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'} {u : Y.Hom Y'}
    (w : x.IsMap x' f₁ f₂ t)
    (h : Rel l₁ l₂ m x y) (h' : Rel l₁' l₂' m' x' y')
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂) (r : m.relHom m' t u) :
    y.IsMap y' g₁ g₂ u :=
  w.over.of_rel h.over h'.over k₁.over k₂.over r.over

theorem IsMap.push
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    (w : x.IsMap x' f₁ f₂ t)
    (P : AC.Map A B) [P.Monoidal] :
    (x.push P).IsMap (x'.push P) (f₁.push P) (f₂.push P) (t.push P) :=
  w.over.push P.C

theorem Rel.congr
    (h : Rel l₁ l₂ m x y)
    {f₁ : F₁.Iso F₁'} {f₂ : F₂.Iso F₂'} {t : X.Iso X'}
    {g₁ : G₁.Iso G₁'} {g₂ : G₂.Iso G₂'} {u : Y.Iso Y'}
    (k₁ : l₁.relIso l₁' f₁ g₁) (k₂ : l₂.relIso l₂' f₂ g₂) (r : m.relIso m' t u) :
    Rel l₁' l₂' m' (x.congr f₁ f₂ t) (y.congr g₁ g₂ u) :=
  h.over.congr k₁.over k₂.over r.over

section trans

variable {Q : AC.Map B E} [Q.Monoidal]
variable {H₁ : BLex S₁ E} {H₂ : BLex S₂ E} {Z : BLex T E}
variable {n₁ : Link Q G₁ H₁} {n₂ : Link Q G₂ H₂} {r : Link Q Y Z}
variable {z : XP₂ p₁ p₂ H₁ H₂ Z}

theorem Rel.trans (h : Rel l₁ l₂ m x y) (k : Rel n₁ n₂ r y z) :
    Rel (n₁.comp l₁) (n₂.comp l₂) (r.comp m) x z :=
  h.over.trans k.over

theorem Rel.trans_iff (h : Rel l₁ l₂ m x y) :
    Rel (n₁.comp l₁) (n₂.comp l₂) (r.comp m) x z ↔ Rel n₁ n₂ r y z :=
  h.over.trans_iff

end trans

theorem rel_id (x : XP₂ p₁ p₂ F₁ F₂ X) :
    Rel (Link.id F₁) (Link.id F₂) (Link.id X) x x :=
  x.over.rel_id

end XP₂

end OAI.NumberTheory.BSD.BLex
