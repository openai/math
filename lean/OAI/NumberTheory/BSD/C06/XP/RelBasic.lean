module

public import OAI.NumberTheory.BSD.C06.XP.RelDefs
public import OAI.NumberTheory.BSD.C06.XP.Basic
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.C06.Lex.Push
import OAI.NumberTheory.BSD.Cat.NaryCompose
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# External product operations with links: basics

* `Rel.iso`, `.via`, `.base`, `.congr`.
* Morphism transport: `IsMap.of_rel`, `IsMap.push`.
* Composition of links: `Rel.trans`.
* Also `PairRel` versions of some lemmas.
-/

public section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness Stage AG

variable {T : LexChart}
variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, LexMod (S i) C}
variable {G G' : ∀ i, LexMod (S i) D}
variable {X X' : LexMod T C} {Y Y' : LexMod T D}
variable {P : AddFun C D} [P.LExact]
variable {x : XP p F X} {y : XP p G Y}
variable {x' : XP p F' X'} {y' : XP p G' Y'}
variable {m : Link P X Y} {m' : Link P X' Y'}

variable [P.Monoidal]
variable {l : ∀ i, Link P (F i) (G i)}
variable {l' : ∀ i, Link P (F' i) (G' i)}

@[xfer] theorem Rel.iso (h : Rel l m x y)
    (U : ∀ i, (S i).Obj) :
    (m.link (.ofVB _)).relIso (AddFun.Link.tensor fun i => (l i).link (U i))
      (x.iso U) (y.iso U) :=
  h U

@[xfer] theorem Rel.via (h : Rel l m x y)
    (U : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ VB.prodTensor fun i => (U i).vb.pull (p i)) :
    (m.link V).relIso (AddFun.Link.tensor fun i => (l i).link (U i))
      (x.via U V e) (y.via U V e) := by
  rw [XP.via, XP.via]
  exact (m.rel_mapIsoObj V (.ofVB _) e).trans (h U)

@[xfer] theorem Rel.base (h : Rel l m x y) :
    (m.link T.baseObj).relIso
      (AddFun.Link.tensor fun i => (l i).link (S i).baseObj) x.base y.base :=
  h.via ..

@[xfer] theorem Rel.mapApp
    (h : Rel l m x y) (h' : Rel l' m' x' y')
    {f : ∀ i, (F i).Hom (F' i)} {g : ∀ i, (G i).Hom (G' i)}
    (k : ∀ i, (l i).relHom (l' i) (f i) (g i))
    (U : ∀ i, (S i).Obj) :
    (m.link (.ofVB _)).relHom (m'.link (.ofVB _))
      (x.mapApp x' f U) (y.mapApp y' g U) :=
  (h' U).symm.hom.comp ((AddFun.Link.relHom.tensor (fun i => (k i).app (U i))).comp (h U).hom)

theorem IsMap.of_rel
    {f : ∀ i, (F i).Hom (F' i)} {t : X.Hom X'}
    {g : ∀ i, (G i).Hom (G' i)} {u : Y.Hom Y'}
    (w : x.IsMap x' f t)
    (h : Rel l m x y) (h' : Rel l' m' x' y')
    (k : ∀ i, (l i).relHom (l' i) (f i) (g i)) (r : m.relHom m' t u) :
    y.IsMap y' g u :=
  (isMap_iff ..).mpr fun U =>
    (r.on _).congr_eq (h.mapApp h' k U) (w.app U)

theorem IsMap.push
    {f : ∀ i, (F i).Hom (F' i)} {t : X.Hom X'}
    (w : x.IsMap x' f t)
    (P : AddFun C D) [P.LExact] [P.Monoidal] :
    (x.push P).IsMap (x'.push P) (fun i => (f i).push P) (t.push P) :=
  w.of_rel (x.rel_push P) (x'.rel_push P) (fun i => Link.rel_push P (f i)) (Link.rel_push P t)

@[xfer] theorem Rel.congr
    (h : Rel l m x y)
    {f : ∀ i, (F i).Iso (F' i)} {t : X.Iso X'}
    {g : ∀ i, (G i).Iso (G' i)} {u : Y.Iso Y'}
    (k : ∀ i, (l i).relIso (l' i) (f i) (g i)) (r : m.relIso m' t u) :
    Rel l' m' (x.congr f t) (y.congr g u) :=
  fun U =>
    (r.on _).symm.trans ((h U).trans
      (AddFun.Link.relIso.tensor (fun i => (k i).app (U i))))

section trans

variable {Q : AddFun D E} [Q.LExact] [Q.Monoidal]
variable {H : ∀ i, LexMod (S i) E} {Z : LexMod T E}
variable {n : ∀ i, Link Q (G i) (H i)} {r : Link Q Y Z}
variable {z : XP p H Z}

theorem Rel.trans (h : Rel l m x y) (k : Rel n r y z) :
    Rel (fun i => (n i).comp (l i)) (r.comp m) x z := by
  intro U
  have a := (h U).trans_link (k U)
  rw [AddFun.Link.comp_tensor] at a
  exact a

theorem Rel.trans_iff (h : Rel l m x y) :
    Rel (fun i => (n i).comp (l i)) (r.comp m) x z ↔ Rel n r y z := by
  refine ⟨fun k => ?_, h.trans⟩
  have hz := y.rel_pushAlong n r
  exact (k.unique (h.trans hz)).symm ▸ hz

end trans

theorem rel_id (x : XP p F X) :
    Rel (fun i => Link.id (F i)) (Link.id X) x x := by
  intro U
  simp only [Link.id_link, AddFun.Link.tensor_idLink]
  exact AddFun.Link.id_map _

theorem rel_pull {Q : AddFun C D} [Q.LExact] [Q.Monoidal]
    {e : Q.NatIso P} (he : e.IsMonoidal) :
    Rel (fun i => (l i).pull e) (m.pull e) x y ↔ Rel l m x y := by
  simp only [Rel, Link.pull_link, ← AddFun.Link.pull_tensor _ e he,
    AddFun.Link.pull_relIso]

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : LexMod S₁ C} {F₂ F₂' : LexMod S₂ C}
variable {G₁ G₁' : LexMod S₁ D} {G₂ G₂' : LexMod S₂ D}
variable {X X' : LexMod T C} {Y Y' : LexMod T D}
variable {P : AddFun C D} [P.LExact]
variable {x : XP₂ p₁ p₂ F₁ F₂ X} {y : XP₂ p₁ p₂ G₁ G₂ Y}
variable {x' : XP₂ p₁ p₂ F₁' F₂' X'} {y' : XP₂ p₁ p₂ G₁' G₂' Y'}
variable {m : Link P X Y} {m' : Link P X' Y'}

section pairing

variable {Q₁ Q₂ : AddFun C D} [Q₁.LExact] [Q₂.LExact] {d : P.Pairing Q₁ Q₂}
variable {l₁ : Link Q₁ F₁ G₁} {l₂ : Link Q₂ F₂ G₂}
variable {l₁' : Link Q₁ F₁' G₁'} {l₂' : Link Q₂ F₂' G₂'}

theorem PairRel.via (h : PairRel d l₁ l₂ m x y)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂)) :
    (m.link V).relIso (d.link (l₁.link U₁) (l₂.link U₂)) (x.via U₁ U₂ V e) (y.via U₁ U₂ V e) := by
  rw [XP₂.via, XP₂.via]
  exact (m.rel_mapIsoObj V (.ofVB _) e).trans (h U₁ U₂)

theorem PairRel.base (h : PairRel d l₁ l₂ m x y) :
    (m.link T.baseObj).relIso (d.link (l₁.link S₁.baseObj) (l₂.link S₂.baseObj)) x.base y.base :=
  h.via ..

theorem PairRel.mapApp
    (h : PairRel d l₁ l₂ m x y) (h' : PairRel d l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂) (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (m.link (.ofVB _)).relHom (m'.link (.ofVB _))
      (x.mapApp x' f₁ f₂ U₁ U₂) (y.mapApp y' g₁ g₂ U₁ U₂) :=
  (h' U₁ U₂).symm.hom.comp ((d.relHom (k₁.app U₁) (k₂.app U₂)).comp (h U₁ U₂).hom)

theorem IsMap.of_pairRel
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'} {u : Y.Hom Y'}
    (w : x.IsMap x' f₁ f₂ t)
    (h : PairRel d l₁ l₂ m x y) (h' : PairRel d l₁' l₂' m' x' y')
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂) (r : m.relHom m' t u) :
    y.IsMap y' g₁ g₂ u :=
  (isMap_iff ..).mpr fun U₁ U₂ =>
    (r.on _).congr_eq (h.mapApp h' k₁ k₂ U₁ U₂) (w.app U₁ U₂)

theorem IsMap.pushPair
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    (w : x.IsMap x' f₁ f₂ t) (d : P.Pairing Q₁ Q₂) :
    (x.pushPair d).IsMap (x'.pushPair d) (f₁.push Q₁) (f₂.push Q₂) (t.push P) :=
  w.of_pairRel (x.pairRel_pushPair d) (x'.pairRel_pushPair d)
    (Link.rel_push Q₁ f₁) (Link.rel_push Q₂ f₂) (Link.rel_push P t)

end pairing

variable [P.Monoidal]
variable {l₁ : Link P F₁ G₁} {l₂ : Link P F₂ G₂}
variable {l₁' : Link P F₁' G₁'} {l₂' : Link P F₂' G₂'}

@[xfer] theorem Rel.iso (h : Rel l₁ l₂ m x y)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (m.link (.ofVB _)).relIso ((l₁.link U₁).tens (l₂.link U₂))
      (x.iso U₁ U₂) (y.iso U₁ U₂) :=
  h U₁ U₂

@[xfer] theorem Rel.via (h : Rel l₁ l₂ m x y)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ (U₁.vb.pull p₁).tensor (U₂.vb.pull p₂)) :
    (m.link V).relIso ((l₁.link U₁).tens (l₂.link U₂))
      (x.via U₁ U₂ V e) (y.via U₁ U₂ V e) :=
  h.pairRel.via ..

@[xfer] theorem Rel.base (h : Rel l₁ l₂ m x y) :
    (m.link T.baseObj).relIso
      ((l₁.link S₁.baseObj).tens (l₂.link S₂.baseObj)) x.base y.base :=
  h.via ..

@[xfer] theorem Rel.mapApp
    (h : Rel l₁ l₂ m x y) (h' : Rel l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂)
    (U₁ : S₁.Obj) (U₂ : S₂.Obj) :
    (m.link (.ofVB _)).relHom (m'.link (.ofVB _))
      (x.mapApp x' f₁ f₂ U₁ U₂) (y.mapApp y' g₁ g₂ U₁ U₂) :=
  h.pairRel.mapApp h'.pairRel k₁ k₂ U₁ U₂

theorem IsMap.of_rel
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'} {u : Y.Hom Y'}
    (w : x.IsMap x' f₁ f₂ t)
    (h : Rel l₁ l₂ m x y) (h' : Rel l₁' l₂' m' x' y')
    (k₁ : l₁.relHom l₁' f₁ g₁) (k₂ : l₂.relHom l₂' f₂ g₂) (r : m.relHom m' t u) :
    y.IsMap y' g₁ g₂ u :=
  w.of_pairRel h.pairRel h'.pairRel k₁ k₂ r

theorem IsMap.push
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {t : X.Hom X'}
    (w : x.IsMap x' f₁ f₂ t)
    (P : AddFun C D) [P.LExact] [P.Monoidal] :
    (x.push P).IsMap (x'.push P) (f₁.push P) (f₂.push P) (t.push P) :=
  w.pushPair P.pairing

@[xfer] theorem Rel.congr
    (h : Rel l₁ l₂ m x y)
    {f₁ : F₁.Iso F₁'} {f₂ : F₂.Iso F₂'} {t : X.Iso X'}
    {g₁ : G₁.Iso G₁'} {g₂ : G₂.Iso G₂'} {u : Y.Iso Y'}
    (k₁ : l₁.relIso l₁' f₁ g₁) (k₂ : l₂.relIso l₂' f₂ g₂) (r : m.relIso m' t u) :
    Rel l₁' l₂' m' (x.congr f₁ f₂ t) (y.congr g₁ g₂ u) :=
  fun U₁ U₂ =>
    (r.on _).symm.trans ((h U₁ U₂).trans
      (AddFun.Link.relIso.tens (k₁.app U₁) (k₂.app U₂)))

section trans

variable {Q : AddFun D E} [Q.LExact] [Q.Monoidal]
variable {H₁ : LexMod S₁ E} {H₂ : LexMod S₂ E} {Z : LexMod T E}
variable {n₁ : Link Q G₁ H₁} {n₂ : Link Q G₂ H₂} {r : Link Q Y Z}
variable {z : XP₂ p₁ p₂ H₁ H₂ Z}

theorem Rel.trans (h : Rel l₁ l₂ m x y) (k : Rel n₁ n₂ r y z) :
    Rel (n₁.comp l₁) (n₂.comp l₂) (r.comp m) x z := by
  intro U₁ U₂
  have a := (h U₁ U₂).trans_link (k U₁ U₂)
  rw [AddFun.Link.tens_comp] at a
  exact a

theorem Rel.trans_iff (h : Rel l₁ l₂ m x y) :
    Rel (n₁.comp l₁) (n₂.comp l₂) (r.comp m) x z ↔ Rel n₁ n₂ r y z := by
  refine ⟨fun k => ?_, h.trans⟩
  have hz := y.rel_pushAlong n₁ n₂ r
  exact (k.unique (h.trans hz)).symm ▸ hz

end trans

theorem rel_id (x : XP₂ p₁ p₂ F₁ F₂ X) :
    Rel (Link.id F₁) (Link.id F₂) (Link.id X) x x := by
  intro U₁ U₂
  simp only [Link.id_link, AddFun.Link.tens_id]
  exact AddFun.Link.id_map _

theorem rel_pull {Q : AddFun C D} [Q.LExact] [Q.Monoidal]
    {e : Q.NatIso P} (he : e.IsMonoidal) :
    Rel (l₁.pull e) (l₂.pull e) (m.pull e) x y ↔ Rel l₁ l₂ m x y := by
  simp only [Rel, Link.pull_link, ← AddFun.Link.tens_pull _ _ he,
    AddFun.Link.pull_relIso]

end XP₂

end OAI.NumberTheory.BSD.LexMod
