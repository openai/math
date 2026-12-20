module

public import OAI.NumberTheory.BSD.C06.XP.Defs
public import OAI.NumberTheory.BSD.Cat.Pairing
public import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Push and links for external products

Postcomposition by a monoidal, left-exact additive functor.
In the binary case, allow also a triple of additive functors with
a pairing (e.g. to transport tests and inputs somewhat differently).

* `x.push P`: strict push.
* More flexibly, `XP.Rel` compares two given XP structures `x` and
  `y` with given input links and output link. They are related iff
  `x.push P` and `y` are intertwined by that tuple of isomorphisms
  (`IsMap`). Also, `y` can always be constructed from `x` and links.
* For fixed input links and given `x` and `y`, in suitable geometry
  there is a unique output link relating `x` and `y`; by comparison
  (later).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness ShaFiniteness.Stage AG

private theorem relMap {S : LexChart} {C D : Stage} {P : AddFun C D} [P.LExact]
    {F : LexMod S C} {G : LexMod S D} (l : Link P F G) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (l.link U).relHom (l.link V) (F.map U V f) (G.map U V f) :=
  (AddFun.Link.relHom_iff _ _).mpr (l.naturality U V f)

variable {C D : Stage} [C.Tensor] [D.Tensor] {T : LexChart}

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F : ∀ i, LexMod (S i) C} {G : LexMod T C}
variable {F' : ∀ i, LexMod (S i) D} {G' : LexMod T D}

section push
variable (x : XP p F G) (P : AddFun C D) [P.LExact] [P.Monoidal]

/-- Strict push. -/
def push : XP p (fun i => (F i).push P) (G.push P) where
  iso U := (P.mapIso (x.iso U)).trans (P.tensorIso _)
  naturality U V f := by
    exact (((Sq.mk (x.naturality U V f)).map P).vert
      (P.tensorIso_sq fun i => (F i).map (U i) (V i) (f i))).w

theorem push_iso (U : ∀ i, (S i).Obj) :
    (x.push P).iso U = (P.mapIso (x.iso U)).trans (P.tensorIso _) := rfl

end push

variable {P : AddFun C D} [P.LExact] [P.Monoidal]
variable {l : ∀ i, Link P (F i) (F' i)} {m : Link P G G'}
variable {x : XP p F G} {y : XP p F' G'}

/-- Compatibility of external product structures with links. -/
def Rel (l : ∀ i, Link P (F i) (F' i)) (m : Link P G G')
    (x : XP p F G) (y : XP p F' G') : Prop :=
  ∀ U, (m.link (.ofVB _)).relIso (.tensor fun i => (l i).link (U i)) (x.iso U) (y.iso U)

theorem rel_iff :
    Rel l m x y ↔ (x.push P).IsMap y (fun i => (l i).hom) m.hom :=
  ⟨fun h U => (h U).hom.comm.symm,
    fun h U => (AddFun.Link.relHom_iff _ _).mpr (h U).symm⟩

theorem rel_push (x : XP p F G) (P : AddFun C D) [P.LExact] [P.Monoidal] :
    Rel (P := P) (fun _ => .refl _) (.refl _) x (x.push P) := by
  refine rel_iff.mpr fun U => ?_
  rw [show Obj.Hom.tensor (fun i => (Iso.refl ((F i).push P)).hom.app (U i)) = Obj.id _
      from Obj.tensor_id _]
  rfl

theorem Rel.unique (h : Rel l m x y) {z : XP p F' G'} (k : Rel l m x z) : y = z :=
  ext fun U => (h U).unique (k U)

/-- Push along given links. -/
def pushAlong (x : XP p F G) (l : ∀ i, Link P (F i) (F' i)) (m : Link P G G') :
    XP p F' G' where
  iso U :=
    (m.link _).mapIso (.tensor fun i => (l i).link (U i)) (x.iso U)
  naturality U V f := by
    have riso := fun W => (m.link (.ofVB _)).rel_mapIso
      (.tensor fun i => (l i).link (W i)) (x.iso W)
    have rf := AddFun.Link.relHom.tensor fun i => relMap (l i) (U i) (V i) (f i)
    exact ((riso V).hom.comp (relMap m _ _ _)).congr_eq
      (rf.comp (riso U).hom) (x.naturality U V f)

theorem rel_pushAlong (x : XP p F G) (l : ∀ i, Link P (F i) (F' i)) (m : Link P G G') :
    Rel l m x (x.pushAlong l m) := fun _ => rfl

theorem Rel.eq (h : Rel l m x y) : x.pushAlong l m = y :=
  (x.rel_pushAlong l m).unique h

end XP

namespace XP₂

variable {S₁ S₂ : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F : LexMod S₁ C} {G : LexMod S₂ C} {H : LexMod T C}
variable {F' : LexMod S₁ D} {G' : LexMod S₂ D} {H' : LexMod T D}
variable {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
variable {P L R : AddFun C D} [P.LExact] [L.LExact] [R.LExact]

section pushPair

variable {d : P.Pairing L R}

section
variable (x d)

/-- Strict push (along a pairing). -/
def pushPair : XP₂ p q (F.push L) (G.push R) (H.push P) where
  iso U V := (P.mapIso (x.iso U V)).trans (d.iso _ _)
  naturality U U' V V' f g :=
    (((Sq.mk (x.naturality U U' V V' f g)).map P).vert (d.nat _ _)).w

theorem pushPair_iso (U : S₁.Obj) (V : S₂.Obj) :
    (x.pushPair d).iso U V = (P.mapIso (x.iso U V)).trans (d.iso _ _) := rfl

end

/-- Compatibility with links, along a pairing. -/
def PairRel (d : P.Pairing L R) (l : Link L F F') (r : Link R G G') (m : Link P H H')
    (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') : Prop :=
  ∀ U V, (m.link (.ofVB _)).relIso (d.link (l.link U) (r.link V)) (x.iso U V) (y.iso U V)

variable {l : Link L F F'} {r : Link R G G'} {m : Link P H H'}

theorem pairRel_iff :
    PairRel d l r m x y ↔ (x.pushPair d).IsMap y l.hom r.hom m.hom :=
  ⟨fun h U V => (h U V).hom.comm.symm,
    fun h U V => (AddFun.Link.relHom_iff _ _).mpr (h U V).symm⟩

theorem pairRel_pushPair (x : XP₂ p q F G H) (d : P.Pairing L R) :
    PairRel d (.refl _) (.refl _) (.refl _) x (x.pushPair d) := by
  refine pairRel_iff.mpr fun U V => ?_
  rw [show (Iso.refl (F.push L)).hom.app U ⊗ₕ (Iso.refl (G.push R)).hom.app V =
      Obj.id _ from Obj.id_tens_id _ _]
  rfl

theorem PairRel.unique (h : PairRel d l r m x y) {z : XP₂ p q F' G' H'}
    (k : PairRel d l r m x z) : y = z :=
  ext fun U V => (h U V).unique (k U V)

/-- Push along given links, along a pairing. -/
def pushPairAlong (x : XP₂ p q F G H) (d : P.Pairing L R) (l : Link L F F')
    (r : Link R G G') (m : Link P H H') : XP₂ p q F' G' H' where
  iso U V := (m.link _).mapIso (d.link (l.link U) (r.link V)) (x.iso U V)
  naturality U U' V V' f g := by
    have riso := fun W Z => (m.link (.ofVB _)).rel_mapIso
      (d.link (l.link W) (r.link Z)) (x.iso W Z)
    exact ((riso U' V').hom.comp (relMap m _ _ _)).congr_eq
      ((d.relHom (relMap l U U' f) (relMap r V V' g)).comp (riso U V).hom)
      (x.naturality U U' V V' f g)

theorem pairRel_pushPairAlong (x : XP₂ p q F G H) (d : P.Pairing L R) (l : Link L F F')
    (r : Link R G G') (m : Link P H H') :
    PairRel d l r m x (x.pushPairAlong d l r m) := fun _ _ => rfl

theorem PairRel.eq (h : PairRel d l r m x y) : x.pushPairAlong d l r m = y :=
  (x.pairRel_pushPairAlong d l r m).unique h

end pushPair

variable [P.Monoidal]

def push (x : XP₂ p q F G H) (P : AddFun C D) [P.LExact] [P.Monoidal] :
    XP₂ p q (F.push P) (G.push P) (H.push P) :=
  x.pushPair P.pairing

theorem push_iso (x : XP₂ p q F G H) (P : AddFun C D) [P.LExact] [P.Monoidal]
    (U : S₁.Obj) (V : S₂.Obj) :
    (x.push P).iso U V = (P.mapIso (x.iso U V)).trans (P.tensIso _ _) := rfl

/-- Compatibility of external product structures with links. -/
def Rel (l : Link P F F') (r : Link P G G') (m : Link P H H')
    (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') : Prop :=
  ∀ U V, (m.link (.ofVB _)).relIso ((l.link U).tens (r.link V)) (x.iso U V) (y.iso U V)

variable {l : Link P F F'} {r : Link P G G'} {m : Link P H H'}

theorem Rel.pairRel (h : Rel l r m x y) : PairRel P.pairing l r m x y := h

theorem rel_iff :
    Rel l r m x y ↔ (x.push P).IsMap y l.hom r.hom m.hom :=
  pairRel_iff (d := P.pairing)

theorem rel_push (x : XP₂ p q F G H) (P : AddFun C D) [P.LExact] [P.Monoidal] :
    Rel (P := P) (.refl _) (.refl _) (.refl _) x (x.push P) :=
  pairRel_pushPair x P.pairing

theorem Rel.unique (h : Rel l r m x y) {z : XP₂ p q F' G' H'} (k : Rel l r m x z) :
    y = z :=
  h.pairRel.unique k

def pushAlong (x : XP₂ p q F G H) (l : Link P F F')
    (r : Link P G G') (m : Link P H H') : XP₂ p q F' G' H' :=
  x.pushPairAlong P.pairing l r m

theorem rel_pushAlong (x : XP₂ p q F G H) (l : Link P F F')
    (r : Link P G G') (m : Link P H H') :
    Rel l r m x (x.pushAlong l r m) :=
  x.pairRel_pushPairAlong P.pairing l r m

theorem Rel.eq (h : Rel l r m x y) : x.pushAlong l r m = y := h.pairRel.eq

end XP₂

end OAI.NumberTheory.BSD.LexMod
