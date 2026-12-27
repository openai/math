module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f : R →+* S} {g : R →+* T} {k : R →+* U} {G H G' H' : GS R}

/-! Biextensions by Gₘ. The total space is a functor of points, presented
with an equivariant identification with the space of frames of a specified
line bundle (`line`, `frame`). Thus, by Yoneda, its pointwise laws are
algebraic. This duplicate presentation lets flip be strictly involutive. -/

structure Biext (G H : GS R) where
  obj {S : Type} [CommRing S] (f : R →+* S) : FrameGrid S (G.pt f) (H.pt f)
  map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) :
    (obj f).E → (obj g).E
  fst_map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) (x) :
    (obj g).fst (map i hi x) = G.map i hi ((obj f).fst x)
  snd_map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) (x) :
    (obj g).snd (map i hi x) = H.map i hi ((obj f).snd x)
  map_h {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) {x y} :
    (obj f).snd x = (obj f).snd y →
    map i hi ((obj f).h.add x y) = (obj g).h.add (map i hi x) (map i hi y)
  map_v {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) {x y} :
    (obj f).fst x = (obj f).fst y →
    map i hi ((obj f).v.add x y) = (obj g).v.add (map i hi x) (map i hi y)

  line : LineBundle (G.space.prod H.space)
  frame {S : Type} [CommRing S] {f : R →+* S} : (obj f).E ≃ line.Total f
  point_frame {S : Type} [CommRing S] {f : R →+* S} (x) : (frame x).point = ((obj f).fst x, (obj f).snd x)
  frame_smul {S : Type} [CommRing S] {f : R →+* S} (r : Sˣ) (x : (obj f).E) : frame (r • x) = r • frame x
  frame_map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) (x) :
    frame (map i hi x) = line.mapTotal i hi (frame x)

namespace Biext

@[instance_reducible]
def bc (P : Biext G H) (a : R →+* S) : Biext (G.bc a) (H.bc a) where
  obj b := P.obj (b.comp a)
  map i h := P.map i (right_whisker a h)
  fst_map i h := P.fst_map i (right_whisker a h)
  snd_map i h := P.snd_map i (right_whisker a h)
  map_h i h := P.map_h i (right_whisker a h)
  map_v i h := P.map_v i (right_whisker a h)
  line := P.line.bc a
  frame := P.frame
  point_frame := P.point_frame
  frame_smul := P.frame_smul
  frame_map i h := P.frame_map i (right_whisker a h)

/-- A witness that two morphisms are adjoint via the biextensions. -/
structure Adjoint (P : Biext G H) (Q : Biext G' H')
    (u : G ⟶ G') (v : H' ⟶ H) where
  graph {S : Type} [CommRing S] (f : R →+* S) :
    (P.obj f).Graph (Q.obj f) (u.app f) (v.app f)

  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (hi : i.comp f = g) {x y} :
    (graph f).rel x y → (graph g).rel (P.map i hi x) (Q.map i hi y)

/-- Existence of an adjoint square. -/
def IsAdjoint (P : Biext G H) (Q : Biext G' H') (u : G ⟶ G') (v : H' ⟶ H) : Prop :=
  Nonempty (Adjoint P Q u v)

namespace Exchange

variable {X Y : Sch R}

@[instance_reducible]
def swap (X Y : Sch R) : X.prod Y ⟶ Y.prod X where
  app _ := Prod.swap
  naturality _ _ _ := rfl

def equivalence (L : LineBundle (X.prod Y)) :
    L.Total f ≃ (L.pull (swap Y X)).Total f where
  toFun x := ⟨x.point.swap, x.frame⟩
  invFun x := ⟨x.point.swap, x.frame⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Exchange

@[instance_reducible]
def flip (P : Biext G H) : Biext H G where
  obj f := (P.obj f).flip
  map i h := P.map i h
  fst_map := P.snd_map
  snd_map := P.fst_map
  map_h := P.map_v
  map_v := P.map_h
  line := P.line.pull (Exchange.swap _ _)
  frame := P.frame.trans (Exchange.equivalence P.line)
  point_frame x := congrArg Prod.swap (P.point_frame x)
  frame_smul r x := congrArg (Exchange.equivalence P.line) (P.frame_smul r x)
  frame_map i h x := congrArg (Exchange.equivalence P.line) (P.frame_map i h x)

theorem flip_flip (P : Biext G H) : P.flip.flip = P := rfl

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
