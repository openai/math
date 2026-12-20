module

public import OAI.NumberTheory.BSD.C06.XP.Map
public import OAI.NumberTheory.BSD.C06.XP.RelBasic

/-!
# External product comparison and links

In particular, in suitable product geometry, given links between factors there is a unique link
between the external products satisfying the compatibility
(`Rel`, or `PairRel` in the binary pairing case).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage

variable [LexCogenAPI] {T : LexChart}
variable {C D : Stage} [C.Tensor] [D.Tensor]

namespace XP

variable {ι : Type} [Finite ι] {S : ι → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X}
variable {F F' : ∀ i, LexMod (S i) C}
variable {G G' : ∀ i, LexMod (S i) D}
variable {X X' : LexMod T C} {Y Y' : LexMod T D}
variable {x : XP p F X} {y : XP p G Y}
variable {x' : XP p F' X'} {y' : XP p G' Y'}
variable {P : AddFun C D} [P.LExact]
variable {m : Link P X Y} {m' : Link P X' Y'}

section

variable [P.Monoidal]
variable {l : ∀ i, Link P (F i) (G i)} {l' : ∀ i, Link P (F' i) (G' i)}

theorem Rel.unique_link {n : Link P X Y}
    (h : Rel l m x y) (k : Rel l n x y)
    (c : SplitCogen p) : m = n :=
  Iso.hom_injective ((rel_iff.mp h).unique (rel_iff.mp k) c)

section

variable (x y l)
variable (hy : DenseFor p (X.push P) Y)

/-- The link induced on external products by links on factors. -/
def mapLink : Link P X Y :=
  (x.push P).mapIso y hy l

theorem rel_mapLink : Rel l (x.mapLink y l hy) x y :=
  rel_iff.mpr ((x.push P).isMap_mapIso y hy l)

include hy in
theorem exists_rel : ∃ m, Rel l m x y :=
  ⟨_, x.rel_mapLink y l hy⟩

end

theorem Rel.map
    (h : Rel l m x y) (k : Rel l' m' x' y')
    {f : ∀ i, (F i).Hom (F' i)} {g : ∀ i, (G i).Hom (G' i)}
    (hx : DenseFor p X X')
    (r : ∀ i, (l i).relHom (l' i) (f i) (g i)) :
    m.relHom m' (x.map x' f) (y.map y' g) :=
  (m.relHom_iff _).mpr
    (((x.isMap_map x' hx f).of_rel h k r (m.rel_map _ _)).eq_map hx.toSplitCogen)

@[xfer] theorem Rel.mapIso
    (h : Rel l m x y) (k : Rel l' m' x' y')
    {f : ∀ i, (F i).Iso (F' i)} {g : ∀ i, (G i).Iso (G' i)}
    (hx : DenseFor p X X') (hy : DenseFor p Y Y')
    (r : ∀ i, (l i).relIso (l' i) (f i) (g i)) :
    m.relIso m' (x.mapIso x' hx f) (y.mapIso y' hy g) :=
  h.map k hx (fun i => (r i).hom)

@[xfer] theorem Rel.compare
    {x' : XP p F X'} {y' : XP p G Y'}
    (h : Rel l m x y) (k : Rel l m' x' y')
    (hx : DenseFor p X X') (hy : DenseFor p Y Y') :
    m.relIso m' (x.compare x' hx) (y.compare y' hy) :=
  h.mapIso k hx hy (fun i => (l i).rel_refl)

theorem Rel.relHom
    (h : Rel l m x y) (k : Rel l' m' x' y')
    {f : ∀ i, (F i).Hom (F' i)} {g : ∀ i, (G i).Hom (G' i)}
    {a : X.Hom X'} {b : Y.Hom Y'}
    (ha : x.IsMap x' f a) (hb : y.IsMap y' g b)
    (c : SplitCogen p) (r : ∀ i, (l i).relHom (l' i) (f i) (g i)) :
    m.relHom m' a b :=
  (m.relHom_iff _).mpr
    ((ha.of_rel h k r (m.rel_map _ _)).unique hb c)

end

end XP

namespace XP₂

variable {S₁ S₂ : LexChart}
variable {p₁ : AG.Hom T.X S₁.X} {p₂ : AG.Hom T.X S₂.X}
variable {F₁ F₁' : LexMod S₁ C} {F₂ F₂' : LexMod S₂ C}
variable {G₁ G₁' : LexMod S₁ D} {G₂ G₂' : LexMod S₂ D}
variable {X X' : LexMod T C} {Y Y' : LexMod T D}
variable {x : XP₂ p₁ p₂ F₁ F₂ X} {y : XP₂ p₁ p₂ G₁ G₂ Y}
variable {x' : XP₂ p₁ p₂ F₁' F₂' X'} {y' : XP₂ p₁ p₂ G₁' G₂' Y'}
variable {P : AddFun C D} [P.LExact]
variable {m : Link P X Y} {m' : Link P X' Y'}

section

variable {Q₁ Q₂ : AddFun C D} [Q₁.LExact] [Q₂.LExact] {d : P.Pairing Q₁ Q₂}
variable {l₁ : Link Q₁ F₁ G₁} {l₂ : Link Q₂ F₂ G₂} {l₁' : Link Q₁ F₁' G₁'} {l₂' : Link Q₂ F₂' G₂'}

theorem PairRel.unique_link {n : Link P X Y}
    (h : PairRel d l₁ l₂ m x y) (k : PairRel d l₁ l₂ n x y)
    (c : SplitCogen₂ p₁ p₂) : m = n :=
  Iso.hom_injective ((pairRel_iff.mp h).unique (pairRel_iff.mp k) c)

section

variable (x y d l₁ l₂)
variable (hy : SplitDense₂ p₁ p₂)

/-- The link induced on external products by links on factors. -/
def mapPairLink : Link P X Y :=
  (x.pushPair d).mapIso y hy l₁ l₂

theorem pairRel_mapPairLink : PairRel d l₁ l₂ (x.mapPairLink y d l₁ l₂ hy) x y :=
  pairRel_iff.mpr ((x.pushPair d).isMap_mapIso y hy l₁ l₂)

include hy in
theorem exists_pairRel : ∃ m, PairRel d l₁ l₂ m x y :=
  ⟨_, x.pairRel_mapPairLink y d l₁ l₂ hy⟩

end

theorem PairRel.map
    (h : PairRel d l₁ l₂ m x y) (k : PairRel d l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    (hx : SplitDense₂ p₁ p₂)
    (r₁ : l₁.relHom l₁' f₁ g₁) (r₂ : l₂.relHom l₂' f₂ g₂) :
    m.relHom m' (x.map x' f₁ f₂) (y.map y' g₁ g₂) :=
  (m.relHom_iff _).mpr
    (((x.isMap_map x' hx f₁ f₂).of_pairRel h k r₁ r₂ (m.rel_map _ _)).eq_map hx.toSplitCogen₂)

theorem PairRel.mapIso
    (h : PairRel d l₁ l₂ m x y) (k : PairRel d l₁' l₂' m' x' y')
    {f₁ : F₁.Iso F₁'} {f₂ : F₂.Iso F₂'} {g₁ : G₁.Iso G₁'} {g₂ : G₂.Iso G₂'}
    (hx : SplitDense₂ p₁ p₂)
    (r₁ : l₁.relIso l₁' f₁ g₁) (r₂ : l₂.relIso l₂' f₂ g₂) :
    m.relIso m' (x.mapIso x' hx f₁ f₂) (y.mapIso y' hx g₁ g₂) :=
  h.map k hx r₁.hom r₂.hom

theorem PairRel.compare
    {x' : XP₂ p₁ p₂ F₁ F₂ X'} {y' : XP₂ p₁ p₂ G₁ G₂ Y'}
    (h : PairRel d l₁ l₂ m x y) (k : PairRel d l₁ l₂ m' x' y')
    (hx : SplitDense₂ p₁ p₂) :
    m.relIso m' (x.compare x' hx) (y.compare y' hx) :=
  h.mapIso k hx l₁.rel_refl l₂.rel_refl

theorem PairRel.relHom
    (h : PairRel d l₁ l₂ m x y) (k : PairRel d l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    {a : X.Hom X'} {b : Y.Hom Y'}
    (ha : x.IsMap x' f₁ f₂ a) (hb : y.IsMap y' g₁ g₂ b)
    (c : SplitCogen₂ p₁ p₂) (r₁ : l₁.relHom l₁' f₁ g₁) (r₂ : l₂.relHom l₂' f₂ g₂) :
    m.relHom m' a b :=
  (m.relHom_iff _).mpr
    ((ha.of_pairRel h k r₁ r₂ (m.rel_map _ _)).unique hb c)

end

section

variable [P.Monoidal]
variable {l₁ : Link P F₁ G₁} {l₂ : Link P F₂ G₂} {l₁' : Link P F₁' G₁'} {l₂' : Link P F₂' G₂'}

theorem Rel.unique_link {n : Link P X Y}
    (h : Rel l₁ l₂ m x y) (k : Rel l₁ l₂ n x y)
    (c : SplitCogen₂ p₁ p₂) : m = n :=
  Iso.hom_injective ((rel_iff.mp h).unique (rel_iff.mp k) c)

section

variable (x y l₁ l₂)
variable (hy : SplitDense₂ p₁ p₂)

/-- The link induced on external products by links on factors. -/
def mapLink : Link P X Y :=
  (x.push P).mapIso y hy l₁ l₂

theorem rel_mapLink : Rel l₁ l₂ (x.mapLink y l₁ l₂ hy) x y :=
  rel_iff.mpr ((x.push P).isMap_mapIso y hy l₁ l₂)

include hy in
theorem exists_rel : ∃ m, Rel l₁ l₂ m x y :=
  ⟨_, x.rel_mapLink y l₁ l₂ hy⟩

end

theorem Rel.map
    (h : Rel l₁ l₂ m x y) (k : Rel l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    (hx : SplitDense₂ p₁ p₂)
    (r₁ : l₁.relHom l₁' f₁ g₁) (r₂ : l₂.relHom l₂' f₂ g₂) :
    m.relHom m' (x.map x' f₁ f₂) (y.map y' g₁ g₂) :=
  (m.relHom_iff _).mpr
    (((x.isMap_map x' hx f₁ f₂).of_rel h k r₁ r₂ (m.rel_map _ _)).eq_map hx.toSplitCogen₂)

@[xfer] theorem Rel.mapIso
    (h : Rel l₁ l₂ m x y) (k : Rel l₁' l₂' m' x' y')
    {f₁ : F₁.Iso F₁'} {f₂ : F₂.Iso F₂'} {g₁ : G₁.Iso G₁'} {g₂ : G₂.Iso G₂'}
    (hx : SplitDense₂ p₁ p₂)
    (r₁ : l₁.relIso l₁' f₁ g₁) (r₂ : l₂.relIso l₂' f₂ g₂) :
    m.relIso m' (x.mapIso x' hx f₁ f₂) (y.mapIso y' hx g₁ g₂) :=
  h.map k hx r₁.hom r₂.hom

@[xfer] theorem Rel.compare
    {x' : XP₂ p₁ p₂ F₁ F₂ X'} {y' : XP₂ p₁ p₂ G₁ G₂ Y'}
    (h : Rel l₁ l₂ m x y) (k : Rel l₁ l₂ m' x' y')
    (hx : SplitDense₂ p₁ p₂) :
    m.relIso m' (x.compare x' hx) (y.compare y' hx) :=
  h.mapIso k hx l₁.rel_refl l₂.rel_refl

theorem Rel.relHom
    (h : Rel l₁ l₂ m x y) (k : Rel l₁' l₂' m' x' y')
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'}
    {a : X.Hom X'} {b : Y.Hom Y'}
    (ha : x.IsMap x' f₁ f₂ a) (hb : y.IsMap y' g₁ g₂ b)
    (c : SplitCogen₂ p₁ p₂) (r₁ : l₁.relHom l₁' f₁ g₁) (r₂ : l₂.relHom l₂' f₂ g₂) :
    m.relHom m' a b :=
  (m.relHom_iff _).mpr
    ((ha.of_rel h k r₁ r₂ (m.rel_map _ _)).unique hb c)

end

end XP₂

end OAI.NumberTheory.BSD.LexMod
