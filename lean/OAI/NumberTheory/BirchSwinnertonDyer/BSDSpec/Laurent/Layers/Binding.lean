module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Comparison

/-!
# Binding layers to the expansion

The side of a Layer stage has compact center and shifted-local
slots, with arrows *into* the center. Pin down what these are
in terms of the localization / expansion instance of our results,
including evaluation.

Recall that a Rack presents exactly the coefficient categories
(global finite admissible and local finite).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Layers

open Impact

variable {L : Lobby} {C D : Type 1} [LargeCategory C] [LargeCategory D] [Abelian C] [Abelian D]

variable (L C) in
/-- Localization / expansion and compact support. -/
structure Panel where
  globalSystem : System L.Q C
  localSystem (v : L.V) : System (L.D v) C
  loc (M : Coeff L.Q) (v : L.V) :
    globalSystem.obj M ⟶ (localSystem v).obj (M.res (L.loc v))
  compact (M) : Fiber (loc M)

variable {P : Plaza} {B : Wire P} {A : Source L}

abbrev arithmetic (A : Source L) : Panel L Ab where
  globalSystem := A.G.toSystem
  localSystem v := (A.D v).toSystem
  loc := A.loc
  compact := A.fiber

abbrev geometric (X : Expansion B A) : Panel L P.PIP where
  globalSystem := X.mer.toSystem
  localSystem v := (X.laur v).toSystem
  loc := X.expand
  compact := X.compact


variable {E : Type 1} [LargeCategory E] [Preadditive E]
  {F : L.V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {res : ∀ v, E ⥤ F v}

/-- Apply W complex-wise. -/
abbrev extend (W : C ⥤ D) [W.Additive] (X : Side res C) : Side res D where
  center := X.center ⋙ complexes W
  zone v := X.zone v ⋙ complexes W
  hook v := Functor.whiskerRight (X.hook v) (complexes W)

/-- Identify (before wiring) a side:
* its center is the compact column, with coefficient changes
  on both coordinates;
* the zone complex is the shifted local column, via `slot`;
* hook inserts that into the corresponding summand of the fiber.
-/
structure Back (r : Rack L.S L.loc res) (T : Panel L C) (X : Side res C) where
  center (x : E) : X.center.obj x ≅ (T.compact (r.globalView.obj x)).obj
  fst {x y : E} (f : x ⟶ y) :
    X.center.map f ≫ (center y).hom ≫ (T.compact _).fst =
    (center x).hom ≫ (T.compact _).fst ≫ T.globalSystem.map (r.globalView.map f)
  snd {x y : E} (f : x ⟶ y) (v) (i j : ℤ) (h : j + 1 = i) :
    (X.center.map f).f i ≫ (center y).hom.f i ≫ (T.compact _).snd v i j h =
    (center x).hom.f i ≫ (T.compact _).snd v i j h ≫
      ((T.localSystem v).map ((r.globalView.map f).res (L.loc v))).f j
  slot (v) (x : F v) (i j : ℤ) (h : j + 1 = i) :
    ((X.zone v).obj x).X i ≅ ((T.localSystem v).obj ((r.localView v).obj x)).X j
  diff (v x i j h) :
    ((X.zone v).obj x).d i (i+1) ≫ (slot v x (i+1) i rfl).hom =
    -((slot v x i j h).hom ≫
      ((T.localSystem v).obj ((r.localView v).obj x)).d j i)
  natural (v) {x y : F v} (f : x ⟶ y) (i j h) :
    ((X.zone v).map f).f i ≫ (slot v y i j h).hom =
    (slot v x i j h).hom ≫ ((T.localSystem v).map ((r.localView v).map f)).f j
  hook_fst (v x) :
    (X.hook v).app x ≫ (center x).hom ≫ (T.compact _).fst = 0
  hook_off (v x w) (hne : v ≠ w) (i j h) :
    ((X.hook v).app x).f i ≫ (center x).hom.f i ≫ (T.compact _).snd w i j h = 0
  hook_slot (v x i j h) :
    ((X.hook v).app x).f i ≫ (center x).hom.f i ≫ (T.compact _).snd v i j h ≫
      ((T.localSystem v).map (r.passport v x)).f j =
    (slot v ((res v).obj x) i j h).hom

/-- Bind evaluation to expansion. -/
structure Binding (X : Expansion B A) where
  E : Type 1
  [cat : LargeCategory E]
  [pre : Preadditive E]
  F : L.V → Type 1
  [cats : ∀ v, LargeCategory (F v)]
  [pres : ∀ v, Preadditive (F v)]
  res : ∀ v, E ⥤ F v
  rack : Rack L.S L.loc res
  sky : Side res Ab
  leaves : Side res P.PIP
  blue : Back rack (arithmetic A) sky
  green : Back rack (geometric X) leaves
  eval : Route (extend B.W sky) leaves
  center (x : E) :
    eval.center.app x ≫ (green.center x).hom =
    (complexes B.W).map (blue.center x).hom ≫
      (X.onFiber (rack.globalView.obj x)).map
  zone (v) (x : F v) (i j h) :
    ((eval.zone v).app x).f i ≫ (green.slot v x i j h).hom =
    B.W.map (blue.slot v x i j h).hom ≫
      ((X.laur v).eval ((rack.localView v).obj x)).f j

attribute [instance] Binding.cat Binding.pre Binding.cats Binding.pres

/-- Supply stages as soon as we have the indicated number of axes. -/
def Layered (t : Tableau L.S L.loc) (X : Expansion B A) (axes : ℕ) : Prop :=
  ∃ b : Binding X, ∀ d : ℤ, (d = 2 ∨ d = 3) → d ≤ axes → Nonempty (Stage t b.rack b.eval d)

end BSDSpec.Laurent.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
