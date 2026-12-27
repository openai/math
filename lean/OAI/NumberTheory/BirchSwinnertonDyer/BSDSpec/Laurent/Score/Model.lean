module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Table
public import Mathlib.Algebra.Homology.Single

/-!
# Recovery recipe: building a model from H⁰

Now query the meromorphic and Laurent complexes and form the
bicomplex of section data. This is a finite-depth recipe:
* periodic replacement;
* two successive B-to-Q operations, ending in four auxiliary
  coefficients;
* query H⁰, take fibers twice and totalize with periodic direction.

We specify it in detail.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

open HomologicalComplex
variable {L : Lobby} {w : Winds L} {R : Type} [CommRing R]
  {J : Type 1} [LargeCategory J] {z : J ⥤ Form L}
variable {E : Type 1} [Category.{1} E] [Preadditive E]

namespace Orchestra
variable (O : Orchestra E w z R)

/-- Forget down to a finite coefficient. -/
def ticket (M : E) (j : J) : Coeff (w.atLeg (z.obj j)) where
  B := (underlying R).obj (O.note M j)
  finite := (O.small M j).2.1
  act g := (underlying R).map (ModuleCat.ofHom ((O.tone M j).ρ g))
  one := by rw [map_one]; rfl
  mul g h := by rw [map_mul]; rfl
  lc := (O.fixed M j).comp (fun a => (underlying R).map (ModuleCat.ofHom a))
  discrete := ⟨(O.tone M j).top, (O.small M j).1.eq_bot⟩

def arrow (M : E) {i j} (f : i ⟶ j) :
    ((O.ticket M i).res (w.transfer (z.map f))).Map (O.ticket M j) where
  f := (underlying R).map ((O.diagram M).map f)
  intertwine g := ModuleCat.hom_ext (LinearMap.ext ((O.step M f).equivariant g))

def coeff {M N : E} (u : M ⟶ N) (j) : (O.ticket M j).Map (O.ticket N j) where
  f := (underlying R).map ((O.view.map u).app j)
  intertwine g := ModuleCat.hom_ext (LinearMap.ext ((O.changeCoeff u j).equivariant g))

end Orchestra

section
variable {P : Plaza} {B : Wire P} {A : Source L} (X : Expansion B A)
variable (w)

def sections : (a : Form L) → System (w.atLeg a) P.PIP
  | .star => X.mer.toSystem
  | .place v => (X.laur v).toSystem

abbrev hear (a : Form L) (M : Coeff (w.atLeg a)) :=
  ((sections w X a).obj M).homology 0

abbrev hearMap {a : Form L} {M N : Coeff (w.atLeg a)} (f : M.Map N) :=
  homologyMap ((sections w X a).map f) 0

def slide : {a b : Form L} → (f : a ⟶ b) → (M : Coeff (w.atLeg a)) →
    (hear w X a M ⟶ hear w X b (M.res (w.transfer f)))
  | _, _, .id _, _ => 𝟙 _
  | _, _, .loc v, M => homologyMap (X.expand M v) 0

variable {w}

structure Audience (O : Orchestra E w z R) where
  H : E ⥤ J ⥤ P.PIP
  e (M j) : (H.obj M).obj j ≅ hear w X (z.obj j) (O.ticket M j)
  natural {M N} (u : M ⟶ N) (j) :
    (H.map u).app j ≫ (e N j).hom = (e M j).hom ≫ hearMap w X (O.coeff u j)
  step (M) {i j} (f : i ⟶ j) :
    (H.obj M).map f ≫ (e M j).hom =
      (e M i).hom ≫ slide w X (z.map f) (O.ticket M i) ≫ hearMap w X (O.arrow M f)

end

/-! ## Assembly instructions -/

section
variable {D : Type*} [Category* D] [Abelian D]

/-- Mapping fiber, functorially in some input M. -/
structure Save {O : Orchestra E w z R} {s : Pitch w z}
    (c : Change O s) (G : E ⥤ Ch D) where
  F : E ⥤ Ch D
  additive : F.Additive
  p : F ⟶ c.B ⋙ G
  q (M) (i j : ℤ) (h : j + 1 = i) : (F.obj M).X i ⟶ (G.obj (c.Q.obj M)).X j
  natural {M N} (u : M ⟶ N) (i j h) :
    (F.map u).f i ≫ q N i j h = q M i j h ≫ (G.map (c.Q.map u)).f j
  diff (M i j h) :
    (F.obj M).d i (i+1) ≫ q M _ _ rfl =
      (p.app M).f i ≫ (G.map (c.π.app M)).f i -
        q M i j h ≫ (G.obj (c.Q.obj M)).d j i
  split (M i j h) {T : D} (x : T ⟶ (G.obj (c.B.obj M)).X i)
      (y : T ⟶ (G.obj (c.Q.obj M)).X j) :
    ∃! t : T ⟶ (F.obj M).X i,
      t ≫ (p.app M).f i = x ∧ t ≫ q M i j h = y

attribute [instance] Save.additive

/-- Totalize after periodic substitution. -/
structure Stretch (P : E ⥤ Ch E) (G : E ⥤ Ch D) [G.Additive] where
  F : E ⥤ Ch D
  additive : F.Additive
  [has (M) : HomologicalComplex₂.HasTotal ((liftCh G).obj (P.obj M)) (.up ℤ)]
  e (M) : F.obj M ≅ HomologicalComplex₂.total ((liftCh G).obj (P.obj M)) (.up ℤ)
  natural {M N} (u : M ⟶ N) :
    F.map u ≫ (e N).hom =
      (e M).hom ≫ HomologicalComplex₂.total.map ((liftCh G).map (P.map u)) _

attribute [instance] Stretch.additive
end

variable {P : Plaza} {B : Wire P} {A : Source L} (X : Expansion B A)

/-- Recipe. -/
structure Play (χ : L.Q →ₜ* Duplex) (s t : Pitch w z) (u : Voice w z R) where
  ensemble : Type 1
  [cat : Category.{1} ensemble]
  [preadd : Preadditive ensemble]
  O : Orchestra ensemble w z R
  x : Ch ensemble
  presents : O.voice x = u

  pulse : Pulse O χ
  first : Change O s
  second : Change O t
  audience : Audience X O

  late : Save second (audience.H ⋙ single _ (.up ℤ) 0)
  early : Save first late.F
  result : Stretch pulse.F early.F

attribute [instance] Play.cat Play.preadd

variable {X}

/-- The resulting section model. -/
def Play.model {χ : L.Q →ₜ* Duplex} {s t : Pitch w z} {u : Voice w z R}
    (d : Play X χ s t u) : Bi J P.PIP :=
  (liftCh d.result.F).obj d.x

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
