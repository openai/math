module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Tableau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Category.Preorder


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits HomologicalComplex Opposite
namespace BSDSpec.Laurent.Layers
open BSD.P3.Replay Impact

variable {V : Type} {E : Type 1} [LargeCategory E]
  {F : V → Type 1} [∀ v, LargeCategory (F v)]
  {res : ∀ v, E ⥤ F v}
  {D : Type 1} [LargeCategory D] [Abelian D]
  {G : Type} [Group G] [TopologicalSpace G]
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}

/-! ### Two sides: wired arithmetic and section pages -/

variable (V E D) in
/-- Functorial arrow diagram from shifted local columns to compact. -/
abbrev Wing := (Leg V)ᵒᵖ ⥤ E ⥤ Cpx D

def starts (a : (Leg V)ᵒᵖ) : ℤ :=
  match a.unop with
  | .star => 0
  | .place _ => 1

structure Ready [Preadditive E] (X : Wing V E D) : Prop where
  add (a) : (X.obj a).Additive
  late (a x i) : i < starts a → IsZero (((X.obj a).obj x).X i)

variable (res D) in
/-- Also allow all local coefficients. -/
structure Side where
  center : E ⥤ Cpx D
  zone (v) : F v ⥤ Cpx D
  hook (v) : res v ⋙ zone v ⟶ center

namespace Side

variable (X : Side res D)

def part : Leg V → E ⥤ Cpx D
  | .star => X.center
  | .place v => res v ⋙ X.zone v

def link : ∀ {a b}, (a ⟶ b) → (X.part b ⟶ X.part a)
  | _, _, .id _ => 𝟙 _
  | _, _, .loc v => X.hook v

lemma link_comp {a b c} (f : a ⟶ b) (g : b ⟶ c) :
    X.link (f ≫ g) = X.link g ≫ X.link f := by
  cases f with
  | id => exact (Category.comp_id _).symm
  | loc => cases g; exact (Category.id_comp _).symm

def wing : Wing V E D where
  obj a := X.part a.unop
  map g := X.link g.unop
  map_id _ := rfl
  map_comp f g := X.link_comp g.unop f.unop

end Side

structure Route (X Y : Side res D) where
  center : X.center ⟶ Y.center
  zone (v) : X.zone v ⟶ Y.zone v
  hook (v) : X.hook v ≫ center = Functor.whiskerLeft (res v) (zone v) ≫ Y.hook v

namespace Route

variable {X Y : Side res D} (e : Route X Y)

def part : ∀ a, X.part a ⟶ Y.part a
  | .star => e.center
  | .place v => Functor.whiskerLeft _ (e.zone v)

lemma square {a b} (f : a ⟶ b) :
    X.link f ≫ e.part a = e.part b ≫ Y.link f := by
  cases f with
  | id => simp [Side.link]
  | loc v => exact e.hook v

def wing : X.wing ⟶ Y.wing where
  app a := e.part a.unop
  naturality _ _ f := e.square f.unop

end Route


/-! ### Reading the coefficient categories and tables -/

variable [Preadditive E] [∀ v, Preadditive (F v)]

variable (E G) in
/-- Fully faithful on coefficients. -/
structure Lens where
  obj : E → Coeff G
  map {x y : E} : (x ⟶ y) → (obj x).Map (obj y)
  ff (x y : E) : Function.Bijective (map (x := x) (y := y))
  id (x : E) : map (𝟙 x) = (obj x).ident
  comp {x y z : E} (f : x ⟶ y) (g : y ⟶ z) : map (f ≫ g) = (map f).comp (map g)
  add {x y : E} (f g : x ⟶ y) : (map (f + g)).f = (map f).f + (map g).f

/-- E presents all global finite admissible coefficients,
each F v all local finite coefficients, with restrictions. -/
structure Rack (S : Finset Nat.Primes) (loc : ∀ v, R v →ₜ* Q) (res : ∀ v, E ⥤ F v) where
  globalView : Lens E Q
  localView (v) : Lens (F v) (R v)
  home (x) : Supported S (globalView.obj x)
  coversHome (M) : Supported S M → ∃ x, globalView.obj x = M
  coversLocal (v M) : ∃ y, (localView v).obj y = M
  passport (v x) :
    ((globalView.obj x).res (loc v)).Map ((localView v).obj ((res v).obj x))
  passport_bij (v x) : Function.Bijective (passport v x).f
  passport_natural (v) {x y : E} (f : x ⟶ y) :
    (globalView.map f).f ≫ (passport v y).f =
      (passport v x).f ≫ ((localView v).map ((res v).map f)).f

/-- At each level n (opposite so arrows run towards refinement),
B(n,x) is the module of functions G/n → x, and we take the quotient
by constants. -/
structure Table (l : Lens E G) where
  B : (Level G)ᵒᵖ ⥤ E ⥤ E
  out : (Level G)ᵒᵖ ⥤ E ⥤ E
  unit : (Functor.const _).obj (𝟭 E) ⟶ B
  project : B ⟶ out
  ses (n x) : Ses (l.map ((unit.app n).app x)).f (l.map ((project.app n).app x)).f
  slot (n x) :
    (l.obj ((B.obj n).obj x)).B ≃+ (G ⧸ n.unop.toSubgroup → (l.obj x).B)
  act (n x) (g : G) (b a) :
    slot n x ((l.obj _).act g b) a = (l.obj x).act g (slot n x b (a * (g : G ⧸ _)))
  diag (n x u a) : slot n x ((l.map ((unit.app n).app x)).f u) a = u
  natural (n) {x y : E} (f : x ⟶ y) (b a) :
    slot n y ((l.map ((B.obj n).map f)).f b) a = (l.map f).f (slot n x b a)
  inflate {m n} (h : m ⟶ n) (x b) (g : G) :
    slot n x ((l.map ((B.map h).app x)).f b) g = slot m x b g


/-! ### Last pieces by extremal tests -/

variable [Finite V] {art pg : Side res D}

namespace Route

variable (e : Route art pg) (d : ℤ)

def centerImage (x : E) :=
  imageSubobject (homologyMap (e.center.app x) d)

def zoneImage (v : V) (x : F v) :=
  imageSubobject (homologyMap ((e.zone v).app x) d)

def wingImage (a : (Leg V)ᵒᵖ) (x : E) :=
  imageSubobject (homologyMap ((e.wing.app a).app x) d)

/-- One local summand of incoming. -/
def inlet (x : E) (v : V) :=
  imageSubobject ((e.zoneImage d v _).arrow ≫ homologyMap ((pg.hook v).app x) d)

/-- Sum of the local pieces sent to compact. -/
def incoming (x : E) : Subobject ((pg.center.obj x).homology d) :=
  letI := Fintype.ofFinite V
  Finset.univ.sup (e.inlet d x)

/-- For d=2 use incoming: first recover local images by their own tests.
For d=3, no incoming. -/
def centerTrial {x y : E} (f : x ⟶ y) :
    Subobject ((pg.center.obj x).homology d) :=
  if d = 2 then
    (Subobject.pullback (homologyMap (pg.center.map f) d)).obj (e.incoming d y)
  else kernelSubobject (homologyMap (pg.center.map f) d)

end Route

variable (pg) in
def Side.zoneTrial (d : ℤ) (v : V) {x y : F v} (f : x ⟶ y) :=
  kernelSubobject (homologyMap ((pg.zone v).map f) d)

/-- Among zone trials along all finite local coefficient embeddings,
the greatest is the comparison image, and attained by the prescribed
test. Likewise for center trials along finite admissible embeddings. -/
structure Crown (t : Tableau S loc) (r : Rack S loc res)
    (orbit : Table r.globalView) (branch : ∀ v, Table (r.localView v))
    (e : Route art pg) (d : ℤ) : Prop where
  zone_le (v) {x y : F v} (f : x ⟶ y)
    (hf : Function.Injective ((r.localView v).map f).f) :
    pg.zoneTrial d v f ≤ e.zoneImage d v x
  zone_eq (v x n) (h : t.LocalTest d v ((r.localView v).obj x) n) :
    pg.zoneTrial d v (((branch v).unit.app (op n)).app x) = e.zoneImage d v x
  center_le {x y : E} (f : x ⟶ y)
    (hf : Function.Injective (r.globalView.map f).f) :
    e.centerTrial d f ≤ e.centerImage d x
  center_eq (x n) (h : t.GlobalTest d (r.globalView.obj x) n) :
    e.centerTrial d ((orbit.unit.app (op n)).app x) = e.centerImage d x
  /-- At d=3, also obtained directly via any finite place. -/
  single (hd : d = 3) (x v) (hv : ¬ t.arch v) :
    e.inlet d x v = e.centerImage d x


/-! ### Keep just those last pieces -/

/-- Subcomplex given by truncation through d, retaining at d the
cycles over P. We specify it by a lifting property and other features. -/
structure IsCrop (d : ℤ) {X Y : Cpx D} (P : Subobject (Y.homology d)) (ι : X ⟶ Y) :
    Prop where
  zero (i) : d < i → IsZero (X.X i)
  mono : Mono ι
  low (i) : i < d → IsIso (ι.f i)
  hmono (i) : Mono (homologyMap ι i)
  hlow (i) : i < d → IsIso (homologyMap ι i)
  image : imageSubobject (homologyMap ι d) = P
  exists_lift {T : Cpx D} (f : T ⟶ Y)
    (hT : ∀ i, d < i → IsZero (T.X i))
    (hf : imageSubobject (homologyMap f d) ≤ P) :
    ∃ g, g ≫ ι = f

structure Clip (Y : Wing V E D) (d : ℤ)
    (P : (a : (Leg V)ᵒᵖ) → (x : E) → Subobject (((Y.obj a).obj x).homology d)) where
  cut : Wing V E D
  ready : Ready cut
  inc : cut ⟶ Y
  crop (a x) : IsCrop d (P a x) ((inc.app a).app x)

/-- Clipped pages, recovering good truncations of arithmetic. -/
structure Cutaway (e : Route art pg) (d : ℤ) where
  src : Clip art.wing d (fun _ _ => ⊤)
  pages : Clip pg.wing d (e.wingImage d)
  map : src.cut ⟶ pages.cut
  square : map ≫ pages.inc = src.inc ≫ e.wing
  quasi (a x) : QuasiIso ((map.app a).app x)


/-! ### Saving an axis -/

/-- Fiber of a single map. -/
structure Projections (T : Cpx D) {X Y : Cpx D} (f : X ⟶ Y) where
  fst : T ⟶ X
  snd (i j : ℤ) (h : j + 1 = i) : T.X i ⟶ Y.X j
  diff (i j : ℤ) (h : j + 1 = i) :
    T.d i (i+1) ≫ snd (i+1) i rfl =
      fst.f i ≫ f.f i - snd i j h ≫ Y.d j i
  split (i j : ℤ) (h : j + 1 = i) {A : D} (x : A ⟶ X.X i) (y : A ⟶ Y.X j) :
    ∃! t, t ≫ fst.f i = x ∧ t ≫ snd i j h = y

structure ByPair {T X Y : Cpx D} {f : X ⟶ Y} (p : Projections T f)
    {T' X' Y' : Cpx D} {f' : X' ⟶ Y'} (p' : Projections T' f')
    (t : T ⟶ T') (x : X ⟶ X') (y : Y ⟶ Y') : Prop where
  fst : t ≫ p'.fst = p.fst ≫ x
  snd (i j : ℤ) (h : j + 1 = i) : t.f i ≫ p'.snd i j h = p.snd i j h ≫ y.f j

/-- Model obtained from X by taking the fiber along the table quotient
at each level. Enter the model from X via (unit,0). -/
structure Save {l : Lens E Q} (t : Table l)
    (X : Wing V E D) (model : (Level Q)ᵒᵖ ⥤ Wing V E D)
    (enter : (Functor.const _).obj X ⟶ model) where
  p (n a x) : Projections (((model.obj n).obj a).obj x)
    ((X.obj a).map ((t.project.app n).app x))
  fst (n a x) :
    ((enter.app n).app a).app x ≫ (p n a x).fst =
      (X.obj a).map ((t.unit.app n).app x)
  snd (n a x) (i j : ℤ) (h : j + 1 = i) :
    (((enter.app n).app a).app x).f i ≫ (p n a x).snd i j h = 0
  coeff (n a) {x y : E} (f : x ⟶ y) :
    ByPair (p n a x) (p n a y) (((model.obj n).obj a).map f)
      ((X.obj a).map ((t.B.obj n).map f)) ((X.obj a).map ((t.out.obj n).map f))
  arrow (n) {a b} (u : a ⟶ b) (x) :
    ByPair (p n a x) (p n b x) (((model.obj n).map u).app x)
      ((X.map u).app _) ((X.map u).app _)
  level {m n} (h : m ⟶ n) (a x) :
    ByPair (p m a x) (p n a x) (((model.map h).app a).app x)
      ((X.obj a).map ((t.B.map h).app x)) ((X.obj a).map ((t.out.map h).app x))


/-! ### Comparison stage -/

def Adequate (t : Tableau S loc) (r : Rack S loc res) (d : ℤ) (x : E) (n : Level Q) : Prop :=
  d = 2 → t.Safe (r.globalView.obj x) n

/-- At an infinite-place slot, require positive (unshifted) cohomology
to vanish; elsewhere automatic. -/
def Clear (t : Tableau S loc) (art : Side res D) (a : (Leg V)ᵒᵖ) (x : E) : Prop :=
  match a.unop with
  | .star => True
  | .place v => t.arch v → ∀ i : ℤ, 2 ≤ i →
      IsZero (((art.zone v).obj ((res v).obj x)).homology i)

structure Low (e : Route art pg) (d : ℤ) : Prop where
  center_low (x i) : i < d → IsIso (homologyMap (e.center.app x) i)
  center_top (x) : Mono (homologyMap (e.center.app x) d)
  zone_low (v x i) : i < d → IsIso (homologyMap ((e.zone v).app x) i)
  zone_top (v x) : Mono (homologyMap ((e.zone v).app x) d)

/-- The layer recipe and comparison (d=2 or d=3).
```
art ← cut.src ---map--→ cut.pages
 |        |bridge           |enter
 v        v                 v
target ← middle --------→ model
```
Bottom zigzag gives recovery; squares also remember comparison on
the initial truncations. Everything natural, including throughout the
level system. -/
structure Stage (t : Tableau S loc) (r : Rack S loc res)
    (e : Route art pg) (d : ℤ) extends Low e d where
  artReady : Ready art.wing
  pgReady : Ready pg.wing

  orbit : Table r.globalView
  branch (v) : Table (r.localView v)
  crown : Crown t r orbit branch e d
  cut : Cutaway e d

  model : (Level Q)ᵒᵖ ⥤ Wing V E D
  modelReady (n) : Ready (model.obj n)
  enter : (Functor.const _).obj cut.pages.cut ⟶ model
  save : d = 2 → Save orbit cut.pages.cut model enter
  plain : d = 3 → IsIso enter

  target : (Level Q)ᵒᵖ ⥤ Wing V E D
  targetReady (n) : Ready (target.obj n)
  middle : (Level Q)ᵒᵖ ⥤ Wing V E D
  middleReady (n) : Ready (middle.obj n)
  fromArt : (Functor.const _).obj art.wing ⟶ target
  step : middle ⟶ target
  finish : middle ⟶ model
  bridge : (Functor.const _).obj cut.src.cut ⟶ middle
  left : bridge ≫ step = (Functor.const _).map cut.src.inc ≫ fromArt
  right : bridge ≫ finish = (Functor.const _).map cut.map ≫ enter
  fromArtQE (n a x) : QuasiIso (((fromArt.app n).app a).app x)
  finishQE (n a x) : QuasiIso (((finish.app n).app a).app x)
  stepQE (n : (Level Q)ᵒᵖ) (a x) : Adequate t r d x n.unop → Clear t art a x →
    QuasiIso (((step.app n).app a).app x)

end BSDSpec.Laurent.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
