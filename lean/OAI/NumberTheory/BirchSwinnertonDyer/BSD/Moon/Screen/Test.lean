module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore

/-! # Common test site for the étale comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

variable {X : Land}

/-- Étale self-map (for equivariance). -/
structure Slide (X : Land) where
  f : X ⟶ X
  et : Et f

namespace Slide

def id : Slide X := ⟨𝟙 X, Et.id X⟩

/-- Order of action on sections: first a, then b. -/
def plus (a b : Slide X) : Slide X := ⟨b.f ≫ a.f, b.et.comp a.et⟩

end Slide

/-- Étale test. -/
structure Test (X : Land) where
  Y : Land
  f : Y ⟶ X
  et : Et f

namespace Test

def id : Test X := ⟨X, 𝟙 X, Et.id X⟩

def pre (T : Test X) {Z : Land} (g : Z ⟶ T.Y) (e : Et g) : Test X :=
  ⟨_, g ≫ T.f, e.comp T.et⟩

def post (T : Test X) (a : Slide X) : Test X :=
  ⟨T.Y, T.f ≫ a.f, T.et.comp a.et⟩

end Test

/-- Presheaf on tests. -/
structure Sheet (X : Land) where
  sec : Test X → AddCommGrpCat.{1}
  res (T : Test X) {Z} (g : Z ⟶ T.Y) (e : Et g) : sec T →+ sec (T.pre g e)
  res_id (T x) : res T (𝟙 _) (.id _) x = x
  res_comp (T : Test X) {Z V} (g : Z ⟶ T.Y) (e : Et g) (h : V ⟶ Z) (d : Et h) (x) :
    res T (h ≫ g) (d.comp e) x = res (T.pre g e) h d (res T g e x)

/-- Path F→G over a. -/
structure Path (a : Slide X) (F G : Sheet X) where
  app (T : Test X) : F.sec (T.post a) →+ G.sec T
  natural (T : Test X) {Z} (g : Z ⟶ T.Y) (e : Et g) (x) :
    app (T.pre g e) (F.res (T.post a) g e x) = G.res T g e (app T x)

variable {F G H : Sheet X} {a b : Slide X}

namespace Path

theorem ext {u v : Path a F G} (e : ∀ T x, u.app T x = v.app T x) : u = v := by
  have : u.app = v.app := funext fun T ↦ DFunLike.ext _ _ (e T)
  cases u; cases v; cases this; rfl

def id : Path .id F F := ⟨fun _ ↦ .id _, fun _ _ _ _ _ ↦ rfl⟩

instance : Zero (Path a F G) :=
  ⟨⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ (map_zero _).symm⟩⟩

instance : _root_.Sub (Path a F G) :=
  ⟨fun u v ↦ ⟨fun T ↦ u.app T - v.app T, fun _ _ _ _ _ ↦ by
    simp only [AddMonoidHom.sub_apply, map_sub, natural]⟩⟩

def seq (u : Path a F G) (v : Path b G H) : Path (a.plus b) F H where
  app T := (v.app T).comp (u.app (T.post b))
  natural T _ g e x :=
    (congrArg (v.app _) (u.natural (T.post b) g e x)).trans (v.natural T g e _)

def global (u : Path a F G) := (u.app .id).comp (F.res .id a.f a.et)

theorem global_id (u : Path .id F G) (x) : u.global x = u.app .id x :=
  congrArg (u.app .id) (F.res_id .id x)

theorem global_seq (u : Path a F G) (v : Path b G H) (x) :
    (u.seq v).global x = v.global (u.global x) := by
  apply congrArg (v.app _)
  exact (congrArg (u.app _) (F.res_comp .id _ a.et _ b.et x)).trans (u.natural .id _ b.et _)

theorem app_sub (u v : Path a F G) (T x) :
    (u - v).app T x = u.app T x - v.app T x := rfl

/-- Relation of extension. -/
def Follows (v : Path a F H) (u : Path .id F G) (w : Path a G H) : Prop :=
  ∀ (T : Test X) x, w.app T (u.app (T.post a) x) = v.app T x

def Kills (v : Path a F H) (u : Path .id F G) : Prop :=
  ∀ (T : Test X) x, u.app (T.post a) x = 0 → v.app T x = 0

/-- Local surjectivity. -/
def Local (u : Path .id F G) : Prop :=
  ∀ (T : Test X) (x : G.sec T) (y : T.Y.Pt),
    ∃ (Z : Land) (g : Z ⟶ T.Y) (e : Et g), y ∈ Set.range g ∧
      G.res T g e x ∈ Set.range (u.app (T.pre g e))

end Path

def Sheet.Sep (F : Sheet X) : Prop :=
  ∀ (T : Test X) (x : F.sec T), (∀ y : T.Y.Pt,
    ∃ (Z : Land) (g : Z ⟶ T.Y) (e : Et g), y ∈ Set.range g ∧ F.res T g e x = 0) → x = 0

theorem Path.Local.cancel {u : Path .id F G} (e : u.Local) (s : H.Sep)
    {v w : Path a G H}
    (h : ∀ (T : Test X) x, v.app T (u.app (T.post a) x) = w.app T (u.app (T.post a) x)) :
    v = w := by
  apply Path.ext
  intro T x
  apply sub_eq_zero.mp
  apply s
  intro y
  obtain ⟨Z,g,d,p,z,m⟩ := e (T.post a) x y
  refine ⟨_,g,d,p,?_⟩
  rw [map_sub, sub_eq_zero, ← Path.natural, ← Path.natural, ← m]
  exact h (T.pre g d) z

/-- Our extension property on presheaves. -/
def Sheet.Soft (H : Sheet X) : Prop :=
  ∀ {F G : Sheet X} {a} (u : Path .id F G) (v : Path a F H),
    v.Kills u → ∃ w, v.Follows u w

/-- Weaker property as enjoyed by sheaves. -/
def Sheet.Fills (H : Sheet X) : Prop :=
  ∀ {F G : Sheet X} {a} (u : Path .id F G) (v : Path a F H),
    u.Local → v.Kills u → ∃ w, v.Follows u w

/-- Embedding into soft presheaf. -/
structure Pair (i : Path .id F G) (p : Path .id G H) : Prop where
  mono (T) : Function.Injective (i.app T)
  exact (T) : Function.Exact (i.app T) (p.app T)
  epi : p.Local
  soft : G.Soft

namespace Pair

variable {i : Path .id F G} {p : Path .id G H} (h : Pair i p) {R : Sheet X}
include h

theorem zero (T x) : p.app T (i.app T x) = 0 := (h.exact T _).2 ⟨_,rfl⟩

theorem lift (v : Path a R G) (e : ∀ T x, p.app T (v.app T x) = 0) :
    ∃ w : Path a R F, ∀ T x, i.app T (w.app T x) = v.app T x := by
  have hh T (x : R.sec (T.post a)) : ∃ y : F.sec T, i.app T y = v.app T x :=
    (h.exact T _).1 (e T x)
  choose f eq using hh
  refine ⟨⟨fun T ↦ ⟨⟨f T,?_⟩,?_⟩, ?_⟩, eq⟩
  · apply h.mono T
    rw [eq, map_zero]
    exact (map_zero _).symm
  · intro x y
    apply h.mono T
    erw [eq, map_add, map_add, eq, eq]
  · intro T Z g d x
    apply h.mono (T.pre g d)
    exact ((eq _ _).trans (v.natural ..)).trans
      ((i.natural T g d _).trans (congrArg _ (eq T x))).symm

theorem fills (s : H.Sep) : F.Fills := by
  intro R S a u v l k
  obtain ⟨w,hw⟩ := h.soft u (show Path a R G from v.seq i) fun T x z ↦
    (congrArg (i.app T) (k T x z)).trans (map_zero _)
  have : (show Path a S H from w.seq p) = 0 := l.cancel s fun T x ↦
    (congrArg (p.app T) (hw T x)).trans (h.zero T _)
  obtain ⟨g,hg⟩ := h.lift w (fun T x ↦ congrArg (fun r ↦ r.app T x) this)
  exact ⟨g, fun T x ↦ h.mono T ((hg _ _).trans (hw T x))⟩

theorem extend (s : R.Soft) (v : Path a F R) : ∃ w, v.Follows i w :=
  s i v fun T _ e ↦ (congrArg _ (h.mono (T.post a) (e.trans (map_zero _).symm))).trans (map_zero _)

theorem desc (s : R.Fills) (v : Path a G R)
    (e : ∀ (T : Test X) x, v.app T (i.app (T.post a) x) = 0) :
    ∃ w, v.Follows p w := by
  refine s p v h.epi fun T x z ↦ ?_
  obtain ⟨y,rfl⟩ := (h.exact _ _).1 z
  exact e T y

end Pair

/-- Constant *presheaf*. -/
def konst (X : Land) (D : AddCommGrpCat.{1}) : Sheet X where
  sec _ := D
  res _ _ _ _ := .id _
  res_id _ _ := rfl
  res_comp _ _ _ _ _ _ _ _ := rfl

/-- Characterizing constant coefficients (given `Sep` and `Fills`). -/
structure Constant (D : AddCommGrpCat.{1}) (F : Sheet X) where
  val : Path .id (konst X D) F
  inj (T) (y : T.Y.Pt) : Function.Injective (val.app T)
  loc : val.Local

namespace Constant

variable {D : AddCommGrpCat.{1}}

def app (c : Constant D F) (T) : D →+ F.sec T := c.val.app T

def Pres (c : Constant D F) (d : Constant D G) (u : Path a F G) : Prop :=
  ∀ T x, u.app T (c.app (T.post a) x) = d.app T x

theorem exists_id (c : Constant D F) (d : Constant D G) (sep : G.Sep) (fills : G.Fills) :
    ∃ u : Path .id F G, c.Pres d u := by
  refine fills c.val d.val c.loc fun T x h ↦ sep T _ fun y ↦ ?_
  have e := c.inj T y (h.trans (map_zero (c.val.app T)).symm)
  subst x
  exact ⟨_,𝟙 _,.id _,⟨y,rfl⟩,(G.res_id ..).trans (map_zero _)⟩

variable {c : Constant D F} {d : Constant D G} {u v : Path a F G}

theorem Pres.uniq (h : c.Pres d u) (k : c.Pres d v) (sep : G.Sep) : u = v :=
  c.loc.cancel sep (fun T x ↦ (h T x).trans (k T x).symm)

theorem pres_id : c.Pres c Path.id := fun _ _ ↦ rfl

theorem Pres.seq {e : Constant D H} {w : Path b G H}
    (h : c.Pres d u) (k : d.Pres e w) : c.Pres e (u.seq w) :=
  fun T x ↦ (congrArg _ (h (T.post b) x)).trans (k T x)

end Constant

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
