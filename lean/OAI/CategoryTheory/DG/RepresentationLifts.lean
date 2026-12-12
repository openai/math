import OAI.CategoryTheory.DG.LimitsOverBase

/-!
Cartesian and cocartesian recursion lifts a DG diagram to a diagram of representations with
prescribed values on base objects.
-/

namespace OAI.CategoryTheory.DG.RepLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open TotalRepOver
open DGModule hiding assoc

section

variable {c d : DG.DGCat} (M : DGModule c) (N : DGModule d) (u : c ⟶ d)

abbrev ofRep : TotalRep := ⟨c, M⟩

abbrev HomOver := M ⟶ restrict u N

abbrev mkHomOver (h : HomOver M N u) : ofRep M ⟶ ofRep N := ⟨u, h⟩

lemma exists_mkHomOver (h : ofRep M ⟶ ofRep N) (e : h.base = u) :
    ∃ m, mkHomOver M N u m = h := by
  subst u; exact ⟨h.hom, rfl⟩

lemma mkHomOver_injective : Function.Injective (mkHomOver M N u) := by
  intro m n e
  exact eq_of_heq (Hom.mk.inj e).2

end

variable {J : Type*} [Category* J] {A B : J ⥤ DG.DGCat}

/-- A fiberwise lift of a `DG.DGCat` diagram to `TotalRep`. -/
structure DiagramLift (A : J ⥤ DG.DGCat) where
  rep (x) : DGModule (A.obj x)
  move {x y : J} (f : x ⟶ y) : HomOver (rep x) (rep y) (A.map f)
  move_id (x) : mkHomOver _ _ (A.map (𝟙 x)) (move (𝟙 x)) = 𝟙 _
  move_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    mkHomOver _ _ (A.map (f ≫ g)) (move (f ≫ g)) =
      mkHomOver _ _ (A.map f) (move f) ≫ mkHomOver _ _ (A.map g) (move g)

namespace DiagramLift

variable (X : DiagramLift A)

abbrev total : J ⥤ TotalRep where
  obj x := ⟨_, X.rep x⟩
  map f := ⟨A.map f, X.move f⟩
  map_id := X.move_id
  map_comp := X.move_comp

abbrev obj := X.total.obj

abbrev map {x y} (f : x ⟶ y) : X.obj x ⟶ X.obj y := X.total.map f

lemma map_id (x) : X.map (𝟙 x) = 𝟙 _ := X.total.map_id x

lemma map_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    X.map (f ≫ g) = X.map f ≫ X.map g :=
  X.total.map_comp ..

abbrev PullCartesian (R : Recursion J) := R.PullCartesian forgetRep X.total

abbrev PushCocartesian (R : Recursion J) := R.PushCocartesian forgetRep X.total

abbrev reindex {K : Type*} [Category* K] (k : K ⥤ J) :
    DiagramLift (k ⋙ A) where
  rep x := X.rep (k.obj x)
  move f := X.move (k.map f)
  move_id x := (congrArg X.map (k.map_id x)).trans (X.map_id _)
  move_comp _ _ := (congrArg X.map (k.map_comp ..)).trans (X.map_comp ..)

open MonoidalCategory

abbrev tensorDiagram (A B : J ⥤ DG.DGCat) :=
  A.prod' B ⋙ MonoidalCategory.tensor DG.DGCat

abbrev tensor (Y : DiagramLift B) : DiagramLift (tensorDiagram A B) where
  rep x := (X.obj x ⊗ Y.obj x).rep
  move f := (X.map f ⊗ₘ Y.map f).hom
  move_id x := ((X.total.prod' Y.total) ⋙ MonoidalCategory.tensor TotalRep).map_id x
  move_comp f g := ((X.total.prod' Y.total) ⋙ MonoidalCategory.tensor TotalRep).map_comp f g

/-- Lift a transformation of base diagrams. -/
structure Change (Y : DiagramLift B) (d : A ⟶ B) where
  repr (x : J) : HomOver (X.rep x) (Y.rep x) (d.app x)
  repr_natural {x y : J} (f : x ⟶ y) :
    X.map f ≫ mkHomOver _ _ (d.app y) (repr y) =
      mkHomOver _ _ (d.app x) (repr x) ≫ Y.map f

section
variable {X} {Y : DiagramLift B} {d : A ⟶ B}

namespace Change

variable (a : X.Change Y d)

abbrev total : X.total ⟶ Y.total where
  app x := ⟨d.app x, a.repr x⟩
  naturality _ _ := a.repr_natural

abbrev app (x : J) : X.obj x ⟶ Y.obj x := a.total.app x

@[reassoc] lemma naturality {x y : J} (f : x ⟶ y) :
    X.map f ≫ a.app y = a.app x ≫ Y.map f :=
  a.total.naturality f

lemma ext {a b : X.Change Y d} (h : ∀ x, a.app x = b.app x) : a = b := by
  have e : a.repr = b.repr :=
    funext fun x => mkHomOver_injective _ _ (d.app x) (h x)
  cases a; cases b; cases e; rfl

lemma of_total (d : A ⟶ B) (f : X.total ⟶ Y.total)
    (e : ∀ x, (f.app x).base = d.app x) :
    ∃ a : X.Change Y d, a.total = f := by
  choose r hr using fun x => exists_mkHomOver (X.rep x) (Y.rep x) _ (f.app x) (e x)
  refine ⟨⟨r, ?_⟩, NatTrans.ext (funext hr)⟩
  intro x y g; rw [hr, hr]; exact f.naturality g

abbrev id (X : DiagramLift A) : X.Change X (𝟙 _) where
  repr _ := 𝟙 _
  repr_natural _ := (comp_id _).trans (id_comp _).symm

abbrev comp {C : J ⥤ DG.DGCat} {Z : DiagramLift C} {e : B ⟶ C} (b : Y.Change Z e) :
    X.Change Z (d ≫ e) where
  repr x := (a.app x ≫ b.app x).hom
  repr_natural f := (a.total ≫ b.total).naturality f

abbrev reindex {K : Type*} [Category* K] (k : K ⥤ J) :
    (X.reindex k).Change (Y.reindex k) (Functor.whiskerLeft k d) where
  repr x := a.repr (k.obj x)
  repr_natural f := a.naturality (k.map f)

lemma base_ext {R : Recursion J} (hx : X.PushCocartesian R) (hy : Y.PullCartesian R)
    {a b : X.Change Y d} (h : ∀ {x}, R.Base x → a.app x = b.app x) :
    a = b := by
  have e := Recursion.hom_ext hx hy a.total b.total (fun _ => rfl) h
  exact ext fun x => congrArg (fun f => NatTrans.app f x) e

end Change

/-- Build a change recursively from base components. -/
lemma exists_change {R : Recursion J} (rules : R.HasRules)
    (hx : X.PushCocartesian R) (hy : Y.PullCartesian R)
    (d : A ⟶ B)
    (b : ∀ {x}, R.Base x → (X.obj x ⟶ Y.obj x))
    (over : ∀ {x} (h : R.Base x), (b h).base = d.app x)
    (natural : ∀ {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y),
      X.map f ≫ b hy = b hx ≫ Y.map f) :
    ∃ a : X.Change Y d, ∀ {x} (h : R.Base x), a.app x = b h := by
  obtain ⟨f, h, k⟩ :=
    Recursion.exists_hom rules hx hy d.app (fun g => d.naturality g) b over natural
  obtain ⟨a, rfl⟩ := Change.of_total d f h
  exact ⟨a, k⟩

end

structure Anchor (R : Recursion J) (S : TotalRep)
    (v : ∀ {x}, R.Base x → (A.obj x ⟶ S.base)) where
  repr {x} (h : R.Base x) : HomOver (X.rep x) S.rep (v h)
  iso_repr {x} (h : R.Base x) : IsIso (mkHomOver _ _ (v h) (repr h))
  natural_repr {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y) :
    X.map f ≫ mkHomOver _ _ (v hy) (repr hy) = mkHomOver _ _ (v hx) (repr hx)

variable {X} {R : Recursion J} {S : TotalRep}

namespace Anchor

variable {v : ∀ {x}, R.Base x → (A.obj x ⟶ S.base)} (a : X.Anchor R S v)

def app {x} (h : R.Base x) : X.obj x ⟶ S := ⟨_, a.repr h⟩

instance {x} (h : R.Base x) : IsIso (a.app h) := a.iso_repr h

@[reassoc] lemma natural {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y) :
    X.map f ≫ a.app hy = a.app hx :=
  a.natural_repr ..

lemma of_components (v : ∀ {x}, R.Base x → (A.obj x ⟶ S.base))
    (b : ∀ {x}, R.Base x → (X.obj x ⟶ S))
    (over : ∀ {x} (h : R.Base x), (b h).base = v h)
    (iso : ∀ {x} (h : R.Base x), IsIso (b h))
    (natural : ∀ {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y),
      X.map f ≫ b hy = b hx) :
    ∃ a : X.Anchor R S v, ∀ {x} (h : R.Base x), a.app h = b h := by
  choose r hr using fun {x} (h : R.Base x) =>
    exists_mkHomOver (X.rep x) S.rep (v h) (b h) (over h)
  refine ⟨⟨r, ?_, ?_⟩, hr⟩
  · intro x h; rw [hr]; exact iso h
  · intro x y hx hy f; rw [hr, hr]; exact natural ..

end Anchor

private lemma exists_iso {c : DG.DGCat} (u : c ⟶ S.base) (M : DGModule c)
    (i : IsIso u) (e : M = restrict u S.rep) :
    ∃ f : ofRep M ⟶ S, forgetRep.map f = u ∧ IsIso f := by
  subst M
  exact ⟨pullArrow (𝟭 DG.DGCat) u S.rep, rfl, (cartesian_pullArrow (Q := 𝟭 DG.DGCat) u S.rep).isIso
      i⟩

private lemma exists_cartesian {c d : DG.DGCat} (u : c ⟶ d) (M : DGModule c) (N : DGModule d)
    (e : M = restrict u N) :
    ∃ f : ofRep M ⟶ ofRep N, forgetRep.map f = u ∧ Cartesian forgetRep f := by
  subst M
  exact ⟨pullArrow (𝟭 DG.DGCat) u N, rfl, cartesian_pullArrow (Q := 𝟭 DG.DGCat) u N⟩

private lemma exists_cocartesian {c d : DG.DGCat} (u : c ⟶ d) (M : DGModule c) (N : DGModule d)
    (e : N = (push u).obj M) :
    ∃ f : ofRep M ⟶ ofRep N, forgetRep.map f = u ∧ Cocartesian forgetRep f := by
  subst N
  exact ⟨pushArrow (𝟭 DG.DGCat) u M, rfl, cocartesian_pushArrow (Q := 𝟭 DG.DGCat) u M⟩

lemma exists_bicartesian_lift (A : J ⥤ DG.DGCat) (good : R.UniqueRules)
    (S : TotalRep)
    (v : ∀ {x}, R.Base x → (A.obj x ⟶ S.base))
    (iso : ∀ {x} (h : R.Base x), IsIso (v h))
    (natural : ∀ {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y),
      A.map f ≫ v hy = v hx) :
    ∃ X : DiagramLift A, X.PullCartesian R ∧ X.PushCocartesian R ∧ Nonempty (X.Anchor R S v) := by
  obtain ⟨rep, p, q, s⟩ := R.build (P := fun x => DGModule (A.obj x))
    (fun h => restrict (v h) S.rep)
    (fun h => restrict (A.map (R.pullStep h)))
    (fun h => (push (A.map (R.pushStep h))).obj)
  choose b hb ib using fun {x} (h : R.Base x) =>
    exists_iso (v h) (rep x) (iso h) (p h)
  choose c hc car using fun {x} (h : R.CanPull x) => exists_cartesian _ _ _ (q h)
  choose e he coc using fun {x} (h : R.CanPush x) => exists_cocartesian _ _ _ (s h)

  let seed : R.LiftData forgetRep := {
    obj := fun x => ofRep (rep x)
    down := A.map
    down_id := A.map_id
    down_comp := A.map_comp
    base := fun hx hy _ => b hx ≫ inv (b hy)
    base_id := fun hx => IsIso.hom_inv_id (b hx)
    base_comp := fun hx hy hz _ _ => by
      rw [_root_.CategoryTheory.Category.assoc, IsIso.inv_hom_id_assoc]
    over_base := fun hx hy f => by
      rw [← cancel_mono (forgetRep.map (b hy)), ← Functor.map_comp,
          _root_.CategoryTheory.Category.assoc,
        IsIso.inv_hom_id, comp_id, hb, hb, natural hx]
    c := c
    e := e
    over_c := hc
    over_e := he
    cartesian := car
    cocartesian := coc
  }
  choose move hr using fun {x y} (f : x ⟶ y) =>
    exists_mkHomOver (rep x) (rep y) (A.map f) (seed.lift good f) (seed.over good f)
  let X : DiagramLift A := {
    rep, move
    move_id := fun x => (hr _).trans (seed.lift_id good x)
    move_comp := fun f g => by rw [hr,hr,hr]; exact seed.lift_comp ..
  }
  have mapLift {x y} (f : x ⟶ y) : X.total.map f = seed.lift good f := hr f

  refine ⟨X, ?_, ?_, ?_⟩
  · intro x h
    rw [mapLift, seed.lift_c]
    exact car h
  · intro x h
    rw [mapLift, seed.lift_e]
    exact coc h
  · have bNat {x y} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y) :
        X.total.map f ≫ b hy = b hx := by
      rw [mapLift, seed.lift_base good hx hy]
      change (b hx ≫ inv (b hy)) ≫ b hy = _
      rw [_root_.CategoryTheory.Category.assoc, IsIso.inv_hom_id, comp_id]
    obtain ⟨a, _⟩ := Anchor.of_components (X := X) (S := S) v b hb ib bNat
    exact ⟨a⟩

variable {C : J ⥤ DG.DGCat} {Y : DiagramLift B} {Z : DiagramLift C}
    {d : A ⟶ B} {e : B ⟶ C} {T U : TotalRep}
    {v : ∀ {x}, R.Base x → (A.obj x ⟶ S.base)}
    {w : ∀ {x}, R.Base x → (B.obj x ⟶ T.base)}
    {z : ∀ {x}, R.Base x → (C.obj x ⟶ U.base)}

abbrev Anchor.reindex {K : Type*} [Category* K]
    {r : Recursion K} (a : X.Anchor R S v) (k : K ⥤ J)
    (base : ∀ {x}, r.Base x → R.Base (k.obj x)) :
    (X.reindex k).Anchor r S (fun h => v (base h)) where
  repr h := a.repr (base h)
  iso_repr h := a.iso_repr (base h)
  natural_repr hx hy f := a.natural_repr (base hx) (base hy) (k.map f)

variable (a : X.Anchor R S v) (b : Y.Anchor R T w)

/-- Compatible with given action on anchors. -/
def RespectsAnchor (t : S ⟶ T) (f : X.Change Y d) : Prop :=
  ∀ {x} (h : R.Base x), f.app x ≫ b.app h = a.app h ≫ t

lemma exists_respectsAnchor (rules : R.HasRules) (hx : X.PushCocartesian R) (hy : Y.PullCartesian R)
    (t : S ⟶ T) (d : A ⟶ B)
    (base : ∀ {x} (h : R.Base x), d.app x ≫ w h = v h ≫ t.base) :
    ∃ f : X.Change Y d, RespectsAnchor a b t f := by
  let g {x} (h : R.Base x) := a.app h ≫ t ≫ inv (b.app h)
  have sq {x} (h : R.Base x) : g h ≫ b.app h = a.app h ≫ t := by simp [g]
  have over {x} (h : R.Base x) : (g h).base = d.app x := by
    apply (cancel_mono (forgetRep.map (b.app h))).mp
    change (g h ≫ b.app h).base = d.app x ≫ w h
    rw [sq, base]
    rfl
  have nat {x y : J} (hx : R.Base x) (hy : R.Base y) (f : x ⟶ y) :
      X.map f ≫ g hy = g hx ≫ Y.map f := by
    rw [← cancel_mono (b.app hy), _root_.CategoryTheory.Category.assoc,
        _root_.CategoryTheory.Category.assoc (g hx), b.natural hx,
      sq, sq, a.natural_assoc hx]
  obtain ⟨f, hf⟩ := exists_change rules hx hy d g over nat
  exact ⟨f, fun h => by rw [hf h, sq]⟩

namespace RespectsAnchor

variable {a b} {c : Z.Anchor R U z}
    {f : X.Change Y d} {g : Y.Change Z e} {t : S ⟶ T} {u : T ⟶ U}

lemma unique (hx : X.PushCocartesian R) (hy : Y.PullCartesian R) {f' : X.Change Y d}
    (p : RespectsAnchor a b t f) (q : RespectsAnchor a b t f') : f = f' :=
  Change.base_ext hx hy fun h => (cancel_mono (b.app h)).mp ((p h).trans (q h).symm)

end RespectsAnchor

end DiagramLift

end

end OAI.CategoryTheory.DG.RepLift
