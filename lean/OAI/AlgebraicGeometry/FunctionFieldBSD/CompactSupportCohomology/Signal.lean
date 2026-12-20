module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pack
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Exact cochain-valued functors

An exact additive functor from abelian sheaves to cochain complexes.
A natural endomorphism induces observable functors on cohomology.
-/
@[expose] public section
noncomputable section
open Function OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel

/-- Finite cohomology, concentrated at indicated positions. -/
structure Band (P : ℤ → Prop) (X : Cx) : Prop where
  finite (i) : Finite (X.H i)
  zero (i) : ¬ P i → Subsingleton (X.H i)

namespace Band
variable {P Q : ℤ → Prop} {X : Cx} {Y : Cx} {Z : Cx}

lemma mono (x : Band P X) (h : ∀ i, P i → Q i) : Band Q X :=
  ⟨x.finite, fun i n => x.zero i (n <| h i ·)⟩

lemma reflect (y : Band P Y) {f : ∀ i, X.H i → Y.H i}
    (inj : ∀ i, Injective (f i)) : Band P X where
  finite i :=
    have := y.finite i
    Finite.of_injective _ (inj i)
  zero i n :=
    have := y.zero i n
    (inj i).subsingleton

lemma mid {f : ∀ i, X.H i →+ Y.H i} {g : ∀ i, Y.H i →+ Z.H i}
    (h : ∀ i, Exact (f i) (g i)) (x : Band P X) (z : Band P Z) : Band P Y where
  finite i :=
    have := x.finite i
    have := z.finite i
    OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.fin_exact (h i)
  zero i n := zero_of_exact_zero (h i) (x.zero i n) (z.zero i n)

lemma origin {f : Y ⟶ₖ Z} (x : Band P (fiber f)) (z : Band P Z) : Band P Y :=
  mid (fiber.les f).mid x z

lemma on_fiber {f : Y ⟶ₖ Z}
    (fY : ∀ i, Finite (Y.H i)) (fZ : ∀ i, Finite (Z.H i))
    (inj : ∀ i, ¬ P i → Injective (f.H i))
    (sur : ∀ i, ¬ P (i+1) → Surjective (f.H i)) :
    Band P (fiber f) where
  finite i := OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.fin_exact ((fiber.les f).left (sub_add_cancel i 1))
  zero i n :=
    let s := fiber.les f
    let e := sub_add_cancel i 1
    zero_of_exact_surj_inj (s.right e) (s.left e) (s.mid i)
      (sur _ (by rwa [e])) (inj _ n)

end Band

universe u

structure Signal (S : Site.{u}) where
  obj : AbSh.{u,0} S → Cx.{u}
  map {A B} : A.Hom B → (obj A ⟶ₖ obj B)
  add {A B : AbSh S} (f g : A.Hom B) : map (f + g) = map f + map g
  id (A) : map (.id A) = .id _
  comp {A B C : AbSh S} (f : B.Hom C) (g : A.Hom B) :
    map (f.comp g) = (map f).comp (map g)
  ses {A B C : AbSh S} {f : A.Hom B} {g : B.Hom C} :
    AbSh.ShortExact f g → ShortExact (map f) (map g)

namespace Signal
variable {S T : Site.{u}}


attribute [local irreducible] Cx.Hom.comp CxSh.Arrow.rg Pocket.bank

@[implicit_reducible]
def ordinary (S : Site) : Signal S where
  obj A := (A.single 0).Rsections
  map f := (f.single 0).rg
  add f g := by rw [AbSh.Hom.single_add, CxSh.Hom.rg_add]
  id A := by rw [AbSh.Hom.single_id, CxSh.Hom.rg_id]
  comp f g := by rw [AbSh.Hom.single_comp, CxSh.Hom.rg_comp]
  ses h := (h.single 0).rg

@[implicit_reducible]
def compact {U : Bool → Site} (r : ∀ v, Geom (U v) S) : Signal S where
  obj A := (pack r A).C
  map f := (packMap r f).C
  add f g := by rw [packMap_add, Pocket.Hom.add_C]
  id A := by rw [packMap_id, Pocket.Hom.id_C]
  comp f g := by rw [packMap_comp, Pocket.Hom.comp_C]
  ses h := (packMap_ses r h).C

@[implicit_reducible]
def via (A : Signal S) (r : Geom S T) : Signal T where
  obj F := A.obj (r.pullAb F)
  map f := A.map (r.pullAbHom f)
  add f g := A.add (r.pullAbHom f) (r.pullAbHom g)
  id _ := A.id _
  comp f g := A.comp (r.pullAbHom f) (r.pullAbHom g)
  ses h := A.ses (h.pullAb _)


structure Arrow (X Y : Signal S) where
  app (A) : X.obj A ⟶ₖ Y.obj A
  nat {A B : AbSh S} (f : A.Hom B) :
    (app B).comp (X.map f) = (Y.map f).comp (app A)

variable {X Y : Signal S}

@[implicit_reducible]
def Arrow.via (e : X.Arrow Y) (r : Geom S T) : (X.via r).Arrow (Y.via r) where
  app _ := e.app _
  nat _ := e.nat _

@[implicit_reducible]
def Arrow.fib (e : X.Arrow Y) : Signal S where
  obj A := fiber (e.app A)
  map f := fiber.map _ _ (e.nat f)
  add f g := by
    refine Cx.Hom.ext fun i x => fiber.ext
      (Cx.Hom.congr_f (X.add f g) (fiber.fst x)) (Cx.Hom.congr_f (Y.add f g) (fiber.snd x))
  id A := by simp only [X.id, Y.id, fiber.map_id]
  comp f g := by simp only [fiber.map_comp, X.comp, Y.comp]
  ses {A B C f g} h :=
    ShortExact.fiber_maps _ _ _ (e.nat f).symm (e.nat g).symm (X.ses h) (Y.ses h)

@[implicit_reducible]
def Arrow.fibEndo (e : X.Arrow Y) (s : X.Arrow X) (t : Y.Arrow Y)
    (comm : ∀ A, (e.app A).comp (s.app A) = (t.app A).comp (e.app A)) :
    e.fib.Arrow e.fib where
  app A := fiber.map _ _ (comm A)
  nat f := by
    dsimp only [Arrow.fib]
    simp only [fiber.map_comp, s.nat, t.nat]

@[implicit_reducible]
def Arrow.obs (s : X.Arrow X) (i : ℤ) : Obs.{u} S where
  obj A := (X.obj A).H i
  map := AddMonoidHom.mk' (fun f => (X.map f).H i) fun _ _ => by rw [X.add, Cx.Hom.add_H]
  id {A} := by change (X.map _).H i = _; rw [X.id, Cx.Hom.id_H]
  comp f g := by
    change (X.map (f.comp g)).H i = ((X.map f).H i).comp ((X.map g).H i)
    rw [X.comp,Cx.Hom.comp_H]
  phi A := (s.app A).H i
  comm {A B} f x := by
    change (s.app B).H i ((X.map f).H i x) = (X.map f).H i _
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, s.nat, Cx.Hom.comp_H]; rfl

lemma Arrow.good (s : X.Arrow X) {i : ℤ} {n : ℕ}
    (cell : ∀ {A}, LisseMod n A → Band (· = i) (X.obj A)) : (s.obs i).Good n where
  finite h := (cell h).finite i
  ses ha _ hc _ _ e := by
    have l := (X.ses e).les
    exact ⟨inj_of_exact_zero (l.left (sub_add_cancel i 1)) ((cell hc).zero _ (by omega)),
      l.mid _,
      surj_of_exact_zero (l.right rfl) ((cell ha).zero _ (by omega))⟩

end Signal
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
