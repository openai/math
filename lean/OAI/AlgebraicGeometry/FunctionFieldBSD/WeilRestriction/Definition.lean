module
public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.GroupSections

/-!
## Weil restriction: interface

For f : Y → X, G a group scheme over Y, R one over X.
We express "R is a Weil restriction of G along f" by the operation
feeding an R-section on T into a G-section on U, for any square

    U ----g----> T
    |            |
    u            t
    |            |
    v            v
    Y ----f----> X.

This must be natural in the square (preserving pullbacks of sections)
and an isomorphism if the square is cartesian.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {X Y : Scheme.{0}}

structure WeilRes (f : Y ⟶ X) (R : AGp X) (G : AGp Y) where
  proj {T U : Scheme.{0}} {t : T ⟶ X} {u : U ⟶ Y}
    (g : U ⟶ T) (h : g ≫ t = u ≫ f) : Sec R t →+ Sec G u
  natural {T U T' U' : Scheme.{0}} {t : T ⟶ X} {u : U ⟶ Y}
    {t' : T' ⟶ X} {u' : U' ⟶ Y}
    {g : U ⟶ T} {g' : U' ⟶ T'}
    (h : g ≫ t = u ≫ f) (h' : g' ≫ t' = u' ≫ f)
    {a : T' ⟶ T} {b : U' ⟶ U}
    (ha : a ≫ t = t') (hb : b ≫ u = u') (w : g' ≫ a = b ≫ g)
    (s : Sec R t) :
    proj g' h' (Sec.pull a ha s) = Sec.pull b hb (proj g h s)
  bijective {T U : Scheme.{0}} {t : T ⟶ X} {u : U ⟶ Y} {g : U ⟶ T}
    (h : IsPullback g u t f) : Function.Bijective (proj g h.w)

namespace WeilRes

variable {f : Y ⟶ X} {R : AGp X} {G : AGp Y} (r : WeilRes f R G)
  {T U T' U' : Scheme.{0}} {t : T ⟶ X} {u : U ⟶ Y}
  {t' : T' ⟶ X} {u' : U' ⟶ Y}

def equiv {g : U ⟶ T} (h : IsPullback g u t f) : Sec R t ≃+ Sec G u :=
  AddEquiv.ofBijective _ (r.bijective h)

@[simp] lemma equiv_apply {g : U ⟶ T} (h : IsPullback g u t f) (s : Sec R t) :
    r.equiv h s = r.proj g h.w s := rfl

lemma proj_pull (g : U ⟶ T') (h : g ≫ t' = u ≫ f)
    (a : T' ⟶ T) (ha : a ≫ t = t') (s : Sec R t) :
    r.proj g h (Sec.pull a ha s) =
      r.proj (g ≫ a) (by rw [Category.assoc, ha, h]) s := by
  rw [r.natural _ h ha (Category.id_comp _) (Category.id_comp _).symm, Sec.pull_id]

lemma pull_proj (g : U ⟶ T) (h : g ≫ t = u ≫ f)
    (b : U' ⟶ U) (hb : b ≫ u = u') (s : Sec R t) :
    Sec.pull b hb (r.proj g h s) =
      r.proj (b ≫ g) (by rw [Category.assoc, h, ← Category.assoc, hb]) s := by
  rw [← r.natural h _ (Category.id_comp _) hb (Category.comp_id _), Sec.pull_id]

end WeilRes
end OAI.AlgebraicGeometry.FunctionFieldBSD
