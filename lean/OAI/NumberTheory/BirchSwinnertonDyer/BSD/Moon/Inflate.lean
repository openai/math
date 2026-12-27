module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge.DiskBox

/-!
# Inflating to a divisible resolution

A fixed construction on DGs, lifted to boxes. We need the natural map
into the enlargement but don't need a raw functor. Commutes with pull
strictly. We use an opaque package so downstream definitional equality
tests need never look into the construction.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
open Plate CategoryTheory

/-- A construction of divisible resolutions compatible with boxes. -/
structure Inflater where
  obj : DG → DG
  η (D : DG) : D.Hom (obj D)
  mono (D : DG) : Function.Injective (η D)
  qi (D : DG) : (η D).QI
  ge {D : DG} {i} : D.GE i → (obj D).GE i
  div (D : DG) : Divisible (obj D)
  gl {X : Land} (A : Box X) : (∀ x, obj (A.stalk x)) → Prop
  law {X : Land} (A : Box X) :
    Box.Law (fun x => obj (A.stalk x)) (fun _ f => gl (A.pull f))
  pass {X : Land} (A : Box X) s :
    A.Gl (𝟙 X) s → gl A (fun x => η _ (s x))

open Enlarge in
opaque inflater : Inflater := {
  obj := enlarged
  η := enlarge
  mono _ := enlarge_injective
  qi _ := qi_enlarge
  ge := enlarged_ge
  div _ := enlarged_divisible
  gl A := (big A).Gl (𝟙 _)
  law A := (big A).law
  pass _ _ h := passes_big h
}

def expand : DG → DG := inflater.obj
def expandIn (D : DG) : D.Hom (expand D) := inflater.η _


theorem injective_expandIn (D : DG) : Function.Injective (expandIn D) :=
  inflater.mono _

theorem qi_expandIn (D : DG) : (expandIn D).QI :=
  inflater.qi _

theorem ge_expand {D : DG} {i} (h : D.GE i) : (expand D).GE i :=
  inflater.ge h

theorem divisible_expand (D : DG) : Divisible (expand D) :=
  inflater.div _

namespace Box

variable {X Y : Land}

/-- Section predicate factored through just the data, as in Boxdot. -/
def inflateGl (S : X.Pt → DG)
    (G : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, S (f y)) → Prop)
    (s : ∀ x, expand (S x)) : Prop :=
  ∃ l, inflater.gl ⟨S,G,l⟩ s

private theorem inflateGl_iff (A : Box X) (s) :
    inflateGl A.stalk A.Gl s ↔ inflater.gl A s :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨A.law,h⟩⟩

variable (A : Box X)

/-- A canonical divisible resolution. -/
@[instance_reducible, expose]
def inflate : Box X where
  stalk x := expand (A.stalk x)
  Gl _ f := inflateGl (fun y => A.stalk (f y)) (fun _ g => A.Gl (g ≫ f))
  law := by
    convert! inflater.law A using 1
    funext Y f s
    exact propext (inflateGl_iff (pull f A) _)

theorem pull_inflate (f : Y ⟶ X) :
    pull f A.inflate = (pull f A).inflate := rfl

theorem stalk_inflate (x) :
    A.inflate.stalk x = expand (A.stalk x) := rfl


theorem RawGE.inflate {A : Box X} {i} (h : A.RawGE i) : A.inflate.RawGE i :=
  fun x => ge_expand (h x)

@[simp] theorem divisible_inflate : A.inflate.IsDivisible :=
  fun _ => divisible_expand _

theorem passes_inflate : Passes A A.inflate (fun _ => expandIn _) :=
  fun _ f _ h => (inflateGl_iff (pull f A) _).mpr (inflater.pass _ _ h)

/-- The natural map into the resolution. -/
@[expose] def infIn : A.raw A.inflate :=
  raw.ofHom _ (passes_inflate A)

theorem infIn_apply (x a) : A.infIn x a = expandIn _ a := rfl

theorem closed_infIn : A.infIn.Closed 0 :=
  raw.closed_ofHom ..

theorem monic_infIn : A.infIn.Monic :=
  fun _ => injective_expandIn _

theorem rp_infIn (f : Y ⟶ X) : rp f A.infIn = (pull f A).infIn := rfl

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
