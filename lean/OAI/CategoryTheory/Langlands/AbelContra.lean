module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Contravariant additive functors

Raw API avoiding repeated conversions to opposite types.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

/-- Contravariant additive functor. -/
structure Contra (C : Ac) (D : Ac) where
  obj : C → D
  map : ∀ {X Y}, Mor X Y → Mor (obj Y) (obj X)
  map_aid : ∀ X, map (aid X) = aid (obj X)
  map_seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z), map (f ≫ₐ g) = map g ≫ₐ map f
  map_add : ∀ {X Y} (f g : Mor X Y), map (f + g) = map f + map g

variable {C : Ac} {D : Ac} {E : Ac}

instance : CoeFun (Contra C D) (fun _ => C → D) := ⟨Contra.obj⟩
attribute [simp] Contra.map_aid Contra.map_seq Contra.map_add

variable {X Y : C}

namespace Contra

variable (F : Contra C D)

/-- Two arrow reversals compose to an additive functor. -/
@[instance_reducible]
def seq (G : Contra D E) : AF C E where
  obj X := G (F X)
  map f := G.map (F.map f)
  map_aid := by simp
  map_seq := by simp
  map_add := by simp

def iso (e : IsoA X Y) : IsoA (F Y) (F X) :=
  ⟨F.map e.hom, F.map e.inv, by rw [← map_seq]; simp, by rw [← map_seq]; simp⟩

@[simp] theorem iso_hom (e : IsoA X Y) : (F.iso e).hom = F.map e.hom := rfl
@[simp] theorem iso_inv (e : IsoA X Y) : (F.iso e).inv = F.map e.inv := rfl

theorem map_isIso {f : Mor X Y} (h : f.IsIso) : (F.map f).IsIso :=
  (F.iso h.iso).hom_isIso

@[simp] theorem map_zero (X Y : C) : F.map (0 : Mor X Y) = 0 :=
  add_left_cancel ((F.map_add (0 : Mor X Y) 0).symm.trans (by simp))

def mapHom (X Y : C) : Mor X Y →+ Mor (F Y) (F X) where
  toFun := F.map
  map_add' := F.map_add
  map_zero' := F.map_zero X Y

@[simp] theorem map_neg (f : Mor X Y) : F.map (-f) = -F.map f :=
  (F.mapHom X Y).map_neg f

@[simp] theorem map_sub (f g : Mor X Y) : F.map (f - g) = F.map f - F.map g :=
  (F.mapHom X Y).map_sub f g

def Faithful : Prop := ∀ ⦃X Y⦄, Function.Injective (F.map (X := X) (Y := Y))
def Full : Prop := ∀ ⦃X Y⦄ (f : Mor (F Y) (F X)), ∃ g, F.map g = f
def EssSurj : Prop := ∀ Z, ∃ X, Nonempty (IsoA (F X) Z)

end Contra

/-- Unit of a duality. -/
structure AntiUnit (F : Contra C D) (G : Contra D C) where
  app (X : C) : IsoA X (G (F X))
  natural : ∀ {X Y} (f : Mor X Y), f ≫ₐ (app Y).hom = (app X).hom ≫ₐ G.map (F.map f)

theorem AntiUnit.faithful {F : Contra C D} {G : Contra D C} (u : AntiUnit F G) :
    F.Faithful := fun _ Y _ _ h =>
  (u.app Y).hom_isIso.cancel_right.mp (by rw [u.natural, u.natural, h])

/-- Contravariant equivalence, with triangle identities. -/
structure AntiEquivA (C : Ac) (D : Ac) where
  f : Contra C D
  g : Contra D C
  fg : AntiUnit f g
  gf : AntiUnit g f
  tri : ∀ X, f.map (fg.app X).hom = (gf.app (f X)).inv
  cotri : ∀ Y, g.map (gf.app Y).hom = (fg.app (g Y)).inv

namespace AntiEquivA

variable (e : AntiEquivA C D)

@[instance_reducible] def symm : AntiEquivA D C := ⟨e.g, e.f, e.gf, e.fg, e.cotri, e.tri⟩

theorem faithful : e.f.Faithful := e.fg.faithful
theorem essSurj : e.f.EssSurj := fun Y => ⟨e.g Y, ⟨(e.gf.app Y).symm⟩⟩

theorem full : e.f.Full := by
  intro X Y f
  refine ⟨(e.fg.app X).hom ≫ₐ e.g.map f ≫ₐ (e.fg.app Y).inv, ?_⟩
  apply e.gf.faithful
  apply (e.fg.app X).hom_isIso.cancel_left.mp
  rw [← e.fg.natural]; simp

end AntiEquivA
end OAI.CategoryTheory.Langlands
