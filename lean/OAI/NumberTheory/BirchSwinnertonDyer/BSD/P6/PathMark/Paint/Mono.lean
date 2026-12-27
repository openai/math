module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Tile

/-!
# Strict embedding tricks

An `Emb` is a functor injective on objects and on each hom set. These two
conditions let us recover a cube from its image.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {I S T : Type*} [Category* I] [Category* S] [Category* T]

/-- Strict (not necessarily full) embedding criterion. -/
structure Emb (F : S ⥤ T) : Prop where
  obj : Function.Injective F.obj
  arr {x y : S} : Function.Injective (F.map (X := x) (Y := y))

theorem Emb.he_arr {F : S ⥤ T} (h : Emb F) {x y x' y' : S}
    {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x') (hy : y = y') (e : F.map f ≍ F.map g) : f ≍ g := by
  subst x' y'
  exact heq_of_eq (h.arr (eq_of_heq e))

theorem arrCongr {P Q : I ⥤ S} (e : P = Q) {x y} (f : x ⟶ y) : P.map f ≍ Q.map f := by rw [e]

theorem Emb.ext {F : S ⥤ T} (h : Emb F) {P Q : I ⥤ S} (e : P ⋙ F = Q ⋙ F) : P = Q := by
  have ho (x) : P.obj x = Q.obj x := h.obj (Functor.congr_obj e x)
  exact Functor.hext ho (fun x y f => h.he_arr (ho x) (ho y) (arrCongr e f))

/-- Reassign objects, conjugating by a chosen iso. -/
def renameObj (P : I ⥤ S) (q : I → S) (e : ∀ x, P.obj x ≅ q x) : I ⥤ S where
  obj := q
  map {x y} f := (e x).inv ≫ P.map f ≫ (e y).hom
  map_id := by simp
  map_comp := by intros; simp


def renameIso (P : I ⥤ S) (q : I → S) (e : ∀ x, P.obj x ≅ q x) :
    P ≅ renameObj P q e :=
  NatIso.ofComponents e (by intros; simp [renameObj])

theorem rename_eq (P : I ⥤ S) (q : I → S) (h : ∀ x, P.obj x = q x) :
    renameObj P q (fun x => eqToIso (h x)) = P :=
  (Functor.ext_of_iso (renameIso ..) h (fun _ => rfl)).symm

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]

theorem Emb.tile {F : C ⥤ D} (h : Emb F) : Function.Injective (Tile.push F) := by
  rintro ⟨n,p⟩ ⟨m,q⟩ e
  have : n = m := congrArg Tile.n e
  subst m
  have : p = q := h.ext (by simpa [Tile.push] using e)
  rw [this]

theorem Emb.push {F : C ⥤ D} (h : Emb F) : Function.Injective (push F) :=
  Free.inj h.tile

theorem lift_support (F : C ⥤ D) (d : ℤ) (x : Row D)
    (h : ∀ t ∈ x.support, dot t ∈ (grade C d).map (push F)) :
    ∃ y, At d y ∧ push F y = x := by
  let g := (grade C d).map (push F)
  change x ∈ g
  exact Free.supportInd x g.zero_mem (fun _ _ => g.add_mem) (fun c _ => g.smul_mem c) h

/-! ### Classes modulo iso -/

def twig (S : Type*) [Category* S] : Setoid S where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X => ⟨.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def Stem (S : Type*) [Category* S] := Quotient (twig S)

def bud (X : S) : Stem S := Quotient.mk _ X

theorem bud_eq (X Y : S) : bud X = bud Y ↔ Nonempty (X ≅ Y) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem bud_iso {X Y : S} (e : X ≅ Y) : bud X = bud Y := (bud_eq ..).mpr ⟨e⟩

namespace Stem

def pick (s : Stem S) : S := Quotient.out s

@[simp] theorem bud_pick (s : Stem S) : bud s.pick = s := Quotient.out_eq _

def repIso (X : S) : X ≅ (bud X).pick :=
  Classical.choice ((bud_eq ..).mp (bud_pick _).symm)

@[elab_as_elim] theorem ind {motive : Stem S → Prop} (s) (obj : ∀ X, motive (bud X)) :
    motive s := Quotient.inductionOn s obj

def lift {α : Type*} (f : S → α) (h : ∀ X Y : S, (X ≅ Y) → f X = f Y) :
    Stem S → α := Quotient.lift f (fun _ _ ⟨e⟩ => h _ _ e)

def map (F : S ⥤ T) : Stem S → Stem T :=
  lift _ (fun _ _ e => bud_iso (F.mapIso e))

@[simp] theorem map_bud (F : S ⥤ T) (X) : map F (bud X) = bud (F.obj X) := rfl

end BSD.P6.PathMark.Paint.Stem
end
end OAI.NumberTheory.BirchSwinnertonDyer
