module
public import OAI.NumberTheory.BSD.Cat.Cyl.BiTransport

/-!
# Realizing bi-transports by bi-exact functors

Iterating the one-sided bi-transport extension.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model
open Stage

variable {C D E : Stage}

/-! ## Transport from a stage is an exact functor -/

namespace IsTransport

variable {F : C.toAddSeed.Model D} {p : ∀ {X : C.Obj}, X.Cut → (F.obj X).Cut}
  (h : (Model.id C).IsTransport F p) {X Y : C.Obj}

include h
open Obj

theorem map_ker (f : X ⟶ₒ Y) : p f.ker = (F.map f).ker :=
  (h.pre f ⊥).trans (by rw [h.bot]; rfl)

theorem map_range (f : X ⟶ₒ Y) : p f.range = (F.map f).range :=
  (h.image f ⊤).trans (by rw [h.top]; rfl)

public theorem cut_eq (U : X.Cut) : F.toStage.cut U = p U := by
  change (F.map U.incl).range = _
  rw [← h.map_range, U.range_incl]

public theorem exact : F.toStage.Exact := by
  have ex {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
      (e : f.Exact g) : (F.map f).Exact (F.map g) := by
    rw [Hom.Exact, ← h.map_range, ← h.map_ker, e]
  refine { map_lexact := ?_, map_rexact := ?_ }
  · intro X Y Z f g e
    refine ⟨?_,ex e.2⟩
    change Function.Injective (F.map f)
    rw [← Hom.ker_eq_bot, ← h.map_ker, Hom.ker_eq_bot.mpr e.1]
    exact h.bot X
  · intro X Y Z f g e
    refine ⟨ex e.1,?_⟩
    change Function.Surjective (F.map g)
    rw [← Hom.range_eq_top, ← h.map_range, Hom.range_eq_top.mpr e.2]
    exact h.top Z

end IsTransport

namespace BiTransport
universe u v w z
variable {S : AddSeed.{u,v}} {T : AddSeed.{w,z}}
  {M : S.Model C} {N : T.Model D}

/-- Realization as a bi-exact functor on the entire stages. -/
public structure Realization (b : M.BiTransport N E) where
  F : BiAddFun C D E
  exact : F.Exact
  vol (X Y) : (F.obj X Y).vol = X.vol * Y.vol
  iso (x y) : F.obj (M.obj x) (N.obj y) ≅ₒ b.obj x y
  naturalR (y) {x x' : S.Obj} (f : x ⟶ₚ x') :
    Sq (iso x y).hom (iso x' y).hom ((F.right (N.obj y)).map (M.map f)) ((b.right y).map f)
  naturalL (x) {y y' : T.Obj} (g : y ⟶ₚ y') :
    Sq (iso x y).hom (iso x y').hom ((F.left (M.obj x)).map (N.map g)) (b.lmap x g)
  cutR (y) {x} (U : (M.obj x).Cut) :
    (iso x y).hom.map ((F.right (N.obj y)).cut U) = b.cutR y U
  cutL (x) {y} (V : (N.obj y).Cut) :
    (iso x y).hom.map ((F.left (M.obj x)).cut V) = b.cutL x V

namespace Realization
variable {b : M.BiTransport N E}

def flip (r : b.Realization) : b.flip.Realization where
  F := r.F.flip
  exact := ⟨r.exact.right,r.exact.left⟩
  vol X Y := (r.vol Y X).trans (mul_comm _ _)
  iso x y := r.iso y x
  naturalR := r.naturalL
  naturalL := r.naturalR
  cutR := r.cutL
  cutL := r.cutR

def restrict {d : (Model.id C).BiTransport N E}
    (r : d.Realization) (e : b.Comparison d) : b.Realization where
  F := r.F
  exact := r.exact
  vol := r.vol
  iso x y := (r.iso (M.obj x) y).trans (e.iso x y)
  naturalR y _ _ f := (r.naturalR y (M.map f)).vert (e.naturalR y f)
  naturalL x _ _ g := (r.naturalL (M.obj x) g).vert (e.naturalL x g)
  cutR y x U :=
    (Obj.Hom.comp_map ..).trans
      ((congrArg (e.iso x y).hom.map (r.cutR y U)).trans (e.cutR y U))
  cutL x y V :=
    (Obj.Hom.comp_map ..).trans
      ((congrArg (e.iso x y).hom.map (r.cutL (M.obj x) V)).trans (e.cutL x V))

end Realization

section

variable (d : (Model.id C).BiTransport (Model.id D) E)

@[implicit_reducible] def curry : Curry C D E where
  right Y := (d.right Y).toStage
  map g := ⟨fun X => d.lmap X g,fun f => d.naturality f g⟩
  map_id Y X := d.lmap_id X Y
  map_comp g' g X := d.lmap_comp X g' g
  map_add g g' X := d.lmap_add X g g'

def base : d.Realization where
  F := d.curry.uncurry
  exact := {
    left X := by rw [Curry.uncurry_left]; exact (d.transportL X).exact
    right Y := by rw [Curry.uncurry_right]; exact (d.transportR Y).exact
  }
  vol := d.vol
  iso _ _ := .refl _
  naturalR Y _ _ f := ⟨d.curry.uncurry_map_id_right f Y⟩
  naturalL X _ _ g := ⟨d.curry.uncurry_map_id_left X g⟩
  cutR Y X U :=
    (Obj.Hom.id_map _).trans
      ((congrArg Obj.Hom.range (d.curry.uncurry_map_id_right U.incl Y)).trans
        ((d.transportR Y).cut_eq U))
  cutL X Y V :=
    (Obj.Hom.id_map _).trans
      ((congrArg Obj.Hom.range (d.curry.uncurry_map_id_left X V.incl)).trans
        ((d.transportL X).cut_eq V))

end

/-- Extend to a bi-exact functor by using one-sided extension twice.
At the final stage both seeds give whole categories, so a bi-transport
is already a bi-exact functor. -/
public theorem realize [E.Strict] [GenAPI.{u,v}] [GenAPI.{w,z}]
    (b : M.BiTransport N E) (hm : M.Generates) (hn : N.Generates) :
    Nonempty b.Realization := by
  obtain ⟨d,⟨e⟩⟩ := b.extend hm
  obtain ⟨d',⟨e'⟩⟩ := d.flip.extend hn
  have r : d.Realization := (d'.base.restrict e').flip
  exact ⟨r.restrict e⟩

end ShaFiniteness.AddSeed.Model.BiTransport
