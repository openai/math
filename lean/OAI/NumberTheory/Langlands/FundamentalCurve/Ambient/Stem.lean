module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Dock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Pool

/-!
Stems: subdisplay of unary tests in each presentation. The two pools of unary
tests visit each other: the only tests potentially missing are those covered
through a bare test; this forces an empty covering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {U D : Display k}

/-- A unary subdisplay of tests. -/
class Stem (j : DisplayMap U D) : Prop where
  cart {X Y : U.Test} (f : X ⟶ Y) : Cartesian (j.map f)
  ff {X Y : U.Test} : Function.Bijective (j.map (X := X) (Y := Y))
  not_bare (X) : ¬ Bare (j.obj X)
  dichotomy (Y : D.Test) : Bare Y ∨ ∃ X, Nonempty (Y ⟶ j.obj X)

scoped instance (j : DisplayMap U D) [Stem j] : IsSiteMap j where
  cartesian _ _ := Stem.cart _

lemma Scene.dry [IsSite D] (S : Scene D C) {X Y : D.Test}
    (h : Bare X) (h' : ¬ Bare Y) (f : S.obj X ⟶ S.obj Y) :
    Locally X (fun _ _ => False) := by
  obtain ⟨c,hc⟩ := (S.full f).vcover
  exact c.covering.locally (fun i _ _ => h' (S.floor.close
    (h.of_cart (c.vflat i).cartesian) (hc i).choose))

namespace Dock

variable {F : Aff l ⥤ C} (N : Dock F)
variable (i : N.I) {U : Display (N.b i).k}

/-- Stem embedded in dock. -/
abbrev rooted (j : DisplayMap U (N.b i).D) : View (N.b i).e U N.site where
  data X := (N.add i).data (j.obj X)
  map' f := (N.add i).map (j.map f)
  id' _ := by simp
  comp' _ _ := by simp
  base' _ := by simp

variable (j : DisplayMap U (N.b i).D) [Stem j] [IsPrest U]

instance : Pool (N.rooted i j) where
  cart f := N.cart i (Stem.cart f)
  full f := by
    refine (Locally.comap j ((N.b i).S.full f)).mono ?_
    rintro Z p ⟨q,h⟩
    obtain ⟨q,rfl⟩ := (Stem.ff (j := j)).2 q
    exact ⟨q,h⟩
  faithful {X Y f g} h := by
    refine (Locally.comap j ((N.b i).S.faithful (a := j.map f) (b := j.map g) h)).mono ?_
    intro Z p k
    exact (Stem.ff (j := j)).1 (by simp [k])
  sep h := by
    refine (N.b i).S.sep (h.map j ?_)
    intro Z p k W q
    erw [(N.b i).S.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ k

lemma dry {X Z : U.Test} (f : F.obj ((N.b i).e.obj Z.base) ⟶ (N.b i).S.obj (j.obj X)) :
    Locally Z (fun _ _ => False) :=
  Locally.comap j
    (((N.b i).S.dry ((N.b i).S.bare _) (Stem.not_bare _)
      (((N.b i).a _).hom ≫ f)).pull ((N.b i).S.send (𝟙 _)))

lemma visits (i' : N.I) {V : Display (N.b i').k}
    (j' : DisplayMap V (N.b i').D) [Stem j'] :
    Pool.Visits (N.rooted i j) (N.rooted i' j') := by
  intro X
  refine ((N.rooted i j).comapLocally ((N.add i').hit _)).bind ?_
  rintro Z p ⟨Y,a,b,_⟩
  rcases Stem.dichotomy (j := j') Y with h|⟨Y',⟨q⟩⟩
  · have := (N.b i').S.port_iso h
    let f := F.map (baseMap a) ≫ ((N.b i').a _).inv ≫
      inv ((N.b i').S.port Y) ≫ N.arr b
    exact (N.dry i j f).mono (fun _ _ h => h.elim)
  · exact Locally.all (fun _ r => ⟨Y',⟨(N.rooted i j).map r ≫ a ≫ (N.add i').map q⟩⟩)

end Dock
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
