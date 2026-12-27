module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs

/-! # Basic identities on saturated transformations

For small diagrams, working directly with components (`comp_app` and
`pre`, `post`, or just `simp`) can also be useful.

We also give right-indexed unsaturation: the component at x used for a
degree d map has source at x-d rather than target at x+d.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}
variable {d' e' c : T}

namespace Sat

@[simp]
lemma relax_relax (f : Sat F G d) (p : d ≤ e) (q : e ≤ c) :
    (f.relax p).relax q = f.relax (p.trans q) := rfl

@[simp]
lemma relax_refl (f : Sat F G d) : f.relax le_rfl = f := rfl

lemma relax_comp (f : Sat F G d) (g : Sat G H e) (p : d ≤ d') (q : e ≤ e') :
    (f.relax p).comp (g.relax q) = (f.comp g).relax (add_le_add p q) := by
  ext
  rw [relax_app]
  exact (comp_app f g (add_le_add_right p _) _).symm

lemma relax_comp_left (f : Sat F G d) (g : Sat G H e) (p : d ≤ d') :
    (f.relax p).comp g = (f.comp g).relax (add_le_add_left p _) :=
  relax_comp f g p le_rfl

lemma relax_comp_right (f : Sat F G d) (g : Sat G H e) (p : e ≤ e') :
    f.comp (g.relax p) = (f.comp g).relax (add_le_add_right p _) :=
  relax_comp f g le_rfl p

lemma id_comp (f : Sat F G d) :
    (id F).comp f = f.relax (zero_add d).ge := by
  ext; simp

lemma comp_id (f : Sat F G d) :
    f.comp (id G) = f.relax (add_zero d).ge := by
  ext; simp

lemma assoc (f : Sat F G d) (g : Sat G H e) (h : Sat H K c) :
    (f.comp g).comp h = (f.comp (g.comp h)).relax (add_assoc ..).ge := by
  ext x y hy
  rw [comp_app _ _ (y := x+d+e) (add_assoc ..).ge
    (by rwa [add_assoc x d, add_assoc]), comp_app', Category.assoc]
  rfl

lemma ofNat_comp (f : F ⟶ G) (g : G ⟶ H) :
    ofNat (f ≫ g) = ((ofNat f).comp (ofNat g)).relax (add_zero _).le := by
  ext x y h
  rw [relax_app, comp_app _ _ (by simp : x + 0 ≤ x) h]
  simp

@[simp]
lemma ofNat_id (F : T ⥤ C) : ofNat (𝟙 F) = id F := by
  ext; simp

/-- Evaluate the degree-zero part of a degree-nonpositive composite. -/
@[reassoc]
lemma nat_comp_app (f : Sat F G d) (g : Sat G H e) {x y : T}
    (h₁ : x + d ≤ y) (h₂ : y + e ≤ x) {p} :
    ((f.comp g).relax p).nat.app x = f.app x y h₁ ≫ g.app y x h₂ :=
  by rw [nat_app, relax_app, comp_app _ _ h₁ h₂]

section

variable [HasZeroMorphisms C]

lemma comp_zero (f : Sat F G d) : f.comp (0 : Sat G H e) = 0 := by
  ext; simp

lemma zero_comp (g : Sat G H e) : (0 : Sat F G d).comp g = 0 := by
  ext; simp

lemma relax_zero (h : d ≤ e) : (0 : Sat F G d).relax h = 0 := rfl

end

section

variable [Preadditive C]

lemma add_comp (f g : Sat F G d) (h : Sat G H e) :
    (f + g).comp h = f.comp h + g.comp h := by
  ext; simp

lemma comp_add (f : Sat F G d) (g h : Sat G H e) :
    f.comp (g + h) = f.comp g + f.comp h := by
  ext; simp

lemma relax_add (f g : Sat F G d) (h : d ≤ e) :
    (f + g).relax h = f.relax h + g.relax h := rfl

@[simps]
def relaxHom (h : d ≤ e) : Sat F G d →+ Sat F G e :=
  ⟨⟨(·.relax h), rfl⟩, fun _ _ => rfl⟩

/-- Precomposition. -/
@[simps]
def precomp (f : Sat F G d) : Sat G H e →+ Sat F H (d + e) :=
  ⟨⟨f.comp, comp_zero _⟩, comp_add _⟩

/-- Postcomposition. -/
@[simps]
def postcomp (g : Sat G H e) : Sat F G d →+ Sat F H (d + e) :=
  ⟨⟨(·.comp g), zero_comp _⟩, fun _ _ => add_comp ..⟩

end

section

-- Compositions with translateBack.
set_option backward.isDefEq.respectTransparency false

/-- Use subtraction (very similar to `translate (-d)`, but defeq `x - d`). -/
@[simps]
def translateBack (d : T) : T ⥤ T where
  obj x := x - d
  map f := homOfLE (sub_le_sub_right f.le _)

/-- Unsaturate indexed by the final twist. -/
@[simps]
def asNat' (f : Sat F G d) : translateBack d ⋙ F ⟶ G where
  app x := f.app (x - d) x (sub_add_cancel x d).le
  naturality _ _ g := (f.pre (homOfLE (sub_le_sub_right g.le d)) _).trans (f.post _ g).symm

/-- Saturate an arrow indexed by the final twist. -/
@[simps]
def ofAsNat' (f : translateBack d ⋙ F ⟶ G) : Sat F G d where
  app _ _ h := F.map (homOfLE (le_sub_iff_add_le.mpr h)) ≫ f.app _
  pre _ _ := by rw [← F.map_comp_assoc]; rfl
  post _ _ := by
    rw [Category.assoc, ← f.naturality, Functor.comp_map, ← F.map_comp_assoc]
    rfl

@[simp]
lemma ofAsNat'_asNat' (f : Sat F G d) : ofAsNat' f.asNat' = f := by
  ext; simp

@[simp]
lemma asNat'_ofAsNat' (f : translateBack d ⋙ F ⟶ G) : (ofAsNat' f).asNat' = f := by
  ext
  simp

/-- To check equality, it is enough to evaluate on pairs x-d, x. -/
lemma ext_back {f g : Sat F G d}
    (h : ∀ x, f.app (x - d) x (sub_add_cancel ..).le = g.app (x - d) x (sub_add_cancel ..).le) :
    f = g := by
  apply Function.LeftInverse.injective ofAsNat'_asNat'
  ext
  apply h

end

end Sat

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
