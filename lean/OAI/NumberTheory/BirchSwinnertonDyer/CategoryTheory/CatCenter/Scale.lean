module
public import Mathlib.CategoryTheory.Center.Preadditive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push

/-!
# Central scaling and scaled inversion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.CatCenter

open Limits

variable {C D E J : Type*} [Category* C] [Category* D] [Category* E] [Category* J]
variable {X Y Z : C}

@[simp] lemma app_one (X : C) : CatCenter.app 1 X = 𝟙 X := rfl

def Pairs (z : CatCenter C) (w : CatCenter D) (F : C ⥤ D) : Prop :=
  ∀ X, F.map (z.app X) = w.app (F.obj X)

variable {z y : CatCenter C} {u w : CatCenter D} {F : C ⥤ D}

lemma Pairs.trans {G : D ⥤ E} {v : CatCenter E} (h : z.Pairs w F) (k : w.Pairs v G) :
    z.Pairs v (F ⋙ G) := fun _ => (congrArg G.map (h _)).trans (k _)

lemma Pairs.mul (h : y.Pairs u F) (k : z.Pairs w F) : (y * z).Pairs (u * w) F := by
  intro X
  rw [mul_app, mul_app, F.map_comp, h, k]

/-- An arrow admits a scaled inverse. -/
def Invertible (z : CatCenter C) (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, f ≫ g = z.app X ∧ g ≫ f = z.app Y

variable {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Invertible

lemma map (hf : z.Invertible f) (h : z.Pairs w F) : w.Invertible (F.map f) := by
  obtain ⟨g, hl, hr⟩ := hf
  exact ⟨F.map g, by rw [← F.map_comp, hl, h], by rw [← F.map_comp, hr, h]⟩

lemma comp (hf : y.Invertible f) (hg : z.Invertible g) :
    (y * z).Invertible (f ≫ g) := by
  obtain ⟨i, h₁, h₂⟩ := hf
  obtain ⟨j, h₃, h₄⟩ := hg
  refine ⟨j ≫ i, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g, h₃, ← z.naturality, ← Category.assoc, h₁, mul_app]
  · rw [Category.assoc, ← Category.assoc i, h₂, y.naturality_assoc, h₄, mul_app]

lemma of_iso (z : CatCenter C) (f : X ⟶ Y) [IsIso f] : z.Invertible f :=
  ⟨inv f ≫ z.app X, by simp, by rw [Category.assoc, ← z.naturality, IsIso.inv_hom_id_assoc]⟩

lemma of_dvd (hf : y.Invertible f) (h : y ∣ z) : z.Invertible f := by
  obtain ⟨v, rfl⟩ := h
  simpa using hf.comp (of_iso v (𝟙 Y))

lemma comp_iso (hf : z.Invertible f) (g : Y ⟶ Z) [IsIso g] : z.Invertible (f ≫ g) := by
  simpa using hf.comp (of_iso 1 g)

lemma iso_comp (hg : z.Invertible g) (f : X ⟶ Y) [IsIso f] : z.Invertible (f ≫ g) := by
  simpa using (of_iso 1 f).comp hg

end Invertible

lemma invertible_one : Invertible 1 f ↔ IsIso f :=
  ⟨fun h => ⟨h⟩, fun _ => .of_iso ..⟩

lemma Invertible.isIso (hf : z.Invertible f) (hz : IsUnit z) : IsIso f :=
  invertible_one.mp (hf.of_dvd (hz.dvd ..))

section

variable [Preadditive C] [Preadditive D]

@[simp] lemma app_zero (X : C) : CatCenter.app 0 X = 0 := rfl

lemma app_natCast (n : ℕ) (X : C) : (n : CatCenter C).app X = n • 𝟙 X := by
  rw [← nsmul_one]
  exact NatTrans.app_nsmul ..

lemma app_intCast (n : ℤ) (X : C) : (n : CatCenter C).app X = n • 𝟙 X := by
  rw [← zsmul_one]
  exact NatTrans.app_zsmul ..

lemma pairs_natCast (F : C ⥤ D) [F.Additive] (n : ℕ) : Pairs n n F := by
  intro X
  rw [app_natCast, app_natCast, F.map_nsmul, F.map_id]

lemma pairs_intCast (F : C ⥤ D) [F.Additive] (n : ℤ) : Pairs n n F := by
  intro X
  rw [app_intCast, app_intCast, F.map_zsmul, F.map_id]

/-- Lift to diagrams. -/
def onDiagram : CatCenter C →+* CatCenter (J ⥤ C) where
  toFun z :=
    { app := fun X => Functor.whiskerLeft X z
      naturality _ _ f := NatTrans.ext <| funext fun j => z.naturality (f.app j) }
  map_one' := rfl
  map_zero' := rfl
  map_add' := by intros; rfl
  map_mul' := by intros; rfl

@[simp] lemma onDiagram_app (z : CatCenter C) (X : J ⥤ C) (j : J) :
    (z.onDiagram.app X).app j = z.app (X.obj j) := rfl

lemma Pairs.onDiagram (h : z.Pairs w F) :
    z.onDiagram.Pairs w.onDiagram ((Functor.whiskeringRight J _ _).obj F) :=
  fun _ => NatTrans.ext (funext fun _ => h _)

end

open BSD.P2

section
variable {I T : Type*} [Preorder T]
variable [Abelian C] [Abelian D]

/-- Lift to sheaves. -/
def onSh : CatCenter C →+* CatCenter (Sh I T C) :=
  onDiagram.comp onDiagram

lemma Pairs.onSh (h : z.Pairs w F) :
    z.onSh.Pairs w.onSh (Sh.push (I := I) (T := T) F) :=
  h.onDiagram.onDiagram

@[simp] lemma onSh_app (z : CatCenter C) (X : Sh I T C) (t : T) :
    (z.onSh.app X).app t = z.onDiagram.app (X.obj t) := rfl

variable [Finite I]

lemma onSh_pairs (z : CatCenter C) :
    z.onSh.Pairs z.onDiagram (sectionsFunctor I T C) := by
  intro X
  change Γmap (z.onSh.app X) = z.onDiagram.app (Γ X)
  ext t
  apply Γ_hom_ext
  intro c
  rw [Γmap_app_π, onSh_app, onDiagram_app, onDiagram_app, z.naturality]

@[simp] lemma Γmap_onSh (z : CatCenter C) (X : Sh I T C) :
    Γmap (z.onSh.app X) = z.onDiagram.app (Γ X) :=
  z.onSh_pairs _

end

universe h

section

variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
variable [Preadditive P] [Preadditive Q]

/-- Lift to functor category realization. -/
def onObj : CatCenter P →+* CatCenter (Obj P) where
  toFun := Obj.changeNat
  map_one' := Obj.changeNat_id
  map_mul' _ _ := Obj.changeNat_comp ..
  map_zero' := by
    have h := Obj.changeNat_add (F := 𝟭 P) (G := 𝟭 P) 0 0
    rw [zero_add] at h
    have := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact this
  map_add' := Obj.changeNat_add

lemma pairs_onObj (z : CatCenter P) : z.Pairs z.onObj (reps P) := fun _ => rfl

lemma Pairs.onObj {z : CatCenter P} {w : CatCenter Q} {F : P ⥤ Q} [F.Additive]
    (h : z.Pairs w F) : z.onObj.Pairs w.onObj (Obj.change F) := by
  intro X
  ext τ : 3
  change X.obj.map _ = X.obj.map _
  congr 1
  ext p : 3
  exact congrArg τ.obj.map (h p)

end
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter
