import OAI.CategoryTheory.DG.MarkedDG
import OAI.Geometry.Skein.SpatialAlgebra.Operations

/-!
DG enhancements vary contravariantly under pullback of prism colors.
-/

/-! ## DG enhancements on spatial colours, with pullback action -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

/-- Enhanced categories indexed by spatial colours, with action by prism pulls. -/
structure EnhancedFamily (T : Decorations U) where
  dg {P : Topology.Prism} (c : Color T P) : CategoryTheory.BigradedDG.Morita.IndexedCategory (ObjectFamily c)
  pull {P Q : Topology.Prism} (c : Color T P) (r : Q ⟶ P) :
    (dg c).indexed ⟶ (dg (c.pull r)).indexed
  pull_obj {P Q : Topology.Prism} (c : Color T P) (r : Q ⟶ P) (x : ObjectFamily c) :
    (pull c r).obj x = x.pull r
  pull_id {P : Topology.Prism} (c : Color T P) : pull c (𝟙 P) = 𝟙 _
  pull_comp {P Q R : Topology.Prism} (c : Color T P) (r : Q ⟶ P) (s : R ⟶ Q) :
    pull c (s ≫ r) = pull c r ≫ pull (c.pull r) s

namespace EnhancedFamily

abbrev cat (A : EnhancedFamily T) (c : Color T P) : MarkedDG := (A.dg c).indexed

attribute [reassoc] pull_id pull_comp

variable {A B D : EnhancedFamily T}

structure Hom (A B : EnhancedFamily T) where
  app {P : Topology.Prism} (c : Color T P) : A.cat c ⟶ B.cat c
  obj {P : Topology.Prism} (c : Color T P) (x : ObjectFamily c) : (app c).obj x = x
  natural {P Q : Topology.Prism} (c : Color T P) (r : Q ⟶ P) :
    A.pull c r ≫ app (c.pull r) = app c ≫ B.pull c r

attribute [reassoc] Hom.natural

lemma Hom.ext {f g : Hom A B}
    (e : ∀ {P : Topology.Prism} (c : Color T P), f.app c = g.app c) : f = g := by
  cases f; cases g
  congr
  funext P c
  exact e c

instance : Category (EnhancedFamily T) where
  Hom := Hom
  id A :=
    { app := fun _ => 𝟙 _
      obj := fun _ _ => rfl
      natural := fun _ _ => by simp }
  comp f g :=
    { app := fun c => f.app c ≫ g.app c
      obj := fun _ _ => by simp [f.obj, g.obj]
      natural := fun _ _ => by rw [f.natural_assoc, g.natural, assoc] }
  id_comp _ := Hom.ext (fun _ => id_comp _)
  comp_id _ := Hom.ext (fun _ => comp_id _)
  assoc _ _ _ := Hom.ext (fun _ => assoc ..)

@[scoped simp] lemma id_app (A : EnhancedFamily T) (c : Color T P) :
    (𝟙 A : A ⟶ A).app c = 𝟙 _ := rfl

@[scoped simp] lemma comp_app (f : A ⟶ B) (g : B ⟶ D) (c : Color T P) :
    (f ≫ g).app c = f.app c ≫ g.app c := rfl

def fiberFunctor (c : Color T P) : EnhancedFamily T ⥤ MarkedDG where
  obj A := A.cat c
  map f := f.app c

instance (f : A ⟶ B) [IsIso f] (c : Color T P) : IsIso (f.app c) :=
  inferInstanceAs (IsIso ((fiberFunctor c).map f))

lemma Hom.isIso (f : A ⟶ B)
    (e : ∀ {P : Topology.Prism} (c : Color T P), IsIso (f.app c)) : IsIso f := by
  refine ⟨⟨{ app := fun c => inv (f.app c)
             obj := fun c x => ?_
             natural := fun c r => ?_ }, ?_, ?_⟩⟩
  · calc
      _ = (f.app c).obj ((inv (f.app c)).obj x) := (f.obj c _).symm
      _ = x := congrArg (fun g => g.obj x) (IsIso.inv_hom_id (f.app c))
  · rw [← cancel_epi (f.app c), IsIso.hom_inv_id_assoc,
      ← f.natural_assoc, IsIso.hom_inv_id, comp_id]
  · exact Hom.ext (fun _ => IsIso.hom_inv_id _)
  · exact Hom.ext (fun _ => IsIso.inv_hom_id _)

end EnhancedFamily

end

end OAI.Geometry.Skein.SpatialAlgebra
