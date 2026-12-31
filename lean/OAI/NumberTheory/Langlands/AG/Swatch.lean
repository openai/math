module

public import OAI.NumberTheory.Langlands.AG.ColoringBasic
public import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Colors on an affine fiber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory
variable {k : Type} [CommRing k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

namespace Coloring

/-- An affine pullback to a test point. -/
structure Swatch (f : Z ⟶ X) (x : X A) where
  R : CommAlgCat.{0} k
  i : A ⟶ R
  tip : Z R
  sq : IsPullback (ofPoint tip) (Spec.map i) f (ofPoint x)


namespace Swatch

open Langlands

lemma exists_affine (hf : Affine f) (x : X A) : Nonempty (Swatch f x) := by
  obtain ⟨R, i, b, h⟩ := hf.exists_sq (ofPoint x)
  exact ⟨⟨R, i, b.app (𝟙 R), by simpa using h⟩⟩

variable {x : X A} (s : Swatch f x)

lemma over : X.map s.i x = f.app s.tip := by
  simpa using (s.sq.w_app (𝟙 s.R)).symm

section

variable (φ : A ⟶ B) (z : Z B) (h : X.map φ x = f.app z)
include h

def coord : s.R ⟶ B :=
  (s.sq.exists_app z φ h.symm).choose

lemma map_coord : Z.map (s.coord φ z h) s.tip = z :=
  (s.sq.exists_app z φ h.symm).choose_spec.1

lemma i_coord : s.i ≫ s.coord φ z h = φ :=
  (s.sq.exists_app z φ h.symm).choose_spec.2

lemma coord_eq (g : s.R ⟶ B) (e : s.i ≫ g = φ) (u : Z.map g s.tip = z) :
    s.coord φ z h = g :=
  s.sq.app_ext ((s.map_coord ..).trans u.symm) ((s.i_coord ..).trans e.symm)

lemma coord_comp (ψ : B ⟶ C) (h') :
    s.coord (φ ≫ ψ) (Z.map ψ z) h' = s.coord φ z h ≫ ψ := by
  apply s.coord_eq
  · rw [← Category.assoc, i_coord]
  · rw [Z.map_comp, map_coord]

end


lemma coord_tip : s.coord s.i s.tip s.over = 𝟙 s.R :=
  s.coord_eq _ _ _ _ (Category.comp_id _) (Z.map_id _)

abbrev Dabs (α : Type) := LocallyConstant (PrimeSpectrum s.R) α

def paint (d : s.Dabs α) : Coloring f α A where
  base := x
  color φ z h p := d (primeMap (s.coord φ z h) p)
  lc _ _ _ := d.2.comp_continuous (continuous_primeMap _)
  naturality φ ψ z h p := by
    rw [s.coord_comp φ z h, primeMap_comp]

def dabs (c : Coloring f α A) (e : c.base = x) : s.Dabs α :=
  ⟨c.color s.i s.tip (by rw [e]; exact s.over), c.lc _ _ _⟩

lemma dabs_paint (d : s.Dabs α) : s.dabs (s.paint d) rfl = d := by
  ext p
  change d (primeMap (s.coord s.i s.tip s.over) p) = _
  rw [coord_tip, primeMap_id]

lemma paint_dabs (c : Coloring f α A) (e : c.base = x) :
    s.paint (s.dabs c e) = c := by
  subst x
  refine Coloring.ext rfl (fun _ φ z _ h p => ?_)
  change c.color s.i s.tip s.over (primeMap (s.coord φ z h) p) = _
  rw [c.naturality]
  exact congrFun (Coloring.congr rfl (s.i_coord φ z h) (s.map_coord ..)) p

end Swatch
end Coloring

lemma Affine.isColorable (hf : Affine f) : Colorable f := by
  intro α A
  let s (x : X A) := (Coloring.Swatch.exists_affine hf x).some
  let g (z : Σ x : X A, (s x).Dabs α) := (s z.1).paint z.2
  exact small_of_surjective (f := g) (fun c =>
    ⟨⟨c.base, (s _).dabs c rfl⟩, (s _).paint_dabs c rfl⟩)

end OAI.NumberTheory.Langlands.AG
