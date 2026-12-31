module

public import OAI.NumberTheory.Langlands.Cube.Geometry
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import OAI.NumberTheory.Langlands.Cube.Sign
import Mathlib.Algebra.Module.BigOperators

/-!
# Cubical diagrams

Use the Pi category (not the preorder category on functions).
`delta` is the signed cube differential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open CategoryTheory Preadditive Limits

variable {n : ℕ} {s t : Vtx n}

def hom (h : s ≤ t) : s ⟶ t := fun j => homOfLE (h j)

lemma le (f : s ⟶ t) : s ≤ t := fun j => (f j).le

lemma uniq (f g : s ⟶ t) : f = g := by
  funext j; exact Subsingleton.elim ..

def faceF (i : Fin (n+1)) (b : Bool) : Vtx n ⥤ Vtx (n+1) where
  obj := face i b
  map f := hom ((face_le ..).mpr ⟨le_rfl, le f⟩)
  map_id _ := uniq ..
  map_comp _ _ := uniq ..

def link (i : Fin (n+1)) : faceF i false ⟶ faceF i true where
  app _ := hom ((face_le ..).mpr ⟨by decide, le_rfl⟩)
  naturality _ _ _ := uniq ..

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  (X : Vtx n ⥤ C)

def delta (s t : Vtx n) : X.obj s ⟶ X.obj t :=
  inc s t fun h => X.map (hom h.le)

theorem delta_zero (h : ¬ Edge s t) : delta X s t = 0 :=
  inc_zero h _

theorem delta_le (h : s ≤ t) : delta X s t = sign s t • X.map (hom h) := by
  by_cases e : Edge s t
  · exact inc_edge e _
  rw [delta_zero _ e, sign_zero e, zero_smul]

theorem naturality_delta {X Y : Vtx n ⥤ C} (f : X ⟶ Y) (s t) :
    delta X s t ≫ f.app t = f.app s ≫ delta Y s t := by
  by_cases e : Edge s t
  · rw [delta_le _ e.le, delta_le _ e.le, zsmul_comp, comp_zsmul, f.naturality]
  rw [delta_zero _ e, delta_zero _ e, comp_zero, zero_comp]

theorem map_delta (F : C ⥤ D) [F.Additive] (s t) :
    F.map (delta X s t) = delta (X ⋙ F) s t := by
  by_cases e : Edge s t
  · rw [delta_le _ e.le, delta_le _ e.le, F.map_zsmul]
    rfl
  rw [delta_zero _ e, delta_zero _ e, F.map_zero]

theorem delta_deg (s t) (h : (codim s : ℤ) ≠ codim t + 1) :
    delta X s t = 0 :=
  delta_zero _ fun e => h (by rw [e.codim, Nat.cast_add, Nat.cast_one])

theorem delta_sq (s t) : ∑ u, delta X s u ≫ delta X u t = 0 := by
  classical
  let k : X.obj s ⟶ X.obj t := if h : s ≤ t then X.map (hom h) else 0
  calc
    _ = (∑ u, sign s u * sign u t) • k := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases e : Edge s u
      · by_cases p : Edge u t
        · rw [delta_le _ e.le, delta_le _ p.le, zsmul_comp, comp_zsmul, ← X.map_comp,
            mul_smul, uniq (hom e.le ≫ hom p.le) (hom (e.le.trans p.le)),
            show k = _ from dite_eq_left (e.le.trans p.le)]
        rw [delta_zero _ p, comp_zero, sign_zero p, mul_zero, zero_smul]
      rw [delta_zero _ e, zero_comp, sign_zero e, zero_mul, zero_smul]
    _ = 0 := by rw [sign_sign, zero_smul]

end OAI.NumberTheory.Langlands.Cube
