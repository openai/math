module

public import OAI.NumberTheory.Langlands.DG.QuiverHom
public import OAI.NumberTheory.Langlands.DG.Cochain

/-!
# Cochains on quiver shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph

open Shape

variable (Q : Graph) {D : DGCat} {f g : Q.Obj → D.Obj}

/-- Specify a degree-`n` cochain by its components at points and edge generators. -/
theorem exists_co (n : ℤ)
    (a : ∀ i, D.hom (f i) (g i)) (b : ∀ {i j}, Q.edge i j → D.hom (f i) (g j))
    (ha : ∀ i, Deg n (a i)) (hb : ∀ {i j} (e : Q.edge i j), Deg (n - 1) (b e)) :
    ∃ x : Q.shape.Co D f g, Deg n x ∧
      (∀ i, val x (Q.shape.point i) = a i) ∧ (∀ {i j} (e : Q.edge i j), val x (Q.gen e) = b e) := by
  have h := Q.family_ofDeg (G := fun i j => D.hom (f i) (g j)) ha hb
  refine ⟨mkCo (Q.family (V := fun i j => D.hom (f i) (g j)) a b) n h, ?_, ?_, ?_⟩
  · refine deg_co.mpr (fun {_ _} => ?_)
    rw [val_mkCo]
    apply h
  · intro i
    rw [val_mkCo, family_pt]
  · intro i j e
    rw [val_mkCo, family_gen]

theorem co_ext {x y : Q.shape.Co D f g}
    (hp : ∀ i, val x (Q.shape.point i) = val y (Q.shape.point i))
    (hg : ∀ {i j} (e : Q.edge i j), val x (Q.gen e) = val y (Q.gen e)) :
    x = y :=
  ext_co (fun {_ _} => Q.family_agree (V := fun i j => D.hom (f i) (g j)) (val x) (val y) hp hg)

end OAI.NumberTheory.Langlands.DG.Graph
