module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Extracting invariant sections by moving frames: criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

/-- A moving frame on a set of objects. -/
structure Moving (G : GD X) (U : Set X.Pt) where
  m : (X.onSet U).space ⟶ G.arr
  src {A} (x : (X.onSet U).space A) : G.src.app (m.app x) = x.val
  covariant {A} (x y : (X.onSet U).space A) {a} (h : G.Edge a x.val y.val) :
    G.comp a (m.app y) (by rw [h.tgt, src]) = m.app x

/-- At each ground-field point, a moving frame on an invariant principal open
containing it. No normalization at the given point needed! -/
def Extracts (G : GD X) : Prop :=
  ∀ x : X (baseAlg k), ∃ U, point x ⊥ ∈ U ∧ (0 : EPic G).Cut U ∧ Nonempty (G.Moving U)

/-- Data to transfer richness through an adapted-frame cover `f`, equipped with
a second action transitive on ground-field fibers. -/
structure FrameCover (G : GD X) (f : Y ⟶ X) (Γ : Type) [Group Γ] where
  charted : Charted Y
  cover : FpqcSurj f
  action : G.Action f
  extracts : action.gd.Extracts
  -- right action
  right : Γ → (Y ⟶ Y)
  one : right 1 = 𝟙 Y
  mul (g h : Γ) : right (g * h) = right g ≫ right h
  equivariant (g : Γ) : action.Equivariant action (refl G) (right g)
  transitive (x y : Y (baseAlg k)) : f.app x = f.app y → ∃ g, (right g).app x = y
  family : ∃ (T : Space k) (_ : IsAffine T) (a : Y ×ₛ T ⟶ Y),
    a ≫ f = prod.fst ≫ f ∧
    ∀ g, ∃ t : T (baseAlg k), ∀ (A : CommAlgCat.{0} k) (y : Y A),
      (right g).app y = a.app (y, T.map (fromBase A) t)

/-- Finite index normal subgroup of p-power torsion. -/
def VirtuallyP (p : ℕ) (Γ : Type) [Group Γ] : Prop :=
  ∃ N : Subgroup Γ, N.Normal ∧ Finite (Γ ⧸ N) ∧ ∀ g ∈ N, ∃ n : ℕ, g^(p^n) = 1

class ExtractionAPI (k : Type) [Field k] : Prop where
  rich (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {X Y : Space k} {G : GD X} (hb : G.TileBase)
    {f : Y ⟶ X} {Γ : Type} [Group Γ]
    (P : G.FrameCover f Γ) (hv : VirtuallyP p Γ) : G.Rich

end OAI.NumberTheory.Langlands.AG.GD
