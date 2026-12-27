module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Matrix inverse closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open CategoryTheory

variable {R R' : Type*} [Ring R] [Ring R']

/-- Closed under inverting arrows of finite projectives, stated for rectangular matrices. -/
def MatrixClosed (S : Subring R) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (f : Matrix I J R) (g : Matrix J I R),
    f*g*f = f → g*f*g = g → (∀ i j, f i j ∈ S) →
    (∀ i j, (f*g) i j ∈ S) → (∀ i j, (g*f) i j ∈ S) → ∀ i j, g i j ∈ S

namespace MatrixClosed

variable {S : Subring R}

lemma top : MatrixClosed (⊤ : Subring R) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

lemma iInf {ι : Sort*} {s : ι → Subring R} (h : ∀ i, MatrixClosed (s i)) :
    MatrixClosed (⨅ i, s i) := by
  intro I J _ _ f g fgf gfg hf hfg hgf i j
  rw [Subring.mem_iInf]
  intro k
  exact h k _ _ f g fgf gfg
    (fun i j => Subring.mem_iInf.mp (hf i j) k)
    (fun i j => Subring.mem_iInf.mp (hfg i j) k)
    (fun i j => Subring.mem_iInf.mp (hgf i j) k) i j

lemma inf {T : Subring R} (h : MatrixClosed S) (h' : MatrixClosed T) :
    MatrixClosed (S ⊓ T) := by
  rw [inf_eq_iInf]
  apply iInf
  rintro (_ | _)
  exact h'
  exact h

lemma comap (h : MatrixClosed S) (φ : R' →+* R) : MatrixClosed (S.comap φ) := by
  intro I J _ _ f g fgf gfg hf hfg hgf i j
  apply h _ _ (f.map φ) (g.map φ)
  · rw [← Matrix.map_mul, ← Matrix.map_mul, fgf]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, gfg]
  · exact hf
  · rw [← Matrix.map_mul]; exact hfg
  · rw [← Matrix.map_mul]; exact hgf

lemma inv_over (h : MatrixClosed S) {X Y : Raw R} (hX : X.over S) (hY : Y.over S)
    (f : X ⟶ Y) [IsIso f] (hf : f.over S) : Proj.Hom.over (inv f) S := by
  apply h _ _ f.matrix
  · exact congrArg Proj.Hom.matrix (show f ≫ inv f ≫ f = f by simp)
  · exact congrArg Proj.Hom.matrix (show inv f ≫ f ≫ inv f = inv f by simp)
  · exact hf
  · change Proj.Hom.over (inv f ≫ f) S
    rw [IsIso.inv_hom_id]
    exact hY
  · change Proj.Hom.over (f ≫ inv f) S
    rw [IsIso.hom_inv_id]
    exact hX

lemma reflects (h : MatrixClosed S) : (RawOver.forget S).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.raw := hf
    exact inferInstanceAs (IsIso (RawOver.liftIso (asIso f.raw) f.raw_over
      (h.inv_over X.raw_over Y.raw_over f.raw f.raw_over)).hom)

end MatrixClosed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
