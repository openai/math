module

public import OAI.NumberTheory.BSD.AG.Coh.Basic
public import OAI.NumberTheory.BSD.AG.Space.Over

/-!
# Semilinearity over a base
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Sh.Map

variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
  {X Y : Space} {f : Hom Y X} {M : Sh X} {N : Sh Y}

section
variable [Over A X] [Over B Y]

@[implicit_reducible] def HBase (φ : Map f M N) (hf : f.OverMap σ) (n : ℕ) :
    M.H n →ₛₗ[σ] N.H n where
  __ := φ.H n
  map_smul' a x := by
    change φ.H n (a • x) = σ a • φ.H n x
    rw [← h_algebraMap_smul, LinearMap.map_smulₛₗ, hf, h_algebraMap_smul]

@[simp] theorem HBase_apply (φ : Map f M N) (hf : f.OverMap σ) {n} (x : M.H n) :
    φ.HBase hf n x = φ.H n x := rfl

end

def linearHOver [Over A X] [Over A Y] (hf : f.IsOver A) (n : ℕ) :
    Map f M N →ₗ[A] M.H n →ₗ[A] N.H n where
  toFun φ := φ.HOver hf n
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ smul_base_H _ _ _

@[simp] theorem linearHOver_apply [Over A X] [Over A Y] (φ : Map f M N)
    (hf : f.IsOver A) (n : ℕ) : linearHOver hf n φ = φ.HOver hf n := rfl

end OAI.NumberTheory.BSD.AG.Sh.Map
