module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Score

/-!
# Critical coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open scoped Classical

variable {G : Mesh} {m : ℤ} (b : Beat m)

structure Sheet {A B : Cord G} (cap : FMap A B) where
  e : FSec B
  L : b.X → FMap B A
  c : b.X → ∀ v, A v →ₗ[ℚ] ℚ
  hom x : (B.twist (b.wt x)).Hom A (L x)
  total v p : p = ∑ x, c x v p • L x v (e v)
  dual v x y : c x v (L y v (e v)) = if x = y then 1 else 0
  leading v {x y z} : b.wt x ≤ b.wt y + b.wt z →
    c x v (L y v (cap v (L z v (e v)))) = b.q x y z

variable {b} {A B : Cord G} {cap : FMap A B}

abbrev Sheet.V (S : Sheet b cap) (v x) := S.L x v (S.e v)

def Sheet.Steps (S : Sheet b cap) (v : G.V)
    (f : Module.End ℚ (A v)) (g : Module.End ℚ (B v)) : Prop :=
  ∀ x z, f (S.L x v z) = S.L x v (g z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
