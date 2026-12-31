module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Positivity of local degrees over affine space on effective cycles
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] [ChartChow k]

class AffPosAPI : Prop where
  degree {X : Space k} (hx : PerfectQP X)
    {ι : Type} [Finite ι] {n : ℤ} (hn : ↑(Nat.card ι) = n) (hd : DimLE X n)
    {f : X ⟶ AffSpace (pt k) ι} {x : pt k ⟶ X} (hi : IsolatedAt f x)
    {z : ECy X n} (hz : z.Effective) :
    0 ≤ localDegree f x (ECy.eval (𝟙 X) z) (fundamental _) ∧
      (0 < localDegree f x (ECy.eval (𝟙 X) z) (fundamental _) ↔
        ∃ p, HasDim p n ∧ bpt x ∈ closure {p} ∧ ECy.coeff p z ≠ 0)

variable {k} [AffPosAPI k] {X : Space k} {ι : Type} [Finite ι] {n : ℤ}
  {f : X ⟶ AffSpace (pt k) ι} {x : pt k ⟶ X} {z : ECy X n}

lemma ECy.localDegree_nonneg (hx : PerfectQP X)
    (hn : ↑(Nat.card ι) = n) (hd : DimLE X n)
    (hi : IsolatedAt f x) (hz : z.Effective) :
    0 ≤ localDegree f x (eval (𝟙 X) z) (fundamental _) :=
  (AffPosAPI.degree hx hn hd hi hz).1

lemma ECy.localDegree_pos [ChartDimAPI k] [ECyAPI k] [IrreducibleSpace X.Pt]
    (hx : PerfectQP X) (hn : ↑(Nat.card ι) = n) (hd : DimLE X n)
    (hi : IsolatedAt f x) (hz : z.Effective) (hne : z ≠ 0) :
    0 < localDegree f x (eval (𝟙 X) z) (fundamental _) := by
  rw [(AffPosAPI.degree hx hn hd hi hz).2]
  by_contra! h
  have := hx.charted.quasiSober
  have hgen (y : X.Pt) : genericPoint X.Pt ≤ y := by
    rw [pt_le_iff, genericPoint_closure]
    exact Set.mem_univ _
  refine hne (ext_coeff hx.charted hd fun p hp => ?_)
  rw [map_zero]
  apply h p hp
  exact pt_le_iff.mp (le_trans (Cup.top_min hd hp (hgen p)) (hgen _))

end OAI.NumberTheory.Langlands.AG
