module

public import OAI.NumberTheory.Langlands.AG.Op.Post

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice

/-! # Normalization at an open slice in a perfected chart -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    {X Y U V T : Space k} {f : X ⟶ Y}
    {a : U ⟶ X} {b : V ⟶ Y} {j : U ⟶ V}
    {x : X ⟶ T} {y : Y ⟶ T} {v : V ⟶ T} {d : ℕ}
    [Zariski U] [Zariski V] [PerfectLocal p U] [PerfectLocal p V]

lemma OpenImm.normalize (h : OpenImm f) (ha : PerfectEquiv p a) (hb : PerfectEquiv p b)
    (e : a ≫ f = j ≫ b)
    (hy : BFlat y d) (hx : f ≫ y = x) (hv : b ≫ y = v)
    (pr : BProper b)
    {θ : Op v} (norm : θ.post b hv = flatOp y)
    (eq : a ≫ x = j ≫ v) :
    OpenImm j ∧ (θ.thenAs (flatOp j) rfl).post a eq = flatOp x := by
  have s := h.perfect_pb ha hb e
  refine ⟨h.base s, ?_⟩
  have t := Op.post_thenAs θ (flatOp f) pr hy.rep h.bsmooth.rep s hv hx rfl eq
  rw [norm, flatOp_thenAs hy h.bsmooth.flat hx, flatOp_base h.bsmooth.flat] at t
  exact t.symm

end OAI.NumberTheory.Langlands.AG
