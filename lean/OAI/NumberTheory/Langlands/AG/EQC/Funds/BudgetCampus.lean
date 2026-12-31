module

public import OAI.NumberTheory.Langlands.AG.EQC.BudgetStep
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation

/-! # Local budget use at arbitrary points of charted spaces -/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC
open _root_.CategoryTheory Space EPicR

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [ChartedAPI k] [ProperDescent k] [BudgetGraphAPI k p]
variable {X : Space k} {G : GD X} {M N : EQC G} {L : ELine G} {a b : EPicR G}
variable {K : Type} [Field K] [Algebra k K] [PerfectRing K p] {x : X (CommAlgCat.of k K)}

public lemma Funds.slope'
    {δ : ℝ} (h : M.Funds p a δ) (h' : N.Funds p b δ)
    (hy : Charted X) (ha : Charted G.arr) (hδ : 0 ≤ δ)
    (m : M ⟶ N.tensor L.sheaf) (hm : m.hom.appL x ≠ 0) :
    a + b + δ • cls L ∈ G.weakAt (point x ⊥) := by
  let S := G.hull {point x ⊥}
  have c := G.isClosed_hull {point x ⊥}
  have s := G.stable_hull {point x ⊥}
  have b := GD.tileBase hy ha
  let F := G.redMap S
  let y : (X.red S).space (CommAlgCat.of k K) := ⟨x, (mem_red_iff x).mpr fun q => by
    rw [Subsingleton.elim q ⊥]; exact G.mem_hull_singleton _⟩
  have e : ptMap (X.red S).ι (point y ⊥) = point x ⊥ := rfl
  rw [← e, ← GD.weakAt_red_iff s c, map_add,map_add,map_smul,pull_cls]
  have ho := hy.red c.isLocallyClosed
  refine (h.pull F).slopePresent (x:=y) (h'.pull F)
    ho.perfectPresentation (b.base (b.cart_red s c.isLocallyClosed).sq ho)
    hδ ((EQC.pull F).map m) ?_ hm
  obtain ⟨u,eu,hu⟩ := b.hull_point (point x ⊥)
  rwa [injective_ptMap _ (e.trans eu.symm)]

end OAI.NumberTheory.Langlands.AG.EQC
