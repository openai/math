module

public import OAI.NumberTheory.Langlands.AG.Functor
public import OAI.NumberTheory.Langlands.AG.MiniEtale

/-!
# Pull of étale cycles along MiniEtale
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace MiniEtale

open ECy

variable {k : Type} [Field k] {X Y Z U : Space k} [BM (Space k)] [ChartChow k]
variable {n : ℤ} {f : Y ⟶ X}

/- Same proofs as ECy for étale maps. -/

lemma pull_graph (hf : MiniEtale f) (x : ECy X n) : PullGraph f x (pull f x) := by
  refine byGraph_spec (PullGraph f) ?_ ?_ ?_ x
  · intro z
    obtain ⟨y, hy⟩ := exists_eval (fun v _ => eval (v ≫ f) z) (fun _ _ _ => eval_grade ..)
      (fun _ _ _ _ hu hv a e => compat (hf hu) (hf hv) a (by rw [← Category.assoc, e]) z)
    refine ⟨y, hy, fun y' (h : PullGraph ..) => ?_⟩
    exact ext fun V v hv => by rw [h v hv, hy v hv]
  · intro _ _ _ _ h h' _ v hv
    rw [map_add, map_add, h v hv, h' v hv]
  · intro _ _ h _ _ v hv
    rw [map_smul, map_smul, h v hv]

lemma eval_pull (hf : MiniEtale f) {u : U ⟶ Y} (hu : PQPChart u) (z : ECy X n) :
    eval u (pull f z) = eval (u ≫ f) z :=
  pull_graph hf z u hu

lemma pull_comp {g : Z ⟶ Y} (hg : MiniEtale g) (hf : MiniEtale f) (z : ECy X n) :
    pull (g ≫ f) z = pull g (pull f z) := by
  refine ext fun _ u hu => ?_
  rw [(hg.comp hf).eval_pull hu, hg.eval_pull hu, hf.eval_pull (hg hu), Category.assoc]

variable [ChartedAPI k] [Biv (Space k)] [ChartChowAPI k]

lemma pull_push {g : Z ⟶ X} {a : U ⟶ Y} {b : U ⟶ Z}
    (hf : MiniEtale f) (hb : MiniEtale b) (hg : PQPProper g)
    (s : IsPullback a b f g) (z : ECy Z n) :
    pull f (ECy.push g z) = ECy.push a (pull b z) := by
  refine ext fun _ u hu => ?_
  have ha := hg.base s.flip
  have t := pb.isPullback a u
  rw [hf.eval_pull hu, eval_push hg (hf hu) (t.paste_horiz s.flip), eval_push ha hu t,
    hb.eval_pull (hu.base ha.rep t)]

end MiniEtale
end OAI.NumberTheory.Langlands.AG
