module

public import OAI.NumberTheory.Langlands.AG.Strong
public import OAI.NumberTheory.Langlands.AG.Op.Rebase
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Pullback

/-!
# A strong map detects ops when support testpoints lift
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

variable {X Y Z T U : Space k}
variable [BM (Space k)] [Biv (Space k)]
variable [BMLaws (Space k)] [ChowModelAPI k]

def Liftable (f : Y ⟶ X) (u : T ⟶ X) :=
  ∀ (D : Space k) [QP D] (i : D.perfection p ⟶ T),
    ∃ j, j ≫ f = i ≫ u

variable {f : Y ⟶ X} {β : Op f} {d : ℤ}

lemma strong_test (h : β.Strong d) [Good T]
    {u : T ⟶ X} (l : Liftable p f u)
    {a : U ⟶ Y} {b : U ⟶ T} (s : IsPullback a b f u)
    {x : CH T} (hz : β.act s x = 0) : x = 0 := by
  obtain ⟨D, _, i, hi⟩ := good_model p T
  obtain ⟨j, e⟩ := l D i
  let t := pb.isPullback b i
  let q := t.paste_horiz s
  have : Good U := h.rep s
  have := h.rep q
  have r := bequiv_of_model hi
  obtain ⟨y, rfl⟩ := (r.bijective (.id_horiz i)).2 x
  rw [β.natural q s r.proper rfl rfl t.w] at hz
  have g := (r.bijective t.flip).1 (hz.trans (map_zero _).symm)
  let c := q.lift j (𝟙 _) (e.trans (Category.id_comp _).symm)
  obtain ⟨δ, _, sc⟩ := h.section_split q (k := c) (q.lift_snd ..)
  have z := congrArg (fun m => m.eval y) sc
  rw [Op.thenAs_eval _ _ _ (.of_good _), Op.base_eval, g, map_zero, Op.unit_eval] at z
  rw [← z, map_zero]

lemma base_detect (h : β.Strong d)
    {g : Z ⟶ X} (hg : BRep g) (l : Liftable p f g)
    {a : T ⟶ Z} {b : T ⟶ Y} (s : IsPullback a b g f)
    (α : Op g) (hz : α.base s = 0) : α = 0 := by
  apply Op.ext
  intro R S _ u v q t x
  rw [Op.zero_act, LinearMap.zero_apply]
  let r := pb.isPullback f u
  let c := pb.isPullback q (pb.snd f u)
  have := hg t
  have := h.rep r
  refine strong_test p h ?_ (c.flip.paste_horiz r) ?_
  · intro D _ i
    rw [← t.w, ← Category.assoc]
    exact l D _
  · rw [← α.comm β h.rep t r c]
    apply_fun Op.rebase (c.paste_horiz t) s r.w at hz
    rw [Op.rebase_base, map_zero] at hz
    rw [← Op.base_eval, hz, Op.eval, Op.zero_act, LinearMap.zero_apply]

end Orbit
end OAI.NumberTheory.Langlands.AG
