module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.RefSpec
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.EN.GoodCost.CostHN
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Recovering heights from single-reference minimizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open LMS

namespace GoodCost

open Langlands

variable {X Y : Type} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]
    [CAT0Cone X] [CAT0Cone Y] [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal}

omit [CompleteSpace X] in
private lemma compare (hf : GoodCost f) (hg : GoodCost g) (x : X) (y : Y)
    (h : ∀ t, 0 < t → hf.concave.M t x = hg.concave.M t y) : g y ≤ f x := by
  by_cases hx : f x = ⊤
  · rw [hx]; exact le_top
  have hx' := hf.mem_concave_dom.mpr hx
  obtain ⟨hy, hy'⟩ := hg.concave.recover (x := y) (fun t ht =>
    (hf.concave.le_M_self ht hx').trans_eq (h t ht))
  rw [hf.eq_concave hx', hg.eq_concave hy, EReal.coe_le_coe_iff]
  exact neg_le_neg hy'


lemma eq_of_map_hn (hf : GoodCost f) (hg : GoodCost g) (p : X → Y)
    (hd : Isometry p) (hz : p 0 = 0)
    (hm : ∀ x, p (hn (fun z => f z - ↑(pairing z x))) =
      hn (fun z => g z - ↑(pairing z (p x)))) (x : X) :
    g (p x) = f x := by
  have h (t) (ht : 0 < t) : hf.concave.M t x = hg.concave.M t (p x) := by
    have hp : p (hf.concave.prox t x) = hg.concave.prox t (p x) := by
      rw [hf.prox_eq ht, hg.prox_eq ht, hd.dilate hz, hm, hd.dilate hz]
    rw [hf.M_eq ht, hg.M_eq ht, ← hp, ← hz, hd.dist_eq, hd.dist_eq]
  exact le_antisymm (compare hf hg _ _ h) (compare hg hf _ _ fun t ht => (h t ht).symm)

end GoodCost

lemma World.height_of_map_min {K : LabelKit} {V : Type} (W : World K V) [WorldLaw W]
    {C : Ac.{0}} [Tensor C] [Rows C] {n : V → ℝ}
    (S : Stage C n) [JTheory.{0}] [HaveHeight.{0,0}]
    {A : Lab K} {B : Row C} (p : State W.gen A → S.G B)
    (hd : Isometry p) (hz : p 0 = 0)
    (hm : ∀ y, p (W.minimizer (.oneGen V) (fun _ => y)) =
      S.minimizer (.oneGen V) (fun _ => p y)) (x) :
    S.ht.h (p x) = W.height x := by
  refine (W.goodHeight A).goodCost.eq_of_map_hn (S.goodHeight B).goodCost p hd hz ?_ _
  intro y
  have e₁ : W.cost (.oneGen V) (fun _ => y) = fun z => W.height z - ↑(pairing z y) :=
    (augCost_oneGen _ (W.sunFamily A) y).trans (funext fun z => by rw [W.sunFamily_gen_J])
  have e₂ : S.cost (.oneGen V) (fun _ => p y) = fun z => S.ht.h z - ↑(pairing z (p y)) :=
    (augCost_oneGen _ (S.sunFamily B) (p y)).trans
      (funext fun z => by rw [← S.J_gen]; rfl)
  rw [← e₁, ← e₂]
  exact hm y

end OAI.NumberTheory.Langlands.EN
