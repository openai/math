module

public import OAI.NumberTheory.Langlands.BlochKato.LogWorks
public import OAI.NumberTheory.Langlands.BlochKato.Assay
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Assay slopes and readings across passive splits

Removing a Lipschitz ordinary contribution leaves an augmentation which
splits with the references. Use this to propagate slope from one point of
the chart to another; the change of value also comes just from the ordinary
contribution and a small term controlled by free slopes.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

namespace Family.Works

variable {K : LabelKit} {X : Geo K} {A Y Z : Lab K}
  {f : Family X} {T : Test X}

lemma first {U : Test X} (h : f.Works (T.append U)) (hu : U.Law) : f.Works T := by
  have he {A} (z : T.Refs A) :
      (T.append U).value (T.concat U z 0) = T.value z :=
    funext fun _ => by rw [Test.concat_value, hu.value_nil, add_zero]
  refine ⟨h.law, h.adds,
    ⟨fun i => h.testLaw.law (.inl i), fun i => h.testLaw.nonneg (.inl i)⟩,
    fun i => h.testAdds (.inl i), ?_, ?_⟩
  · intro A z; rw [← he]; exact h.admits _
  · intro A B z w
    have hp := h.projects (T.concat U z 0) (T.concat U w 0)
    have e : (T.append U).tens (T.concat U z 0) (T.concat U w 0) =
        T.concat U (T.tens z w) 0 := by
      funext i
      cases i with
      | inl => rfl
      | inr => exact zero_tens_zero ..
    rw [e, Family.aug, he] at hp
    exact hp


/-- One-axis split propagation with an ordinary Lipschitz remainder. -/
lemma transport (h : f.Works T) (e : Gate (Y.prod Z) A) (u : T.Refs Y)
    {g : Concave (State X A)} {r : State X A → ℝ} {a b c : ℝ}
    (dom : g.dom = (f A).dom)
    (val : ∀ x, g x = f.aug T (T.push e (T.tens u 0)) x + r x)
    (hc : 0 ≤ c) (lip : ∀ x x', |r x - r x'| ≤ c * dist x x')
    {y : State X Y} {z z' : State X Z}
    (s : g.SlopeLe (push e (y ⊗ₑ z)) a) (s' : (f Z).SlopeLe z' b) :
    (f Y).Regular y ∧ g.SlopeLe (push e (y ⊗ₑ z')) (a+c+b+c) ∧
      g (push e (y ⊗ₑ z')) - g (push e (y ⊗ₑ z)) =
        f Z z' - f Z z + (r (push e (y ⊗ₑ z')) - r (push e (y ⊗ₑ z))) := by
  let F := f.aug T (T.push e (T.tens u 0))
  have bare : F.SlopeLe (push e (y ⊗ₑ z)) (a+c) := by
    refine ⟨dom ▸ s.mem, add_nonneg s.nonneg hc, fun x hx => ?_⟩
    have le := s.le (y := x) (dom.symm ▸ hx)
    rw [val x, val (push ..)] at le
    linear_combination le + (le_abs_self _).trans (lip (push e (y ⊗ₑ z)) x)

  have sy : (f.aug T u).SlopeLe y (a+c) := by
    refine Concave.slopeLe_iff.mpr fun t ht => ?_
    refine le_trans ?_ (bare.speed_le ht)
    rw [h.prox_push ht, dist_push, h.prox_tens ht]
    exact div_le_div_of_nonneg_right (dist_left_le_dist_tens ..) ht.le
  have cross : F.SlopeLe (push e (y ⊗ₑ z')) (a+c+b) := by
    refine Concave.slopeLe_iff.mpr fun t ht => ?_
    rw [h.prox_push ht, dist_push, h.prox_tens ht, h.aug_nil]
    refine le_trans (div_le_div_of_nonneg_right (dist_tens_le ..) ht.le) ?_
    rw [add_div]; exact add_le_add (sy.speed_le ht) (s'.speed_le ht)
  refine ⟨?_, ⟨dom.symm ▸ cross.mem, add_nonneg cross.nonneg hc, ?_⟩, ?_⟩
  · refine ⟨_, sy.mem, add_nonneg sy.nonneg (h.testLaw.error_nonneg u 0), fun x hx => ?_⟩
    have le := sy.le (y := x) hx
    rw [h.aug_apply, h.aug_apply] at le
    linear_combination le + (le_abs_self _).trans (h.testLaw.lip_value u y x)
  · intro x hx
    rw [val x, val (push ..)]
    linear_combination cross.le (y := x) (dom ▸ hx) + (abs_le.mp (lip (push e (y ⊗ₑ z')) x)).1
  · have hy := (h.law.push_mem ..).mp bare.mem
    have hy' := (h.law.push_mem ..).mp cross.mem
    obtain ⟨hy₁, hz⟩ := (h.adds.dom ..).mp hy
    rw [val, val (push e (y ⊗ₑ z)), h.aug_push _ _ hy', h.aug_push _ _ hy,
      h.aug_tens _ _ hy₁ s'.mem, h.aug_tens _ _ hy₁ hz, h.aug_nil]; ring

end Family.Works

namespace Engine

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit} {P : Plan E.remote A}

lemma Works.remote_only (h : E.Works) (j) :
    (E.free.side j).Works (E.remote.test j) := by
  have hs : B.Slots (0 : Empty → B.D) := ⟨fun i => i.elim, fun {i} => i.elim⟩
  exact (h.works j hs).first (h.test j hs)

lemma CoreLaw.side_val (h : E.CoreLaw) (hp : P.Valid) (j) (x) :
    (E.obj P).side j x = (E.free A).side j x + E.extra P j x := by
  obtain ⟨L,hl⟩ := hp.exists_log
  rw [h.objective L hl, (h.log_admits L hl j).aug_apply (h.log_test L hl j),
    h.extra L hl]; rfl

lemma obj_side_dom (P : Plan E.remote A) (j) :
    ((E.obj P).side j).dom = ((E.free A).side j).dom := by cases j <;> rfl

open Assay

lemma Works.passive_chart (h : E.Works) (hp : P.Valid) {V : Type} (c : Chart E.X A V)
    (rig : ∃ u, P.rig = E.remote.push c.e (E.remote.tens u 0))
    (j : Bool) {a b C : ℝ} (hC : 0 ≤ C)
    (lip : ∀ x y, |E.ordinary P j x - E.ordinary P j y| ≤ C * dist x y)
    {x y : V} (s : ((E.obj P).side j).SlopeLe (c.pt x) a)
    (s' : ((E.free _).side j).SlopeLe (c.z y) b) :
    ((E.free _).side j).Regular c.y ∧
      ((E.obj P).side j).SlopeLe (c.pt y) (a+C+b+C) ∧
      (E.obj P).side j (c.pt y) - (E.obj P).side j (c.pt x) =
        ((E.free _).side j (c.z y) - (E.free _).side j (c.z x)) +
        (E.ordinary P j (c.pt y) - E.ordinary P j (c.pt x)) := by
  obtain ⟨u, hu⟩ := rig
  refine (h.remote_only j).transport c.e (u j) (obj_side_dom P j) ?_ hC lip s s'
  intro x
  rw [h.side_val hp, extra, hu, ← add_assoc, (h.remote_only j).aug_apply]; rfl

end Engine
end OAI.NumberTheory.Langlands.BlochKato
