module

public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.EN.Joint
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
import OAI.NumberTheory.Langlands.EN.World.CostGrade
import OAI.NumberTheory.Langlands.EN.WorldCost

/-!
# Proof of emitter atlas axioms

A short way to see height transport through an isomorphism (approximate
map with inverse modulo small errors) is to realize that transport as a
pull at a large enough window. Any pull along any approximate map cannot
increase height: just add an anchor, relabel, and grade.
-/

public section
namespace OAI.NumberTheory.Langlands.EN

open ALab
variable {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]

open WorldLaw

theorem World.height_pull [EmErrorTheorem] {N : Nulls K} (hr : RatesOK W.gen N)
    {A B : ALab K} (f : Approx N A B) (a : ℝ) (x : Em W.gen B) :
    W.height (x.pull hr f a).state ≤ W.height x.state := by
  rw [Em.pull, Em.state_ker]
  refine le_trans (le_add_of_nonneg_left (height_nonneg (W := W) _))
    ((W.height_flag _ _).trans ?_)
  rw [Em.state_act, height_push, Em.state_pair, height_tens, Em.state_c,
    anchor, height_warm, height_zero, zero_add]

variable [EmSceneTheorem]

private theorem heightTrLe (P : Plan K) (hr : RatesOK W.gen P.N) {X Y} (e : IsoA X Y)
    (x : Em W.gen (P.label X)) :
    W.height (Em.state ((emScene W.gen P hr).arrow.tr e x)) ≤ W.height x.state := by
  obtain ⟨f, hf⟩ := P.dual_surjective _ _ e.hom
  let y : Em W.gen (P.label Y) := (emScene W.gen P hr).arrow.tr e x
  obtain ⟨a, _, _, ha, _⟩ := y.capped
  have r (z : Em W.gen (P.label Y)) :
      y ≤ z ↔ Emit _ f.toMap z.state x.state := by
    rw [← emScene.arr_dual W.gen P hr, hf, ← ArrowSys.tr_le]
  have eq : y = x.pull hr f a :=
    le_antisymm ((r _).mpr (Em.pull_emit ..))
      ((Em.pull_le ..).mpr ⟨ha, (r y).mp le_rfl⟩)
  change W.height y.state ≤ _
  exact eq.symm ▸ W.height_pull hr f a x

variable [EmJointTheorem]

private theorem supermod
    (A : ALab K) (x y : Em W.gen A) (s : Finset V)
    (z : ∀ v, Em (W.loc v) A) :
    let p := fun t : Em W.gen A => -W.height t.state +
      ↑(∑ v ∈ s, W.wt v * (W.sun v).J t.state (z v).state)
    p x + p y ≤ p (x ⊔ y) + p (x ⊓ y) := by
  intro p
  let S := RefSpec.base W.wt s
  have hs : S.Valid W.wt := RefSpec.valid_base (wt_nonneg (W := W)) s
  let u : W.EmRefs S A := fun i => z i.1
  let v : W.Refs S A.lab := fun i => (u i).state
  have hp (t) : p t = -W.cost S v t.state := by
    rw [show W.cost S v = _ from W.cost_base s (fun i => (z i).state)]
    exact (EReal.neg_sub (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).symm
  have hp' (a b) : p a + p b = -(W.cost S v a.state + W.cost S v b.state) := by
    rw [hp, hp]
    have ne := (W.good_cost hs v).ne_bot
    exact (EReal.neg_add (.inl (ne _)) (.inr (ne _))).symm
  rw [add_comm (p (x ⊔ y)), hp', hp', EReal.neg_le_neg_iff]
  have hd : W.ClosedRefs S (A.prod A) (fun i => v i ⊗ₑ v i) :=
    fun i => ((u i).pair (u i)).mem_closedEm
  have h := W.cost_grade_joint S hs (.diff A) hd (x.state ⊗ₑ y.state)
  have q : W.refQuot S (.diff A) (fun i => v i ⊗ₑ v i) = v :=
    funext fun i => congrArg Em.state (inf_idem (u i))
  have k : W.refKer S (.diff A) (fun i => v i ⊗ₑ v i) = v :=
    funext fun i => congrArg Em.state (sup_idem (u i))
  rwa [World.cost_tens, q, k] at h

theorem emAtlasProof : EmAtlasTheorem where
  em_j R P hr _ x y := by
    apply Filter.Tendsto.limUnder_eq
    refine ((R.dir x.state).tendsto_Q 0 y.state).neg.congr (fun s => ?_)
    change _ = (_ - dist (R (dilate s x).state) y.state ^ 2) / _
    rw [Tits.Q, R.dir_ray, Em.state_dilate, dist_comm y.state,
      R.dir_speed, ← neg_div, neg_sub]
    rfl
  height_tr W _ P hr _ _ e x := by
    refine le_antisymm (heightTrLe ..) ?_
    simpa only [ArrowSys.tr_symm_tr] using
      heightTrLe W P hr e.symm ((emScene W.gen P hr).arrow.tr e x)
  augmented W _ := supermod W

end OAI.NumberTheory.Langlands.EN
