module

public import OAI.NumberTheory.Langlands.EN.WorldCost
public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EN.SplitDiagonal

/-!
# Splitting and cost

* Split projection decreases cost with split references: extension
  to general lists.
* Tensor compatibility of minimizer. Transfer of emissions, caps and
  displacement inequality (`Wv:pressure:transfer`).
* Converse criterion: it suffices that the minimizer takes split lists
  to split states, by Moreau regularization. Under a swap test one can
  just check compatibility with diagonal duplication.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.World

open Lab

variable {K : LabelKit} {A B : Lab K} {V : Type}
variable (W : World K V) [WorldLaw W] {S : RefSpec V} (hs : S.Valid W.wt)

section Transfer

variable [SplitCost W]
include hs

lemma cost_splitProj (z : W.Refs S (A.prod B)) (hz : ∀ i, IsSplit (z i))
    (x : State W.gen (A.prod B)) :
    W.cost S z (splitProj x) ≤ W.cost S z x := by
  refine augCost_le_augCost (height := W.height) (R := W.sunFamily (A.prod B)) hs z
    (splitProj x) x (fun _ y => IsSplit y)
    (fun _ => ⟨_, isSplit_zero ..⟩) hz ?_ ?_
  · intro y hy
    rw [W.sunFamily_gen_J, W.sunFamily_gen_J]
    exact pairing_le_splitProj x hy
  · intro s y hy
    exact SplitCost.le s y hy x

lemma cost_split (u : W.Refs S A) (v : W.Refs S B)
    (x : State W.gen (A.prod B)) :
    W.cost S u (split x).1 + W.cost S v (split x).2 ≤
      W.cost S (fun i => u i ⊗ₑ v i) x := by
  rw [← W.cost_tens]
  exact W.cost_splitProj hs _ (fun i => isSplit_tens (u i) (v i)) x

lemma obj_splitProj (z : W.Refs S (A.prod B)) (hz : ∀ i, IsSplit (z i))
    (x : State W.gen (A.prod B)) :
    obj (W.cost S z) (splitProj x) ≤ obj (W.cost S z) x := by
  refine add_le_add (W.cost_splitProj hs z hz x) (EReal.coe_le_coe_iff.mpr ?_)
  gcongr
  exact dist_splitProj_zero_le x

lemma isSplit_minimizer (z : W.Refs S (A.prod B)) (hz : ∀ i, IsSplit (z i)) :
    IsSplit (W.minimizer S z) := by
  rw [← (W.isHN hs z).unique (W.obj_splitProj hs z hz (W.minimizer S z))]
  exact isSplit_splitProj _

lemma minimizer_tens (u : W.Refs S A) (v : W.Refs S B) :
    W.minimizer S (fun i => u i ⊗ₑ v i) =
      W.minimizer S u ⊗ₑ W.minimizer S v := by
  obtain ⟨x,y,he⟩ := W.isSplit_minimizer hs _ (fun i => isSplit_tens (u i) (v i))
  symm
  apply (W.isHN hs _).unique
  rw [he, W.obj_cost_tens, W.obj_cost_tens]
  exact add_le_add ((W.isHN hs u).min x) ((W.isHN hs v).min y)

lemma disp_minimizer (C : ALab K) (f : Map A C.lab)
    (u : W.Refs S A) (v : W.Refs S C.lab) :
    disp C f (W.minimizer S u) (W.minimizer S v) ≤
      ∑ i, S.w i * disp C f (u i) (v i) := by
  rw [disp, ← W.minimizer_tens hs]
  exact W.displacement_minimizer hs _ _

lemma emit_minimizer (C : ALab K) (f : Map A C.lab)
    (u : W.Refs S A) (v : W.Refs S C.lab)
    (h : ∀ i, Emit C f (u i) (v i)) :
    Emit C f (W.minimizer S u) (W.minimizer S v) := by
  rw [Emit, ← W.minimizer_tens hs]
  exact W.minimizer_carries hs _ _ _ h

lemma low_minimizer (C : ALab K) (f : Map A C.lab)
    (u : W.Refs S A) (t : S.ι → ℝ) (h : ∀ i, Low C f (u i) (t i)) :
    Low C f (W.minimizer S u) (∑ i, S.w i * t i) := by
  rw [Low, ← W.minimizer_anchor hs]
  exact W.emit_minimizer hs C f u _ h

lemma high_minimizer {C : ALab K} (s : Shift A C)
    (u : W.Refs S A) (t : S.ι → ℝ) (h : ∀ i, High s (u i) (t i)) :
    High s (W.minimizer S u) (∑ i, S.w i * t i) := by
  rw [High, ← W.minimizer_anchor hs, ← W.minimizer_tens hs]
  exact W.minimizer_carries hs _ _ _ h

lemma caps_minimizer (C : ALab K) (u : W.Refs S C.lab) (l r : S.ι → ℝ)
    (h : ∀ i, Caps C (u i) (l i) (r i)) :
    Caps C (W.minimizer S u) (∑ i, S.w i * l i) (∑ i, S.w i * r i) :=
  ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).le (hs.nonneg i),
    W.low_minimizer hs C _ u l (fun i => (h i).low),
    W.high_minimizer hs _ u r (fun i => (h i).high)⟩

lemma capped_minimizer (C : ALab K) (u : W.Refs S C.lab)
    (h : ∀ i, Capped C (u i)) :
    Capped C (W.minimizer S u) := by
  choose l r h using h
  exact ⟨_, _, W.caps_minimizer hs C u l r h⟩

end Transfer

include hs in
lemma cost_splitProj_of_minimizer (z : W.Refs S (A.prod B))
    (h : ∀ y : State W.gen (A.prod B), IsSplit y →
      IsSplit (W.minimizer (S.append (.oneGen V)) (W.append S _ z (fun _ => y))))
    (x : State W.gen (A.prod B)) :
    W.cost S z (splitProj x) ≤ W.cost S z x := by
  apply (W.good_cost hs z).le_proj_of_hn (isGeoProj_splitProj x)
  · rintro _ ⟨a,b,rfl⟩ t _
    rw [dilate_tens]
    exact isSplit_tens ..
  · intro y hy
    rw [← W.cost_tilt]
    exact h y hy

lemma splitCost_of_minimizer
    (h : ∀ (S : RefSpec V), S.Valid W.wt → ∀ (A B : Lab K) (z : W.Refs S (A.prod B)),
      (∀ i, IsSplit (z i)) → IsSplit (W.minimizer S z)) :
    SplitCost W := by
  refine ⟨fun {A B} s z hz x => ?_⟩
  have hs : (RefSpec.base W.wt s).Valid W.wt := RefSpec.valid_base WorldLaw.wt_nonneg s
  rw [← W.cost_base]
  apply W.cost_splitProj_of_minimizer hs
  intro y hy
  apply h
  · exact hs.append_generic (fun _ => zero_le_one)
  · rintro (i|i)
    · exact hz i.val
    · exact hy

lemma splitCost_of_diagonal (he : SwapSplit W.gen)
    (h : ∀ (S : RefSpec V), S.Valid W.wt → ∀ (A : Lab K) (z : W.Refs S A),
      W.minimizer S (fun i => z i ⊗ₑ z i) = W.minimizer S z ⊗ₑ W.minimizer S z) :
    SplitCost W :=
  W.splitCost_of_minimizer fun S hs _ _ z hz =>
    splitMap_of_diagonal he (X := fun i => W.geo (S.site i)) (W.minimizer S)
      (fun e y => W.minimizer_push hs e y) (fun y => h S hs _ y) z hz

end OAI.NumberTheory.Langlands.EN.World
