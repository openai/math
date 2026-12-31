module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.AugCost
public import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Cost identities and HN in a world

Basic cost and minimizer rules (`Wv:pressure:references`,
`Wv:pressure:minimization`), except splitting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {A B : Lab K} {V : Type}

namespace IsHN

variable {G : Geo K} {x : State G A} {f : State G A → EReal} {c : ℝ}

lemma lon_eq (h : IsHN f x)
    (hc : ∀ t : ℝ, f (anchor G A t) = ↑(-(t*c))) : lon x = c := by
  have he (t : ℝ) : t*c ≤ t*lon x := by
    have h' := h.support (anchor G A t)
    rwa [hc, EReal.coe_le_coe_iff, neg_le_neg_iff, pairing_comm, pairing_anchor] at h'
  exact le_antisymm (by simpa using he (-1)) (by simpa using he 1)

lemma warm_shift (h : IsHN f x) (t : ℝ)
    (hc : f (warm x t) = f x - ↑(t * lon x)) :
    IsHN (fun z => f z - ↑(t * lon z)) (warm x t) := by
  constructor
  · intro z
    rw [pairing_comm, pairing_warm, coe_le_sub_coe, neg_add, neg_add_cancel_right,
      pairing_comm]
    exact h.support z
  · rw [hc, h.value, lon_warm, dist_warm_zero_sq, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    ring

end IsHN

namespace World

open WorldLaw

variable (W : World K V) (S : RefSpec V)

/-- The family of sun maps at a fixed label. -/
abbrev sunFamily (A : Lab K) (p : RefSite V) :
    SunMap (State W.gen A) (State (W.geo p) A) :=
  (W.sunAt p).atLab A

lemma cost_def (u : W.Refs S A) (x : State W.gen A) :
    W.cost S u x = W.height x - ↑(∑ i, S.w i * (W.sunAt (S.site i)).J x (u i)) := rfl

lemma cost_zero : W.cost S (fun _ => (0 : State (W.geo _) A)) = W.height :=
  augCost_zero W.height (W.sunFamily A) S

lemma cost_base (s : Finset V) (z : ∀ v, State (W.loc v) A) :
    W.cost (.base W.wt s) (fun i => z i.val) = W.localCost s z :=
  augCost_base W.wt W.height (W.sunFamily A) s z

variable [WorldLaw W]

lemma sunAt_gen_J (x y : State W.gen A) :
    (W.sunAt .gen).J x y = pairing x y := Solar.J_id x y

lemma sunFamily_gen_J (x y : State W.gen A) :
    (W.sunFamily A .gen).J x y = pairing x y := W.sunAt_gen_J x y

lemma goodHeight (A : Lab K) : GoodHeight W.wt W.height (W.sunFamily A) where
  wt_nonneg := wt_nonneg
  nonneg := height_nonneg
  zero := height_zero A
  lsc := height_lsc A
  hom := height_hom
  convex := convex A
  concaveGen z := by
    change State W.gen A at z
    rw [show (fun x => (W.sunFamily A .gen).J x z) = fun x => pairing x z
        from funext fun _ => W.sunFamily_gen_J _ _]
    exact GoodCost.geoConcaveOn_pairing z

lemma good_localCost (s : Finset V) (z : ∀ v, State (W.loc v) A) :
    GoodCost (W.localCost s z) :=
  (W.goodHeight A).goodCost_base s z

lemma cost_push (e : Gate A B) (u : W.Refs S A) (x : State W.gen A) :
    W.cost S (fun i => push e (u i)) (push e x) = W.cost S u x := by
  simp only [cost_def, height_push, Solar.J_push]

lemma cost_tens (u : W.Refs S A) (v : W.Refs S B)
    (x : State W.gen A) (y : State W.gen B) :
    W.cost S (fun i => u i ⊗ₑ v i) (x ⊗ₑ y) = W.cost S u x + W.cost S v y := by
  simp only [cost_def, height_tens, Solar.J_tens, mul_add, Finset.sum_add_distrib,
    sub_coe_sub_coe]

lemma obj_cost_tens (u : W.Refs S A) (v : W.Refs S B)
    (x : State W.gen A) (y : State W.gen B) :
    obj (W.cost S (fun i => u i ⊗ₑ v i)) (x ⊗ₑ y) =
      obj (W.cost S u) x + obj (W.cost S v) y := by
  rw [obj, obj, obj, cost_tens, dist_tens_zero_sq, add_div, add_coe_add_coe]

lemma cost_warm (u : W.Refs S A) (x : State W.gen A) (t : ℝ) :
    W.cost S u (warm x t) =
      W.cost S u x - ↑(t * ∑ i, S.w i * lon (u i)) := by
  simp only [cost_def, height_warm, Solar.J_warm_left, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ t, ← Finset.mul_sum, sub_coe_sub]

lemma cost_at_zero (u : W.Refs S A) : W.cost S u 0 = 0 := by
  simp [cost_def, height_zero]

lemma cost_anchor (u : W.Refs S A) (t : ℝ) :
    W.cost S u (anchor W.gen A t) = ↑(-(t * ∑ i, S.w i * lon (u i))) := by
  rw [anchor, cost_warm, cost_at_zero, sub_coe_eq_add, zero_add]

lemma cost_warm_refs (u : W.Refs S A) (t : S.ι → ℝ) (x : State W.gen A) :
    W.cost S (fun i => warm (u i) (t i)) x =
      W.cost S u x - ↑((∑ i, S.w i * t i) * lon x) := by
  simp only [cost_def, Solar.J_warm_right, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc, sub_coe_sub]

/-- Concatenate lists. -/
abbrev append (T : RefSpec V) (u : W.Refs S A) (v : W.Refs T A) :
    W.Refs (S.append T) A :=
  appendRefs (Y := fun p => State (W.geo p) A) S T u v

lemma cost_tilt (u : W.Refs S A) (y : State W.gen A) :
    W.cost (S.append (.oneGen V)) (W.append S _ u (fun _ => y)) =
      fun x => W.cost S u x - ↑(pairing x y) := by
  funext x
  erw [cost, append, augCost_append]
  exact congrArg (fun r : ℝ => W.cost S u x - ↑r)
    ((lossSum_oneGen (W.sunFamily A) y x).trans (W.sunFamily_gen_J x y))

lemma minimizer_zero :
    W.minimizer S (fun _ => (0 : State (W.geo _) A)) = 0 := by
  rw [minimizer, cost_zero]
  exact (W.goodHeight A).hn_height

variable {S} (hs : S.Valid W.wt)
include hs

lemma cost_change_le (u v : W.Refs S A) (x : State W.gen A) :
    W.cost S v x ≤ W.cost S u x + ↑((∑ i, S.w i * dist (u i) (v i)) * dist x 0) :=
  augCost_le W.height (W.sunFamily A) S u v hs x

lemma good_cost (u : W.Refs S A) : GoodCost (W.cost S u) :=
  (W.goodHeight A).goodCost_aug hs u

lemma isHN (u : W.Refs S A) : IsHN (W.cost S u) (W.minimizer S u) :=
  (W.good_cost hs u).isHN

lemma height_minimizer_ne_top (u : W.Refs S A) : W.height (W.minimizer S u) ≠ ⊤ :=
  (W.goodHeight A).hn_aug_ne_top hs u

lemma dist_minimizer_le (u v : W.Refs S A) :
    dist (W.minimizer S u) (W.minimizer S v) ≤ ∑ i, S.w i * dist (u i) (v i) :=
  (W.goodHeight A).dist_hn_aug hs u v

lemma lon_minimizer (u : W.Refs S A) :
    lon (W.minimizer S u) = ∑ i, S.w i * lon (u i) :=
  (W.isHN hs u).lon_eq (W.cost_anchor S u)

lemma minimizer_push (e : Gate A B) (u : W.Refs S A) :
    W.minimizer S (fun i => push e (u i)) = push e (W.minimizer S u) := by
  apply IsHN.hn_eq
  exact (W.isHN hs u).isometry (push e) (push_surjective _) (dist_push _) (push_zero ..)
    (W.cost_push S e u)

lemma minimizer_carries (e : Gate A B) (u : W.Refs S A) (v : W.Refs S B)
    (h : ∀ i, Carries e (u i) (v i)) :
    Carries e (W.minimizer S u) (W.minimizer S v) := by
  rw [Carries, ← W.minimizer_push hs]
  exact congrArg (W.minimizer S) (funext h)

lemma minimizer_warm (u : W.Refs S A) (t : S.ι → ℝ) :
    W.minimizer S (fun i => warm (u i) (t i)) =
      warm (W.minimizer S u) (∑ i, S.w i * t i) := by
  apply IsHN.hn_eq
  rw [funext (W.cost_warm_refs S u t)]
  apply (W.isHN hs u).warm_shift
  rw [W.cost_warm, W.lon_minimizer hs]

lemma minimizer_anchor (A : Lab K) (t : S.ι → ℝ) :
    W.minimizer S (fun i => anchor _ A (t i)) =
      anchor W.gen A (∑ i, S.w i * t i) := by
  simp only [anchor, W.minimizer_warm hs, W.minimizer_zero]

lemma displacement_minimizer (u : W.Refs S A) (e : Gate A A) :
    displacement e (W.minimizer S u) ≤ ∑ i, S.w i * displacement e (u i) := by
  rw [displacement, ← W.minimizer_push hs]
  exact W.dist_minimizer_le hs _ _

lemma isEven_minimizer (C : ALab K) (u : W.Refs S C.lab)
    (h : ∀ i, IsEven C (u i)) : IsEven C (W.minimizer S u) :=
  W.minimizer_carries hs _ u u h

open _root_.Filter Topology

lemma tendsto_minimizer {ι : Type*} {l : Filter ι} {z : ι → W.Refs S A} {z₀ : W.Refs S A}
    (hz : ∀ i, Tendsto (fun a => z a i) l (𝓝 (z₀ i))) :
    Tendsto (fun a => W.minimizer S (z a)) l (𝓝 (W.minimizer S z₀)) :=
  (W.goodHeight A).tendsto_hn_aug hs hz

end World
end OAI.NumberTheory.Langlands.EN
