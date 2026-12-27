module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanSES

/-!
# Negative grade geometry

For each a∈A the negative restored grade sees all immediate predecessors
through seams but **no cuts**. Predecessors have width >0 by
supercriticality; successors restored, also width >0.

Here we do geometry once in nominal units. Baseline shadow
(absent cap); the cap subtracts on a.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Theme

variable (T)

/-- Restored grade pitch. -/
abbrev night (a : ℝ) : Form :=
  (T.scene.prev T.A a : Form) + T.raise (Dawn.after T a)

/-- Single-shadow geometry: baseline in nominal units (absent cap). -/
def shadow (a : ℝ) : Twist ↥T.A Pole Seam :=
  Twist.base T.dark + (T.night a).restrict (enter _)

lemma shadow_const (a : ℝ) (v : I → ℝ) :
    (T.shadow a).const v = T.ground v T.A + level v T.A (T.night a) := by
  rw [shadow, Twist.const_add,Twist.base,Twist.const_rectangle]
  exact congrArg (· + _) (congrArg Twist.rectangle (funext fun i => by rw [ite_eq_left i.prop]))

variable {a i j : ↥T.A}

lemma prev_pair (hi : i < a) :
    (T.scene.prev T.A a : Form) =
      Twist.pair (i : ℝ) (a : ℝ) (T.clock (i,a)).seam +
        (T.scene.div ((before T.A a).erase (i : ℝ)) a : Form) :=
  T.div_peel (Finset.mem_filter.mpr ⟨i.prop, hi⟩)
    ⟨T.A_all i.prop,T.A_all a.prop,hi⟩

lemma cut_pole (e : Edge ℝ) : (T.scene.cut e : Form).pole = 0 := by
  by_cases h : Live T.all e
  · simp [cut_live h]
  · rw [cut_dead h]; rfl

lemma div_pole (s x) : (T.scene.div s x : Form).pole = 0 := by
  induction s using Finset.induction with
  | empty => rw [Scene.div_empty]; rfl
  | insert _ _ h ih =>
    rw [Scene.div_insert _ h,
      show ∀ a b : Cut Form, ((a+b : Cut Form) : Form) = a + (b : Form) from fun _ _ => rfl,
      Twist.pole_add,cut_pole,ih,add_zero]

lemma shadow_pole (a i : ↥T.A) :
    (T.shadow a).pole i = if a < i then T.light else T.dark := by
  change T.dark + (T.night a).pole i = _
  simp only [night,Scene.prev,Twist.pole_add,div_pole,zero_add,raise_pole,Dawn.mem_after,i.prop,true_and]
  split
  · rw [dark_add,ite_eq_left (show a < i from by assumption)]
  · rw [add_zero,ite_eq_right (show ¬ a < i from by assumption)]

lemma shadow_seam (a i j : ↥T.A) :
    (T.shadow a).seam i j = (T.scene.prev T.A a : Form).seam i j := by
  change 0 + (T.night a).seam i j = _
  rw [zero_add,night,Twist.seam_add,raise_seam,add_zero]

lemma shadow_spoke (h : i ≠ a) :
    (T.shadow a).seam i a = if i < a then (T.clock (i,a)).seam else 0 := by
  rw [shadow_seam]
  rcases h.lt_or_gt with ha|ha
  · have n : i.val ≠ a.val := fun e => h (Subtype.ext e)
    rw [prev_pair T ha, ite_eq_left ha, Twist.seam_add]
    simp [n,(Mute.div T (Finset.notMem_erase (i : ℝ) (before T.A a)) n).seam]
  · rw [ite_eq_right ha.not_gt]
    exact (Mute.prev_lt T _ ha).seam _

lemma shadow_zero (hi : i ≠ a) (hj : j ≠ a) :
    (T.shadow a).seam i j = 0 := by
  rw [shadow_seam]
  rcases hi.lt_or_gt with ha|ha
  · have n : i.val ≠ a.val := fun e => hi (Subtype.ext e)
    have m : j.val ≠ a.val := fun e => hj (Subtype.ext e)
    rw [prev_pair T ha,Twist.seam_add]
    simp [SeamTuple.pair_apply,n,m,
      (Mute.div T (Finset.notMem_erase (i : ℝ) (before T.A a)) n).seam]
  · exact (Mute.prev_lt T _ ha).seam _

lemma mass_dark : mass T.dark = -T.b := by change T.dark.width = _; simp [dark]

lemma mass_light : mass T.light = T.b := by change T.light.width = _; simp [light]

lemma width_shadow (h : i ≠ a) :
    (T.shadow a).width i = if i < a then -T.b + (T.W i a).mass else T.b := by
  rw [Twist.width_def,SeamTuple.offset,finsum_eq_single _ a]
  · rw [shadow_pole, shadow_spoke T h]
    rcases h.lt_or_gt with ha|ha
    · rw [ite_eq_left ha,ite_eq_right ha.not_gt,mass_dark,mass_clock,ite_eq_left ha]
    · rw [ite_eq_left ha,ite_eq_right ha.not_gt,mass_light,map_zero,add_zero,ite_eq_right ha.not_gt]
  · intro j hj
    rw [shadow_zero T h hj,map_zero]

lemma width_shadow_pos (h : i ≠ a) : 0 < (T.shadow a).width i := by
  rw [width_shadow T h]
  split
  · rename_i lt
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_pos.mpr (T.good.neg_thick i.prop a.prop lt)
  · exact T.good.b_pos

lemma mass_return (x y) :
    mass (rev (T.clock (x,y)).seam) = (T.W x y).transpose.mass := by
  rw [Seam.mass_rev]
  exact (Spoke.mass_transpose (T.clock_valid (x,y))).symm.trans
    (Spoke.mass_const (T.W x y).transpose)

lemma root_shadow (a : ↥T.A) :
    (T.shadow a).width a = -T.b + ∑ x ∈ before T.A a, (T.W x a).transpose.mass := by
  rw [Twist.width_def,shadow_pole,ite_eq_right (lt_irrefl _),mass_dark,before,
    Finset.sum_filter, ← Finset.sum_attach,SeamTuple.offset,finsum_eq_sum_of_fintype]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro i _
  by_cases h : i = a
  · subst i; simp
  rw [← SeamTuple.symm,shadow_spoke T h]
  change _ = if i < a then _ else _
  split
  · exact mass_return ..
  · simp

end Theme

/-- Placement family admissibility. -/
def Orbit (u : J → ℝ) (p : J → Motion.Place) : Prop :=
  Lin u (fun j => (p j).cost)

variable {p : J → Motion.Place}

lemma Orbit.star : Orbit Motion.Place.cost id := Lin.refl _

lemma Orbit.reindex (h : Orbit u p) (ρ : I → J) (hr : Lin v (u ∘ ρ)) :
    Orbit v (p ∘ ρ) :=
  hr.trans (Lin.comp h ρ)

lemma Perf.orbit (X : Perf C T v u) : Orbit u X.place :=
  (Budget.basic_lin u).trans X.S.cost

namespace Theme

variable (T)

@[instance_reducible]
def murk (c : Instruments) (a : ↥T.A) (t : ℝ) : Wrd ↥T.A :=
  (((c.tune a).shift t).reaxis (fun _ => a)).dual

lemma murk_zero (c) (a : ↥T.A) :
    T.murk c a 0 = ((c.tune a).reaxis (fun _ => a)).dual := by
  simp [murk]

lemma murk_shift (c) (a : ↥T.A) (t) :
    T.murk c a t = (T.murk c a 0).shift t := by
  rw [murk_zero,WW.shift_dual,WW.shift_reaxis]
  rfl

lemma murk_away (c) (a i : ↥T.A) (t) (h : i ≠ a) : i ∉ (T.murk c a t).axes := by
  simp [murk,h.symm]

lemma murk_margin (c) (a i : ↥T.A) (t) (k) :
    (T.murk c a t).margin k i = Real.exp t * (T.murk c a 0).margin k i := by
  rw [murk_shift T c a t, WW.margin_shift]

end Theme

namespace Orbit

variable (h : Orbit u p)

@[instance_reducible]
def scale : Scale (0 : Unit → ℝ) (Budget.basic u).u :=
  ⟨fun _ => (), Lin.const _ _, p, (Budget.basic_lin_inv u).trans h⟩

@[instance_reducible]
def word (T : Theme) (c : Instruments) (a : ↥T.A) (j : J) : Wrd ↥T.A :=
  let _ := h; T.murk c a (p j).logLen

def veil (C : Context) (T : Theme) (a : ↥T.A) :
    Actual (Budget.basic u) T.A :=
  h.scale.actual C.R T.A ((T.shadow a).const 0)

lemma word_ctrl (c) (a : ↥T.A) :
    WrdCtrl (Budget.basic u).u (h.word T c a) :=
  ((WrdCtrl.const _ _).shift_cutoff h.scale.lin_logLen).congr fun _ =>
    (T.murk_shift ..).symm

lemma veil_plain (C : Context) (a : ↥T.A) :
    h.veil C T a = LegTwist.plain (h.scale.tau C.R T.A ((T.shadow a).const 0)) := rfl

lemma veil_reindex (ρ : I → J) (hr : Lin v (u ∘ ρ)) (a : ↥T.A) :
    (h.veil C T a).twist.reindex ρ (Budget.basic_linLe_reindex hr).lin =
      ((h.reindex ρ hr).veil C T a).twist := rfl

end Orbit

namespace Perf
variable (X : Perf C T v u)

lemma word_a (a : ↥T.A) :
    X.word (.a a.prop) = X.orbit.word T X.coeff a := rfl

lemma veil_night (a : ↥T.A) :
    X.orbit.veil C T a = X.pitch (.vac : State T T.A) (T.night a) := by
  rw [pitch_eq,Song.pitch_eq,show X.song.bias (.vac : State T T.A) = 0 from rfl, add_zero,
    ← T.shadow_const]
  rfl

lemma pitch_night (a : ↥T.A) :
    X.pitch (.a a.prop) (T.night a) = X.orbit.veil C T a - X.extra a := by
  rw [pitch_vac,veil_night,bias_neg,sub_eq_add_neg]

end Perf

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
