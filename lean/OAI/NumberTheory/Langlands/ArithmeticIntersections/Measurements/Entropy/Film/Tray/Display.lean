module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Platter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.TestBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Issue

/-!
# Display one resolution box by signals

Use the Atelier realization procedure on a single box. Sides forced by the
plan realize the output under the input sector promises. Quietness is passed
conditionally: if quietness of every input is known, the realization
propagates quietness of its entire packet (including all fresh pads).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

namespace Tray

open Atelier Plan
open Real (exp)

lemma spot_glaze {m : Stripe} {x y : Air D} (h : Glaze m x y) (u : Spot D) :
    u.op y = u.op (slot D .ab m.a m.b x) := by
  rw [← sub_eq_zero,← map_sub]
  apply separate
  intro w
  rw [map_zero]
  by_contra ne
  exact ne (by
    rw [Spot.op,commute,map_sub,h.agree w ⟨_,u.pos,(u.land _).stamp_eq ne⟩,sub_self,map_zero])

variable {O : Type} [CommRing O] {P : Params O} {X : Type}

section
variable (t : Test P (Base P X))

lemma grip (j : Job P) (x) : Hand j.μ t.tube (t.ev x) := by
  constructor
  · rintro (_|_)
    · exact (t.upper ..).trans (t.X.also_high.symm.trans (t.upper ..).symm)
    · rfl
  · rintro (_|_) h
    · exact (t.lower ..).mpr (t.X.bc_right ((t.lower ..).mp h))
    · exact (t.lower ..).mpr (t.X.bc_left (by linarith [j.pos]) ((t.upper ..).mp h))


lemma bisect {x y i a b} (h : t.Quiet x)
    (l : Palm t.tube i a b (t.ev y)) (r : Palm t.tube i a (!b) (t.ev (x-y))) :
    t.Quiet y := by
  have e := cap_zero t.tube r.2
  rw [map_sub,map_sub,cap_full _ l.2,sub_eq_zero] at e
  intro n d
  rw [← d.op_front,← e]
  exact (h n).cut _ _ d

def seat (j : Job P) (q : Prop) : Theatre j X where
  tube := t.tube
  ev := t.ev
  rises := t.rises
  hand := grip t j
  quiet := {
    carrier := {x | q → x ∈ t.hushed}
    zero_mem' := fun _ => zero_mem _
    one_mem' := fun _ => one_mem _
    add_mem' h k := fun e => add_mem (h e) (k e)
    neg_mem' h := fun e => neg_mem (h e)
    mul_mem' h k := fun e => mul_mem (h e) (k e)
  }
  bisect h l r := fun e => bisect t (h e) l r

lemma pass {s : Side P X} (j q) (h : s.Check t) : Pass (seat t j q) s := by
  rcases s with ⟨⟨_,_|_,_⟩,_,_,_⟩ <;> exact h

end

def rolls (x y z : Pic P X) : Subject P X := ⟨seats,row x y z,1⟩

def quietIn (t : Test P (Base P X)) (x y z) := t.Quiet x ∧ t.Quiet y ∧ t.Quiet z


lemma watches (t : Test P (Base P X)) (j keys)
    {x y z} (hx : t.Good x) (hy : t.Good y) (hz : t.Good z) :
    ((rolls x y z).start j keys).sees (seat t j (quietIn t x y z)) := by
  constructor
  · rintro _ (rfl | ⟨i,hi,rfl⟩) q
    · exact one_mem _
    · simp [rolls,seats] at hi; rcases hi with rfl|rfl|rfl
      · exact q.1
      · exact q.2.1
      · exact q.2.2
  · intro i hi
    simp [rolls,seats] at hi; rcases hi with rfl|rfl|rfl
    · exact hx.1
    · exact hy.1
    · exact hz.1

def hue : Stripe := ⟨1,2,le_rfl,by norm_num⟩

variable {k d : ℕ} {ε : ℝ}
variable (p : Platter k d ε) (s : Box3 k)

lemma seen (x y z w : Pic P X) (t : Test P (Base P X)) (j q)
    (h : ∀ᶠ n in atTop,
      Glaze hue (desired p.K (rolls x y z) (row s.1 s.2.1 s.2.2) (seat t j q) n) (t.ev w)) :
    t.Good w ∧ Displays t (p.entry s) x y z w := by
  refine ⟨h.exists.choose_spec.sector,fun d => ?_⟩
  filter_upwards [h] with n e
  rw [p.entry_eq]
  change Glaze _ (p.K _ _ _ _ (fun i => t.ev (row x y z i)) (t.ev 1)) _ at e
  simp only [map_one,map_row t.ev (map_zero _)] at e
  exact spot_glaze e d


lemma display {x y z : Pic P X} {b c G : ℝ}
    (hx : P.box.Bound x 1) (hy : P.box.Bound y 1) (hz : P.box.Bound z 1)
    (j : Job P) (μ : j.μ = h (6*k)^5)
    (size : GoodSize j G)
    (price : 5 * exp (-G) ≤ c) (width : exp (fuel (d+1)*(10*G)) ≤ b) :
    CanDisplay (.make X j.big) (p.entry s) c b x y z := by
  intro (keys : Finset Key)
  have le : G ≤ 10*G := by linarith [size.large]
  have expG : 1 ≤ exp G := P.box.one_le_factor.trans size.amp
  obtain ⟨U,r,input⟩ := start (rolls x y z) j keys size (by
    rintro _ (rfl|⟨i,m,rfl⟩)
    · exact fun _ => P.box.small_one.mono size.amp
    · simp [rolls,seats] at m; rcases m with rfl|rfl|rfl
      · exact hx.mono expG
      · exact hy.mono expG
      · exact hz.mono expG)
  obtain ⟨T,v,e⟩ := hang p.image μ _ hue three (row s.1 s.2.1 s.2.2) r.grow (size.up le) input
  obtain ⟨w,dw,-,gl⟩ := e T le_rfl
  have le' := le_mul_of_one_le_left (show 0 ≤ 10*G by linarith [size.large]) (fuel_large (d+1))
  have run := ((r.up le').seq v).paid (d := c) (le_trans (by
    rw [show (rolls x y z).s.card = 3 by simp [rolls,seats]]
    push_cast
    linarith [Real.exp_le_exp.mpr (neg_le_neg le)]) price)

  obtain ⟨l,f,a,-⟩ := run.sides
  refine ⟨w,dw.bound.mono width,T.keys,run.grow.1,l,f,fun t ok =>
    ⟨∀ k ∈ T.keys \ keys, t.Quiet (pad k),fun gx gy gz => ?_,id⟩⟩
  have sees := a _ (watches t j keys gx gy gz) fun _ m => pass t _ _ (ok _ m)
  obtain ⟨good,disp⟩ := seen p s x y z w t j _ (gl.mono fun _ h => h _ sees)
  refine ⟨good,disp,fun qx qy qz => ⟨dw.quiet _ sees ⟨qx,qy,qz⟩,fun k m => ?_⟩⟩
  rw [Finset.mem_sdiff] at m
  exact (run.pads k m.1 m.2).quiet _ sees ⟨qx,qy,qz⟩

end Tray

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
