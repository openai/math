module

public import OAI.NumberTheory.Langlands.BlochKato.SR.KickDefs

public import OAI.NumberTheory.Langlands.DegreesPair
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.Moreau
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the cost of a phase comparison by test gaps

Use the sum of a surplus (after intercept deduction) and a gap
as cost data. The rough bound tests at an origin with capped slopes.
The sharp bound involves vertical envelopes at a horizontal optimizer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {X : Type} [MetricSpace X]

namespace Tap

variable {f g : Concave X} {J : X → ℝ} {o : X} {C a L : ℝ}

lemma cap (h : Tap f g o a J L) (c : Roof f o C) {y} (hy : y ∈ f.dom) :
    a * g y ≤ (a*C + L)*dist o y := by
  have ha := h.pos
  rw [h.hit y hy]
  linear_combination a*c.cap y hy + a*C*(dist_comm y o) + h.lip o y + h.zero

lemma abs_sub (h : Tap f g o a J L) (x y) :
    |J y - J x| ≤ L * dist x y := by
  rw [abs_le]
  exact ⟨by rw [dist_comm]; linarith [h.lip y x], h.lip x y⟩

lemma self (f : Concave X) (o) (ha : 0 < a) : Tap f f o a 0 0 :=
  ⟨ha,rfl,by simp,by simp,rfl⟩

variable [CAT0 X] [CompleteSpace X]

omit [CompleteSpace X] in
lemma lo (h : Tap f g o a J L) (c : Roof f o C) :
    0 ≤ a*g.M a o := by
  have m : o ∈ g.dom := by rw [h.dom]; exact c.mem
  have ha := h.pos
  linear_combination a*g.le_M_self ha m - h.hit o c.mem - h.zero - a*c.zero

lemma up (h : Tap f g o a J L) (c : Roof f o C) (x) :
    a*g.M a x ≤ a*C*dist x o + J x + (a*C+L)^2/2 := by
  let y := g.prox a x
  have m : y ∈ f.dom := by rw [←h.dom]; exact g.prox_mem h.pos x
  have ha := h.pos
  have hc := c.nonneg
  have t := dist_triangle y x o
  rw [dist_comm y x] at t
  rw [DegreePair.weighted_M _ ha,h.hit y m]
  change _ - dist x y ^ 2 / 2 ≤ _
  linear_combination h.lip x y + a * c.cap y m + a*C*t +
    (sq_nonneg (dist x y - (a*C+L))) / 2

end Tap

variable [CAT0 X] [CompleteSpace X]
variable {D E : DegreePair X} {a b χ : ℝ} {y : X}

omit [CompleteSpace X] in
lemma fee_nonneg (r : D.HasReserve χ) (ha : 0 < a) (hb : 0 < b) (x) (hy : y ∈ D.dom) :
    0 ≤ fee D χ a b x y := by
  apply add_nonneg _ (sub_nonneg.mpr (r ha hb x))
  linarith [(D.mix a b).le_M zero_lt_one x hy]

lemma surplus_hi (D : DegreePair X) (ha : 0 < a) (hb : 0 < b) (x) :
    D.surplus a b x ≤ b * (D.v.M b (D.h.prox a x) - D.v.M b x) := by
  apply (D.surplus_le_v ha hb x).trans
  let p := D.h.prox a x
  let z := (D.mix a b).prox 1 x
  change b * (D.v z - D.v.M b x) - dist p z ^ 2 / 2 ≤ b * (D.v.M b p - D.v.M b x)
  linear_combination DegreePair.weighted_gap D.v hb p (show z ∈ D.v.dom from
    ((D.mix a b).prox_mem zero_lt_one x).2) + (sq_nonneg (dist (D.v.prox b p) z))/2

variable {J K : X → ℝ} {H V C : ℝ} {o : X}

omit [CAT0 X] [CompleteSpace X] in
lemma tap_dom (h : Tap D.h E.h o a J H) (v : Tap D.v E.v o b K V) :
    E.dom = D.dom := by rw [DegreePair.dom,DegreePair.dom,h.dom,v.dom]

lemma fee_rough (χ)
    (h : Tap D.h E.h o a J H) (v : Tap D.v E.v o b K V)
    (r : Roof D.h o C) (s : Roof D.v o C)
    (hy : y ∈ D.dom) :
    fee E χ a b o y ≤ (a*C+H+(b*C+V))^2 -
      (a*D.h y + b*D.v y) + (H+V)*dist o y + dist o y ^ 2/2 - a*b*χ := by
  let p := (E.mix a b).prox 1 o
  have m : p ∈ D.dom := by
    rw [←tap_dom h v]; exact (E.mix a b).prox_mem zero_lt_one o
  have up : (E.mix a b).M 1 o ≤ (a*C+H+(b*C+V))^2/2 := by
    rw [Concave.M_eq _ zero_lt_one,E.mix_apply h.pos v.pos]
    change a*E.h p + b*E.v p - dist o p ^ 2/(2*1) ≤ _
    linear_combination h.cap r m.1 + v.cap s m.2 +
      sq_nonneg (a*C+H+(b*C+V)-dist o p)/2
  rw [fee,DegreePair.surplus,E.mix_apply h.pos v.pos,h.hit y hy.1,v.hit y hy.2]
  have e := h.lip y o
  have e' := v.lip y o
  rw [dist_comm,h.zero] at e
  rw [dist_comm,v.zero] at e'
  linear_combination 2*up + h.lo r + v.lo s + e + e'

end OAI.NumberTheory.Langlands.BlochKato.SR
