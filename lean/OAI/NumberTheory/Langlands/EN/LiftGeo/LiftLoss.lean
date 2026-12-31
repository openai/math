module

public import OAI.NumberTheory.Langlands.PassiveLift
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
import OAI.NumberTheory.Langlands.EN.LiftGeo.Tight
import OAI.NumberTheory.Langlands.ScreenBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ResidualBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.LMS.TensorSlice
import Mathlib.Tactic.Abel

/-!
# The screen of a lifted geometry is solid

Quantitative analogue of `Tight`.
Use three shears to interchange $x\otimes0 \to 0\otimes x$.
Estimate the loss of this path in terms of the error of capping $x$ by
two anchors and the losses of those anchors. The uncanceled loss
between the endpoints dominates the single loss on $x \to 0$,
by centering (tensoring with an extra centered displacement can
only increase tails). Each path has a budget of six strikes
for anchor tail losses.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo
open Lab

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {K : LabelKit}
  {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F) {A B : Lab K}

/-- Displacement from zero of a viewed state. -/
def law (x : State G A) := Langlands.displacement 0 (L.map x)

lemma law_push (e : Gate A B) (x : State G A) : L.law (push e x) = L.law x := by
  unfold law
  rw [L.map_push, ← S.act_zero (F.iso e)]
  simp only [Langlands.displacement, ← S.act_shift, S.gap_act]

lemma law_tens_zero (x : State G A) : L.law (x ⊗ₑ (0 : State G B)) = L.law x := by
  unfold law
  rw [L.map_tens, L.map_zero]
  erw [← S.act_zero (F.mulIso A B), ← S.mul_zero_zero]
  simp only [Langlands.displacement, ← S.act_shift, S.gap_act, ← S.shift_mul, S.gap_mul_left]

lemma normal [LMS.CenterAPI.{0}] (p : Piece A B) (t : ℝ) :
    (L.screen A).Normal (readLine G p t) := by
  unfold readLine
  constructor
  · change L.Tight _
    rw [L.tight_push, L.tight_tens]
    exact ⟨L.tight_anchor .., L.tight_zero⟩
  · change L.law _ = _
    rw [L.law_push, L.law_tens_zero]
    rw [dist_push_zero, dist_tens_zero_sq, dist_self, zero_pow two_ne_zero, add_zero]
    exact L.gaussian_anchor B t

lemma normal_pull (e : Gate A B) (t : ℝ) :
    ((L.screen B).pull e).Normal (anchor G A t) := by
  constructor
  · change dist (L.map (push _ _)) 0 = _
    rw [← dist_push_zero e (anchor G A t), push_anchor, L.dist_anchor]
  · change L.law _ = _
    rw [L.law_push]
    exact L.gaussian_anchor A t

/-- Loss from $x$ to $y$, at strike $t$. -/
def cost (x y : State G A) (t : ℝ) := tailedResidual (L.screen A).view x y t

lemma cost_nonneg (x y : State G A) (t) : 0 ≤ L.cost x y t := tailedResidual_nonneg ..

lemma cost_eq (x y : State G A) (t) :
    L.cost x y t =
      √(residual L.map x y ^ 2 + tail₂ (L.map x) (L.map y) t ^ 2) := rfl

lemma cost_comm (x y : State G A) (t) : L.cost x y t = L.cost y x t :=
  tailedResidual_comm ..

lemma cost_zero (x y : State G A) : L.cost x y 0 = dist x y :=
  (L.screen _).hasResidual.tailedResidual_zero ..

lemma triangle (x y z : State G A) (s t) :
    L.cost x z (s + t) ≤ L.cost x y s + L.cost y z t :=
  (L.screen _).hasResidual.tailedResidual_triangle ..

lemma tail_act {A B} (e : Row.Iso A B) (x y : S A) (t) :
    tail₂ (S.act e x) (S.act e y) t = tail₂ x y t := by
  simp only [tail₂, ← S.act_shift, S.sqGap_act]

lemma tail_tens (x u : State G A) (y v : State G B) (t) :
    tail₂ (L.map (x ⊗ₑ y)) (L.map (u ⊗ₑ v)) t =
      tail₂ (S.mul (L.map x) (L.map y)) (S.mul (L.map u) (L.map v)) t := by
  rw [L.map_tens, L.map_tens]
  exact tail_act ..

section
variable [LMS.CenterAPI.{0}]

lemma cost_push (e : Gate A B) (x y : State G A) (t) :
    L.cost (push e x) (push e y) t = L.cost x y t := by
  rw [cost_eq, cost_eq, L.residual_push, L.map_push, L.map_push, tail_act]

lemma cost_pull (e : Gate A B) (x : State G A) (t) :
    ((L.screen B).pull e).loss x t = L.cost x 0 t := by
  rw [Screen.loss_eq_tailedResidual, ← L.cost_push e, cost]
  simp only [tailedResidual, residual, Screen.pull_view, dist_push]

lemma cost_tens (x : State G A) (y z : State G B) (t) :
    L.cost (x ⊗ₑ y) (x ⊗ₑ z) t = L.cost y z t := by
  rw [cost_eq, cost_eq, L.residual_tens_sq, residual_self, L.tail_tens]
  simp only [tail₂, ← S.mul_shift, S.sqGap_mul_right, zero_pow two_ne_zero, zero_add]

lemma step (f : Gate (A.prod B) (A.prod B)) (x : State G A) (y : State G B) (t) :
    L.cost (push f (x ⊗ₑ 0)) (x ⊗ₑ 0) (t + t) ≤
      L.cost y 0 t + (dist (push f (x ⊗ₑ y)) (x ⊗ₑ y) + L.cost y 0 t) := by
  refine (L.triangle _ (push f (x ⊗ₑ y)) _ t t).trans ?_
  rw [L.cost_push, cost_tens, cost_comm (x := 0)]
  apply add_le_add le_rfl
  simpa only [zero_add, cost_zero, cost_tens] using
    L.triangle (push f (x ⊗ₑ y)) (x ⊗ₑ y) (x ⊗ₑ 0) 0 t

lemma trans (f g : Gate A A) (x : State G A) (s t) :
    L.cost (push (f.trans g) x) x (s + t) ≤ L.cost (push f x) x s + L.cost (push g x) x t := by
  rw [push_trans]
  simpa only [cost_push] using L.triangle (push g (push f x)) (push g x) x s t

lemma spin (B : ALab K) (x y z : State G B.lab) (t) :
    L.cost (x ⊗ₑ (0 : State G B.lab)) ((0 : State G B.lab) ⊗ₑ x) (6 * t) ≤
      6 * (disp B (.id _) x y + disp B (.id _) z x + L.cost y 0 t + L.cost z 0 t) := by
  -- Rotation by three shears, as in `Tight`.
  let f := shear B (.id B.lab)
  let s := Gate.swap B.lab B.lab
  let g := s.trans (f.symm.trans s)
  have e : f.trans (g.trans f) = s.trans ((negGate B).prod (.refl _)) := by
    refine Gate.ext (fun a => ?_)
    simp only [g, s, f, Gate.trans_apply, Gate.prod_apply, Gate.swap_apply, Gate.refl_apply,
      negGate_apply, shear_apply, shear_symm_apply, Map.id_apply]
    apply Prod.ext
    · change (a.1 : B) - ((a.2 : B) + (a.1 : B)) = -(a.2 : B)
      abel
    · change (a.2 : B) + (a.1 : B) + ((a.1 : B) - ((a.2 : B) + (a.1 : B))) = (a.1 : B)
      abel
  let u := x ⊗ₑ (0 : State G B.lab)
  have rot : push (f.trans (g.trans f)) u = (0 : State G B.lab) ⊗ₑ x := by
    simp only [e, u, push_trans, s, push_swap, push_prod, push_zero, push_refl]
  rw [cost_comm, ← rot, show 6 * t = (t + t) + ((t + t) + (t + t)) by ring]
  have sf := L.step f x y t
  have sg := L.step g x z t
  refine ((L.trans f (g.trans f) u ..).trans
    (add_le_add sf ((L.trans g f u ..).trans (add_le_add sg sf)))).trans ?_
  have eq : dist (push g (x ⊗ₑ z)) (x ⊗ₑ z) = dist (push f (z ⊗ₑ x)) (z ⊗ₑ x) := by
    simp only [g, push_trans, s, push_swap]
    conv_lhs => rhs; rw [← push_swap z x]
    rw [dist_push, ← dist_push f, push_push_symm, dist_comm]
  rw [eq]
  unfold disp displacement
  linarith only [L.cost_nonneg y 0 t, L.cost_nonneg z 0 t,
    dist_nonneg (x := push f (x ⊗ₑ y)) (y := x ⊗ₑ y),
    dist_nonneg (x := push f (z ⊗ₑ x)) (y := z ⊗ₑ x)]

end

variable [LMS.CenterAPI.{0}]

lemma double (x : State G A) (t : ℝ) :
    L.cost x 0 t ≤
      L.cost (x ⊗ₑ (0 : State G A)) ((0 : State G A) ⊗ₑ x) t := by
  rw [cost_eq, cost_eq, L.residual_tens_sq, L.tail_tens, L.map_zero]
  exact Real.sqrt_le_sqrt <| add_le_add (le_add_of_nonneg_right (sq_nonneg _))
    (pow_le_pow_left₀ (tail₂_nonneg ..)
      (S.tail₂_le_tail₂_mul _ _ (S.centered_zero _) (L.centered x) t) _)

lemma guard (B : ALab K) (e : Gate B.lab A) :
    ((L.screen A).pull e).Guard B where
  anchor_normal := L.normal_pull e
  bound x l h t _ := by
    simp only [cost_pull]
    exact (L.double x _).trans (L.spin B ..)

public theorem solidAPI : SolidAPI where
  solid L _ := ⟨L.normal, L.guard⟩

end OAI.NumberTheory.Langlands.EN.LiftGeo
