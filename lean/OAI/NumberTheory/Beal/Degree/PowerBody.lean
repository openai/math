module

public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.Bose.Cost

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open Real

variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}

/-- Simultaneous movement of the site and score. -/
theorem slide_power_scl {s₀ s₁ sm t : ℝ} {a₀ a₁ am : Plane}
    (hs : sm = (1-t)*s₀ + t*s₁)
    (ha : am = (1-t) • a₀ + t • a₁)
    (h₀ : ∀ x, L.av (f x) ≤ exp s₀)
    (h₁ : ∀ x, L.av (f x) ≤ exp s₁)
    (hm : ∀ x, L.av (f x) ≤ exp sm) :
    Slide t ((Leg.power L (L.scl s₀ • f)).atSite a₀)
      ((Leg.power L (L.scl s₁ • f)).atSite a₁)
      ((Leg.power L (L.scl sm • f)).atSite am) := by
  have int {s : ℝ} (h : ∀ x, L.av (f x) ≤ exp s) (x) : L.av (L.scl s * f x) ≤ 1 := by
    rw [map_mul, L.av_scl, exp_neg]
    exact (inv_mul_le_one₀ (exp_pos _)).mpr (h x)
  subst am
  let c (s : ℝ) (i : Fin (Nat.card X)) := L.scl s ^ i.val
  have ne (s) (i) : c s i ≠ 0 := pow_ne_zero _ (L.scl_ne_zero s)
  refine Slide.leg (fun i : Fin (Nat.card X) => f ^ i.val) (c s₀) (c s₁) (c sm) _ _
    (ne _) (ne _) (ne _) (Leg.gen_power_smul_card (int h₀))
    (Leg.gen_power_smul_card (int h₁)) (Leg.gen_power_smul_card (int hm)) ?_
  intro i
  simp only [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  ring

/-- Sending powers, frame form. -/
theorem wire_power [Costs] {v : X → Y} {s : ℝ}
    (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)

section
omit [Finite X]

/-- Simultaneous summation under common context, each estimate assuming that context. -/
theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _

/-- Summing simultaneous additions under a common context. -/
theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)
variable [Costs] {a b c d : Body L X} {e : ℝ}

theorem FrameLE.sandwich (h : b.FrameLE c e) (hab : a ≤ b) (hcd : c ≤ d) :
    a.FrameLE d e := by
  simpa using ((frameLE_of_le hab).trans h).trans (frameLE_of_le hcd)

/-- Enlarge context b to one absorbing b. -/
theorem FrameLE.context {g : Body L X} (h : (b + a).FrameLE (b + c) e) (hg : g + b ≤ g) :
    (g + a).FrameLE (g + c) e :=
  (h.add_left g).sandwich
    (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg))
    (by rw [← add_assoc]; exact add_le_add hg le_rfl)

theorem FrameLE.pay_context {g : Body L X} (h : (b + a).FrameLE b e) (hg : g + b ≤ g) :
    (g + a).FrameLE g e :=
  (h.add_left g).sandwich (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg)) hg

end

end OAI.NumberTheory.Beal.Cone.Body
