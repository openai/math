module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Subst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Damping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Indent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
Chart substitution: from moment estimates to stretched exponential
coefficient decay. Includes the test with the time twist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Filter
open scoped Topology

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

def sixth : Damping where
  d k := (k:ℝ) ^ (1/6:ℝ)
  zero := by norm_num
  subadd m n := by
    rw [Nat.cast_add]
    exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)

def quarter (c : ℝ) (hc : 0 < c) : Damping where
  d k := c * (k:ℝ) ^ (1/4:ℝ)
  zero := by norm_num
  subadd m n := by
    rw [Nat.cast_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)

lemma pay_sixth (n : ℕ) (c : ℝ) (hc : 0 < c) :
    sixth.d n ≤ (quarter c hc).d n + c⁻¹ ^ 2 := by
  dsimp [sixth,quarter]
  rw [show (1/6:ℝ) = 1/12 * ((2:ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by positivity),
    show (1/4:ℝ) = 1/12 * ((3:ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  set x := (n:ℝ) ^ (1/12:ℝ)
  have hx : 0 ≤ x := by positivity
  rcases le_total x c⁻¹ with h|h
  · exact (pow_le_pow_left₀ hx h 2).trans (le_add_of_nonneg_left (by positivity))
  · nlinarith [mul_nonneg (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ hc).mp h)) (sq_nonneg x),
      sq_nonneg c⁻¹]

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {I : Type*} {X Y : I → C} {u l h w : I → ℝ} {F : ∀ i, Series (X i) (Y i)}

lemma of_quarter {c : ℝ} {hc : 0 < c}
    (h : (quarter c hc).Test u w F) : sixth.Test u w F :=
  h.weight.of_le_add (p := fun _ => c⁻¹ ^ 2) (by growth_bound) (fun p => by
    linarith [pay_sixth p.2 c hc])

variable [Linear ℝ C] [CostLinear ℝ C]

lemma pm_quarter (hf : PMWeight u l h w F) (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hl : ∀ i, a ≤ l i) :
    (quarter (speed (r*a)) (speed_pos (mul_pos hr ha))).Test u
      (fun i => 3*r*h i + w i) (fun i => subst r (F i)) := by
  let p (x : I × ℕ) := |u x.1| + ell x.2
  have ht := (hf.reindex (fun x : I × ℕ => x.1)).mono (v := p) (by unfold p; growth_bound)
  let v (x : I × ℕ) := 3*r*h x.1 + 2 - speed (r*a)*(x.2:ℝ)^(1/4:ℝ)
  refine Damping.Test.iff.mpr ((ht.test_bound (p := fun x => q r x.2) (v := v) ?_ ?_).of_le_add
    (p := fun _ => 2) (by growth_bound) (fun x => by dsimp [v,quarter]; linarith))
  · intro x t ht
    refine (decay a r ha hr x.2 t ((hl _).trans ht.1)).trans ?_
    dsimp [v]; gcongr; exact ht.2
  · have hn : Moderate p (fun x => x.2) := by unfold p; growth_bound
    exact hn.of_le fun x => by simpa using degree_q r x.2

lemma pm_subst (hf : PMWeight u l h w F) (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hl : ∀ i, a ≤ l i) (hh : Poly u h) :
    sixth.Test u w (fun i => subst r (F i)) :=
  WSys.Good.of_le_add (of_quarter (pm_quarter hf a r ha hr hl))
    (p := fun i => 3*r*h i) (by growth_bound) (fun _ => (add_comm ..).le)

lemma pm_tilt (hf : PMWeight u l h w F) (b δ : ℝ)
    (hd : 0 < δ) (hl : ∀ i, b+δ ≤ l i) (hh : Poly u h) :
    sixth.Test u w (fun i => tilt b (F i)) :=
  pm_subst ((hf.comp (PMWeight.time (fun _ => -b))).of_le (fun _ => (add_zero _).le)) δ 1 hd
    zero_lt_one (fun i => by linarith [hl i]) (by growth_bound)

lemma tilt_static (u : I → ℝ) (X : I → C) (t : I → ℝ)
    (a : ℝ) (ha : 0 < a) (ht : ∀ i, a ≤ t i) :
    sixth.Test u (fun i => 3*t i) (fun i => tilt (-(t i)) (𝟙 (Formal.of (X i)))) := by
  simpa [tilt] using of_quarter (pm_quarter (PMWeight.time (A:=X) (u:=u) t)
    a 1 ha zero_lt_one ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart
