module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Stamps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Dither
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.P1
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Decoder: packet moments

The dither argument of Cp5 uses smoothness under a shift, on a longer
than tile scale, with negligible errors. We certify it as follows.
As a function of shift the value has a polynomial germ:
coefficient of degree j gains jι in cost; remainder gains rι, with
r the truncation order. We can always take the interpolation polynomial
on nodes 0 through r−1. This makes closure under sums and integrals
easy.

We prove the differential approximation formula `PacketOK.accurate`
given such germs on individual packet responses. Filter the bits,
recenter the sums, then Taylor expand.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Ultra CPU Param Finset
open scoped ComplexConjugate

/-! ## Short-shift germs -/

section
def nodes : Hy (Finset ℕ) := range cpOrder

theorem rpos [UIdx] : 0 < cpOrder := giant_pos _

@[simp] theorem mem_nodes [UIdx] {i} : i ∈ nodes ↔ i < cpOrder := mem_range

theorem std_cp : Std YY cpOrder := by upar

theorem std_nodes : Std YY nodes := std_cp.map range

lemma node_std {i : Hy ℕ} (hi : Ev (i ∈ nodes)) : Std YY i :=
  std_cp.of_le (hi.mono fun hi => (mem_nodes.mp hi).le)

section

variable [UIdx]

/-- Weights extracting polynomial coefficients. -/
def weight (i j : ℕ) : ℝ := Stab.Laser.P1.cw (cpOrder-1) i j

def coeff (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ nodes, (weight i j : ℂ) * f i

def series (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ nodes, c j * (x : ℂ) ^ j

theorem coeff_series (c : ℕ → ℂ) {j} (hj : j ∈ nodes) :
    coeff (series c) j = c j := by
  have h : j ≤ cpOrder - 1 := Nat.le_pred_of_lt (mem_nodes.mp hj)
  simpa only [coeff, series, weight, nodes, Stab.Laser.P1.coef, ite_eq_left h,
    Nat.sub_add_cancel rpos, Complex.real_smul, Complex.ofReal_pow, mul_comm]
    using Stab.Laser.P1.coef_series (d := cpOrder-1) c j

theorem coeff_const (x : ℂ) {j} (hj : j ∈ nodes) :
    coeff (fun _ => x) j = if j = 0 then x else 0 := by
  let c : ℕ → ℂ := fun i => if i = 0 then x else 0
  have e : series c = fun _ => x := by
    funext t
    simp only [c, series, ite_mul, zero_mul, sum_ite_eq', mem_nodes, ite_eq_left rpos,
      pow_zero, mul_one]
  rw [← e, coeff_series _ hj]

end

theorem std_weight : Std YY weight := std_cp.map (fun n => Stab.Laser.P1.cw (n-1))

variable [Scale] {a b : Hy ℝ} {c d : Hy (ℕ → ℂ)} {f g : Hy (ℝ → ℂ)}

/-- Base cost a plus gain for each degree. -/
def Germ (a : Hy ℝ) (f : Hy (ℝ → ℂ)) : Prop :=
  (∀ j : Hy ℕ, Ev (j ∈ nodes) → Cost (a + j * ι) (coeff f j)) ∧
  (∀ s : Hy ℝ, Cost 0 s → Cost (a + cpOrder * ι) (f s - series (coeff f) s))

theorem node_cost {i : Hy ℕ} (hi : Ev (i ∈ nodes)) : Cost (E := ℝ) 0 ↑i :=
  .std ((node_std hi).map Nat.cast)

theorem weight_cost {i j : Hy ℕ} (hi : Ev (i ∈ nodes)) (hj : Ev (j ∈ nodes)) :
    Cost 0 (weight i j) :=
  .std ((std_weight.app (node_std hi)).app (node_std hj))

theorem coeff_cost (h : ∀ i : Hy ℕ, Ev (i ∈ nodes) → Cost a (f i))
    {j : Hy ℕ} (hj : Ev (j ∈ nodes)) :
    Cost a (coeff f j) :=
  .sum std_nodes (fun i hi => (weight_cost hi hj).ofReal.mul_left (h i hi))

theorem coeff_diff (h : ∀ i : Hy ℕ, Ev (i ∈ nodes) → Cost a (f i - g i))
    {j : Hy ℕ} (hj : Ev (j ∈ nodes)) :
    Cost a (coeff f j - coeff g j) :=
  .sum_diff std_nodes (fun i hi =>
    ((weight_cost hi hj).ofReal.mul_left (h i hi)).congr (.of_forall (mul_sub ..)))

theorem series_cost (h : ∀ j : Hy ℕ, Ev (j ∈ nodes) → Cost a (c j))
    {s : Hy ℝ} (hs : Cost 0 s) :
    Cost a (series c s) :=
  .sum std_nodes (fun j hj => (h j hj).mul_right (hs.ofReal.pow_zero_cost (node_std hj)))

theorem series_diff (h : ∀ j : Hy ℕ, Ev (j ∈ nodes) → Cost a (c j - d j))
    {s : Hy ℝ} (hs : Cost 0 s) :
    Cost a (series c s - series d s) :=
  .sum_diff std_nodes (fun j hj =>
    ((h j hj).mul_right (hs.ofReal.pow_zero_cost (node_std hj))).congr (.of_forall (sub_mul ..)))

omit [Scale] in
lemma gain_mono {i j : Hy ℕ} (h : Ev (i ≤ j)) : Ev (a + i * ι ≤ a + j * ι) := by
  filter_upwards [h, show Ev (0 ≤ ι) from by upar] with _ e p
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) p)

omit [Scale] in
lemma le_gain {i : Hy ℕ} : Ev (a ≤ a + i * ι) := by
  simpa only [Nat.cast_zero, zero_mul, add_zero] using
    gain_mono (a := a) (.of_forall (Nat.zero_le i))

namespace Germ
open scoped Ultra.LocalTactic

variable [Fact Scale.Ok]

/-- To establish the germ, one may use any approximating polynomial. -/
theorem of_series (hc : ∀ j : Hy ℕ, Ev (j ∈ nodes) → Cost (a + j * ι) (c j))
    (hf : ∀ s : Hy ℝ, Cost 0 s → Cost (a + cpOrder * ι) (f s - series c s)) :
    Germ a f := by
  have hd (j : Hy ℕ) (hj : Ev (j ∈ nodes)) :
      Cost (a + cpOrder * ι) (coeff f j - c j) :=
    (coeff_diff (f := f) (g := series c) (fun _ hi => hf _ (node_cost hi)) hj).congr
      (hj.mono fun hj => congrArg _ (coeff_series _ hj))
  exact ⟨fun j hj => (hc j hj).of_diff
      ((hd j hj).mono (gain_mono (hj.mono fun hj => (mem_nodes.mp hj).le))),
    fun s hs => (hf s hs).tri (series_diff hd hs).symm⟩

theorem of_small (hf : ∀ s : Hy ℝ, Cost 0 s → Cost (a + cpOrder * ι) (f s)) :
    Germ a f :=
  of_series (c := fun _ => 0) (fun _ _ => .zero)
    (fun s hs => (hf s hs).sub (series_cost (fun _ _ => .zero) hs))

theorem close (hf : Germ a f)
    (h : ∀ s : Hy ℝ, Cost 0 s → Cost (a + cpOrder * ι) (g s - f s)) :
    Germ a g :=
  of_series hf.1 (fun s hs => (h s hs).tri (hf.2 s hs))

theorem of_eq (hf : Germ a f)
    (h : ∀ s : Hy ℝ, Cost 0 s → Ev (g s = f s)) : Germ a g :=
  hf.close (fun s hs => .diff_of_eq (h s hs))

theorem mono (hf : Germ a f) (h : Ev (b ≤ a)) : Germ b f :=
  ⟨fun j hj => (hf.1 j hj).mono (h.mono fun e => add_le_add e le_rfl),
    fun s hs => (hf.2 s hs).mono (h.mono fun e => add_le_add e le_rfl)⟩

theorem cost_series (hf : Germ a f) {s : Hy ℝ} (hs : Cost 0 s) :
    Cost a (series (coeff f) s) :=
  series_cost (fun j hj => (hf.1 j hj).mono le_gain) hs

theorem cost (hf : Germ a f) {s : Hy ℝ} (hs : Cost 0 s) : Cost a (f s) :=
  (hf.cost_series hs).of_diff ((hf.2 s hs).mono le_gain)

omit [Fact Scale.Ok] in
/-- If zero on nodes, small everywhere. -/
theorem vanish (hf : Germ a f)
    (h : ∀ i : Hy ℕ, Ev (i ∈ nodes) → Cost (a + cpOrder * ι) (f i))
    {s : Hy ℝ} (hs : Cost 0 s) :
    Cost (a + cpOrder * ι) (f s) :=
  (series_cost (fun _ hj => coeff_cost h hj) hs).of_diff (hf.2 s hs)

theorem zero : Germ a (fun _ => 0) := of_small (fun _ _ => .zero)

/-! ## Algebra -/

theorem add (hf : Germ a f) (hg : Germ a g) : Germ a (fun s => f s + g s) :=
  of_series (c := coeff f + coeff g) (fun j hj => (hf.1 j hj).add (hg.1 j hj))
    (fun s hs => ((hf.2 s hs).add (hg.2 s hs)).congr (.of_forall (by
      intro
      simp only [series, Pi.add_apply, add_mul, sum_add_distrib, add_sub_add_comm])))

theorem «conj» (hf : Germ a f) : Germ a (fun s => conj (f s)) :=
  of_series (c := fun j => conj (coeff f j)) (fun j hj => (hf.1 j hj).conj)
    (fun s hs => (hf.2 s hs).conj.congr (.of_forall (by
      intro
      simp only [series, map_sub, map_sum, map_mul, map_pow, Complex.conj_ofReal])))

theorem sum_big {α : Type*} {S : Hy (Finset α)} {f : Hy (α → ℝ → ℂ)}
    (hc : Cost (E := ℝ) a ↑S.card)
    (hf : ∀ i : Hy α, Ev (i ∈ S) → Germ b (f i)) :
    Germ (a+b) (fun s => ∑ i ∈ S, f i s) := by
  refine of_series (c := fun j => ∑ i ∈ S, coeff (f i) j) (fun j hj => ?_) (fun s hs => ?_)
  · simp only [add_assoc]
    exact .sum_big hc (fun i hi => (hf i hi).1 j hj)
  · simp only [add_assoc, series, sum_mul]
    conv => arg 2; ext; rhs; rw [sum_comm]
    exact .sum_big_diff hc (fun i hi => (hf i hi).2 s hs)

theorem sum {α : Type*} {S : Hy (Finset α)} {f : Hy (α → ℝ → ℂ)}
    (hS : Std YY S)
    (hf : ∀ i : Hy α, Ev (i ∈ S) → Germ a (f i)) :
    Germ a (fun s => ∑ i ∈ S, f i s) := by
  simpa only [zero_add] using sum_big (.std (hS.map (fun S => (S.card : ℝ)))) hf

theorem monomial {n : Hy ℕ} {x : Hy ℂ} (hn : Std YY n)
    (hx : Cost (a + n * ι) x) :
    Germ a (fun s => x * (s : ℂ)^n) := by
  by_cases h : Ev (n < cpOrder)
  · refine of_series (c := fun j => if j = n then x else 0)
      (fun j _ => ?_) (fun s _ => .diff_of_eq ?_)
    · by_cases e : Ev (j = n)
      · exact (hx.mono (gain_mono (e.mono le_of_eq))).of_eq (e.mono fun h => ite_eq_left h)
      · exact .of_zero ((ev_not.mpr e).mono fun h => ite_eq_right h)
    · filter_upwards [h] with _ h
      simp only [series, ite_mul, zero_mul, sum_ite_eq', mem_nodes, ite_eq_left h]
  · exact of_small (fun _ hs => (hx.mul_right (hs.ofReal.pow_zero_cost hn)).mono
      (gain_mono ((ev_not.mpr h).mono le_of_not_gt)))

theorem const {x : Hy ℂ} (hx : Cost a x) : Germ a (fun _ => x) := by
  have hx' : Cost (a + (0:ℕ) * ι) x := by simpa only [Nat.cast_zero, zero_mul, add_zero]
  simpa only [pow_zero, mul_one] using monomial (.const 0) hx'

theorem affine {x y : Hy ℂ} (hx : Cost 0 x) (hy : Cost ι y) :
    Germ 0 (fun s => x + y * s) := by
  have hy' : Cost (0 + (1:ℕ) * ι) y := by simpa only [Nat.cast_one, one_mul, zero_add]
  simpa only [pow_one] using (const hx).add (monomial (.const 1) hy')

private theorem mul_app (hf : Germ a f) (hg : Germ b g) :
    Germ (a+b) (fun s => series (coeff f) s * series (coeff g) s) := by
  simp only [series, sum_mul]
  simp only [mul_sum]
  refine sum std_nodes (fun i hi => sum std_nodes (fun j hj => ?_))
  have hc : Cost (a+b+(i+j : ℕ)*ι) (coeff f i * coeff g j) :=
    ((hf.1 i hi).mul (hg.1 j hj)).mono (.of_forall (by
      intro
      rw [Nat.cast_add, add_mul, add_add_add_comm]))
  refine (monomial ((node_std hi).map₂ (node_std hj) (·+·)) hc).of_eq
    (fun _ _ => .of_forall ?_)
  intro
  rw [pow_add, mul_mul_mul_comm]

theorem mul (hf : Germ a f) (hg : Germ b g) :
    Germ (a+b) (fun s => f s * g s) := by
  refine (hf.mul_app hg).close (fun s hs => ?_)
  refine Cost.tri (y := f s * series (coeff g) s) ?_ ?_
  · simp only [add_assoc, ← mul_sub]
    exact (hf.cost hs).mul (hg.2 s hs)
  · simp only [← sub_mul]
    exact ((hf.2 s hs).mul (hg.cost_series hs)).mono
      (.of_forall (add_right_comm .. |>.le))

theorem mul_left (hf : Germ 0 f) (hg : Germ b g) :
    Germ b (fun s => f s * g s) := by
  simpa only [zero_add] using hf.mul hg

theorem mul_right (hf : Germ a f) (hg : Germ 0 g) :
    Germ a (fun s => f s * g s) := by
  simpa only [add_zero] using hf.mul hg

theorem neg (hf : Germ a f) : Germ a (fun s => -f s) := by
  simpa only [neg_one_mul] using (const (.const (-1))).mul_left hf

theorem sub (hf : Germ a f) (hg : Germ a g) : Germ a (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Germ 0 f) {n : Hy ℕ} (hn : Std YY n) :
    Germ 0 (fun s => f s ^ n) := by
  let P (i : Hy ℕ) : Prop := Germ 0 (fun s => f s ^ i)
  have hl : Local YY P := by show_local
  refine hl.induction ?_ ?_ n hn
  · simp only [P, pow_zero]
    exact const (.const _)
  · intro i _ h
    unfold P at *
    simpa only [pow_succ] using h.mul_left hf

end Germ

/-! ## Germs under integration -/

section

open MeasureTheory

variable {k : Hy (ℝ → ℂ)}

lemma integral_cost (hk : Ev (Integrable k))
    (hw : Cost 0 (∫ x, ‖k x‖))
    (hf : ∀ x : Hy ℝ, Ev (k x ≠ 0) → Cost a (f x)) :
    Cost a (∫ x, k x * f x) := by
  refine (Budget.Bound.norm_integral_weight (a := hh ^ a)
    (g := fun x => ‖k x‖) (hk.mono Integrable.norm) (fun x => ?_)).trans ?_
  · by_cases he : Ev (k x = 0)
    · exact Budget.Bound.trans (.of_ev_eq (he.mono fun he => by rw [he, zero_mul, norm_zero])) .zero
    · simpa only [norm_mul] using (Budget.Bound.refl ‖k x‖).mul (hf x (ev_not.mpr he)).bound
  · simpa only [abs_norm] using hw.real_one.mul_left (.refl (hh ^ a))

omit [Scale] in
private lemma integral_series [UIdx] {k : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {s : ℝ}
    (h : ∀ i ∈ nodes, Integrable (fun x => k x * F i x))
    (g : Integrable (fun x => k x * F s x)) :
    (∫ x, k x * F s x) - series (fun j => ∫ x, k x * coeff (fun s => F s x) j) s =
      ∫ x, k x * (F s x - series (coeff (fun r => F r x)) s) := by
  have hc (j) : Integrable (fun x => k x * coeff (fun r => F r x) j) := by
    simp only [coeff, mul_sum]
    refine integrable_finsetSum _ (fun i hi => ?_)
    simpa only [mul_left_comm] using (h i hi).const_mul (weight i j : ℂ)
  simp only [series, mul_sub, mul_sum, ← mul_assoc]
  have hd := fun j (_ : j ∈ nodes) => (hc j).mul_const ((s : ℂ)^j)
  rw [integral_sub g (integrable_finsetSum _ hd), integral_finsetSum _ hd]
  simp only [integral_mul_const]

theorem Germ.integral [Fact Scale.Ok] {F : Hy (ℝ → ℝ → ℂ)}
    (hk : Ev (Integrable k))
    (hw : Cost 0 (∫ x, ‖k x‖))
    (hi : ∀ s : Hy ℝ, Cost 0 s → Ev (Integrable (fun x => k x * F s x)))
    (hf : ∀ x : Hy ℝ, Ev (k x ≠ 0) → Germ a (fun s => F s x)) :
    Germ a (fun s => ∫ x, k x * F s x) := by
  have hn : Ev (∀ i ∈ nodes, Integrable (fun x => k x * F i x)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hn => hi _ (node_cost hn)
  refine of_series (c := fun j => ∫ x, k x * coeff (fun r => F r x) j)
    (fun j hj => integral_cost hk hw (fun x hx => (hf x hx).1 _ hj)) (fun s hs => ?_)
  exact (integral_cost hk hw (f := fun x => F s x - series (coeff (fun r => F r x)) s)
      (fun x hx => (hf x hx).2 _ hs)).of_eq
    ((hn.and (hi _ hs)).mono fun g => integral_series g.1 g.2)

end

/-! ## Taylor estimates -/

/-- Scaled derivatives (without factorial). -/
def jet (H : ℝ) (f : ℝ → ℂ) (q : ℝ) (j : ℕ) : ℂ :=
  (H : ℂ)^j * iteratedDeriv j f q

/-- Divided power. -/
def dp (j : ℕ) (t : ℝ) : ℂ := (j.factorial : ℂ)⁻¹ * (t : ℂ)^j

def expand [UIdx] (H : ℝ) (f : ℝ → ℂ) (q d : ℝ) : ℂ :=
  ∑ j ∈ nodes, dp j (d/H) * jet H f q j

omit [Scale] in
private theorem expand_rem [UIdx] {H : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ cpOrder f)
    (hH : H ≠ 0) (q d : ℝ) :
    f (q+d) - expand H f q d =
      ∫ t in (0:ℝ)..1, dp (cpOrder-1) (1-t) *
        ((↑(d/H) : ℂ)^cpOrder * jet H f (q+d*t) cpOrder) := by
  let F (t) := f (q+d*t)
  let S := Set.uIcc (0:ℝ) 1
  have hF : ContDiff ℝ cpOrder F :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd {j : ℕ} (hj : j ≤ cpOrder) {t} (ht : t ∈ S) :
      iteratedDerivWithin j F S t = (↑(d/H) : ℂ)^j * jet H f (q+d*t) j := by
    have hj' : (j : WithTop ℕ∞) ≤ cpOrder := by exact_mod_cast hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hF.of_le hj').contDiffAt ht]
    have he : ContDiff ℝ j (fun t => f (q+t)) :=
      (hf.of_le hj').comp (contDiff_const.add contDiff_id)
    refine (congrFun (iteratedDeriv_comp_const_smul he d) t).trans ?_
    rw [iteratedDeriv_comp_const_add, Complex.real_smul, Complex.ofReal_pow, jet, ← mul_assoc,
      ← mul_pow, ← Complex.ofReal_mul, div_mul_cancel₀ _ hH]
  have he : taylorWithinEval F (cpOrder-1) S 0 1 = expand H f q d := by
    rw [taylor_within_apply, Nat.sub_add_cancel rpos]
    refine sum_congr rfl (fun j hj => ?_)
    rw [hd (mem_range.mp hj).le Set.left_mem_uIcc, mul_zero, add_zero, sub_zero, one_pow, mul_one,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, dp, mul_assoc]
  rw [← he, show f (q+d) = F 1 by simp only [F, mul_one],
    taylor_integral_remainder (by rw [Nat.sub_add_cancel rpos]; exact hF.contDiffOn)]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Nat.sub_add_cancel rpos, hd le_rfl ht, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow, dp]

structure Smooth (a H : Hy ℝ) (f : Hy (ℝ → ℂ)) : Prop where
  pos : Ev (0 < H)
  diff : Ev (ContDiff ℝ cpOrder f)
  bound (j : Hy ℕ) (hj : Ev (j ≤ cpOrder)) (q : Hy ℝ) : Cost a (jet H f q j)

lemma dp_unit {j : Hy ℕ} (hj : Std YY j) {t : Hy ℝ} (ht : Cost 0 t) :
    Cost 0 (dp j t) :=
  (Cost.std (hj.map (fun j => (j.factorial : ℂ)⁻¹))).mul_left (ht.ofReal.pow_zero_cost hj)

variable [Fact Scale.Ok] {H : Hy ℝ}

lemma dp_gain {j : Hy ℕ} (hj : Std YY j) {t : Hy ℝ} (ht : Cost ι t) :
    Cost (j * ι) (dp j t) :=
  (Cost.std (hj.map (fun j => (j.factorial : ℂ)⁻¹))).mul_left
    ((ht.ofReal.pow hj).mono (.of_forall (mul_comm .. |>.le)))

theorem Smooth.taylor (h : Smooth a H f) (q : Hy ℝ) {d : Hy ℝ} (hd : Cost ι (d/H)) :
    Cost (a + cpOrder * ι) (f (q+d) - expand H f q d) := by
  refine Cost.of_eq ?_ ((h.diff.and h.pos).mono fun g => expand_rem g.1 g.2.ne' q d)
  refine Cost.intervalIntegral (fun t ht => ?_)
  simp only [sub_zero, abs_one, one_mul]
  have hb : Cost 0 (1-t) := (Cost.const 1).of_le (by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one] using ht.mono fun ht =>
      Set.abs_sub_right_of_mem_uIcc (Set.uIoc_subset_uIcc ht))
  refine ((dp_unit (std_cp.map (·-1)) hb).mul_left ?_).norm
  exact ((hd.ofReal.pow std_cp).mul (h.bound _ (.of_forall le_rfl) _)).mono
    (.of_forall (by intro; rw [mul_comm, add_comm]))

theorem Smooth.germ (h : Smooth a H f) (q : Hy ℝ) {d : Hy ℝ} (hd : Cost ι (d/H)) :
    Germ a (fun s => f (q + d*s)) := by
  refine .of_series (c := fun j => dp j (d/H) * jet H f q j) (fun j hj => ?_) (fun s hs => ?_)
  · exact ((dp_gain (node_std hj) hd).mul
      (h.bound _ (hj.mono fun hj => (mem_nodes.mp hj).le) _)).mono (.of_forall (add_comm .. |>.le))
  · refine (h.taylor q (d := d*s)
      ((hd.mul_right hs).of_eq (.of_forall (mul_div_right_comm ..)))).congr (.of_forall ?_)
    intro
    refine congrArg _ (sum_congr rfl (fun j _ => ?_))
    rw [dp, mul_div_right_comm, Complex.ofReal_mul, mul_pow, ← mul_assoc, mul_right_comm]
    rfl

end

/-! ## Packet moments -/

open Cal

abbrev Packet := ℝ → ℝ → ℂ

/-- Sublattice index and phase. -/
def idx (u : Fin 4) (k : ℤ) : ℤ := u.val + 4*k

def phase (u : Fin 4) : ℂ := Complex.I ^ u.val

section

variable [UIdx]

def pitch (y : ℕ) : ℝ := 4 * grid.width y

def step (y : ℕ) (k : ℤ) : ℝ := pitch y * k

variable [Device]

def rad (y : ℕ) : ℝ := cal.h y ^ β

def reach (y : ℕ) : ℕ := cal.base y ^ 256

def lattice (y : ℕ) : Finset ℤ := Icc (-reach y) (reach y)

/-- Response to bits, assembled from modulated packets. -/
def response (y : ℕ) (D : Packet) (bits : ℤ → Bool) (q : ℝ) : ℂ :=
  ∑ u : Fin 4, phase u * ∑ k ∈ lattice y,
    D q (grid.point y (idx u k)) * (bits (idx u k)).toNat

def center (y : ℕ) (D : Packet) (g : ℝ → ℂ) (q : ℝ) : ℂ :=
  ∑ k ∈ lattice y, 0.04 * D q (q + step y k) * g (q + step y k)

def pMoment (y : ℕ) (D : Packet) (q : ℝ) (j : ℕ) : ℂ :=
  ∑ k ∈ lattice y, 0.04 * D q (q + step y k) * dp j (step y k / Hg y)

/-- Coefficient of t^i multiplying the scaled derivative j of the payload. -/
def pCoeff (y : ℕ) (D : Packet) (i j : ℕ) : ℂ :=
  coeff (fun t => pMoment y D (1 + rad y * t) j) i

lemma reach_eq (y : ℕ) : (reach y : ℝ) = (cal.h y)⁻¹ := by
  rw [reach, Nat.cast_pow, Calendar.h, inv_inv, Calendar.H]

end

/-! ## Lattice arithmetic -/

theorem idx_unique (i : ℤ) :
    ∃ u k, idx u k = i ∧ ∀ v l, idx v l = i → v = u ∧ l = k := by
  unfold idx
  refine ⟨⟨(i%4).toNat, by omega⟩, i/4, ?_, fun v l e => ⟨Fin.ext ?_, ?_⟩⟩
  · simp only; omega
  · simp only; omega
  · omega

theorem phase_idx (u k) : Complex.I ^ idx u k = phase u := by
  rw [idx, zpow_add₀ Complex.I_ne_zero, zpow_mul, zpow_natCast, zpow_ofNat,
    Complex.I_pow_four, one_zpow, mul_one, phase]

theorem point_idx [UIdx] (y u k) :
    grid.point y (idx u k) = grid.point y u.val + step y k := by
  rw [idx, grid.point_add, Int.cast_mul, Int.cast_ofNat, mul_right_comm, step, pitch]

theorem point_idx_add [UIdx] (y u k) (j : ℕ) :
    grid.point y (idx u k) + pitch y * j = grid.point y (idx u (k+j)) := by
  rw [point_idx, point_idx, step, step, Int.cast_add, Int.cast_natCast, mul_add, add_assoc]

private theorem abs_phase (u) : ‖phase u‖ = 1 := by
  rw [phase, norm_pow, Complex.norm_I, one_pow]

theorem phase_cost [Scale] (u : Hy (Fin 4)) : Cost 0 (phase u) :=
  .of_one (.of_ev_eq (.of_forall (abs_phase _)))

section
variable [Scale] [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma exactH {a : Hy ℝ} (ha : Std YY a) : ExactCost a (cal.h y ^ a) :=
  ⟨.of_forall (Real.rpow_pos_of_pos (cal.h_pos _) _),
    (hy.same_rpow ha).1.mono level_le_sub, (hy.same_rpow ha).2.mono level_le_sub⟩

lemma exactRad : ExactCost β (rad y) := exactH hy (by upar)

lemma exactWidth : ExactCost (1-σT) (grid.width y) :=
  (exactH hy (by upar)).of_eq (grid_width.all y)

lemma exactRadius : ExactCost eR (grid.radius y) :=
  (exactH hy (by upar)).of_eq (grid_radius.all y)

lemma exactHg : ExactCost (1-0.82*δ) (Hg y) := exactH hy (by upar)

lemma exactReach : ExactCost (-1) ↑(reach y) := by
  simp only [reach_eq, ← Real.rpow_neg_one]
  exact exactH hy (.const _)

variable [Fact Scale.Ok]

lemma exactPitch : ExactCost (1-σT) (pitch y) := by
  simpa only [pitch, zero_add] using
    (ExactCost.const (x := 4) (by norm_num)).mul (exactWidth hy)

lemma lattice_card : Cost (E := ℝ) (-1) ↑(lattice y).card := by
  have h := (exactReach hy).cost
  refine ((h.add ((Cost.const 1).mono (by upar))).add h).of_eq (.of_forall ?_)
  intro
  rw [lattice, Int.card_Icc]
  norm_cast
  omega

lemma lattice_mem {k : Hy ℤ} (hk : Cost 0 (step y k)) :
    Ev (k ∈ lattice y) := by
  have h : Cost (E := ℝ) (0-(1-σT)) ↑k :=
    (hk.div (exactPitch hy)).of_eq ((exactPitch hy).pos.mono fun hp =>
      (mul_div_cancel_left₀ _ hp.ne').symm)
  filter_upwards [h.norm_lt (exactReach hy) (by upar) (by upar) (by upar)] with i h
  rw [lattice, mem_Icc, ← abs_le]
  rw [Real.norm_eq_abs] at h
  exact_mod_cast h.le

lemma point_u (u : Hy (Fin 4)) : Cost 0 (grid.point y u.val) := by
  have hu : Cost (E := ℝ) 0 ↑((u.val:ℤ)) := by
    simp only [Int.cast_natCast]
    refine (Cost.const (4 : ℝ)).of_le (.of_forall ?_)
    intro
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast u.isLt.le
  exact ((Cost.const _).sub ((exactRadius hy).cost.mono (by upar))).add
    (hu.mul_left ((exactWidth hy).cost.mono (by upar)))

end

/-! Reindexing: no boundary terms if the functions are supported in the lattice. -/

private theorem lattice_sum [UIdx] [Device] (y) {f g : ℤ → ℂ} (m : ℤ)
    (he : ∀ k, f k = g (k+m))
    (hf : ∀ k, f k ≠ 0 → k ∈ lattice y)
    (hg : ∀ k, g k ≠ 0 → k ∈ lattice y) :
    ∑ k ∈ lattice y, f k = ∑ k ∈ lattice y, g k := by
  rw [← finsum_eq_sum_of_support_subset f hf,
    ← finsum_eq_sum_of_support_subset g hg, funext he]
  exact finsum_comp_equiv (Equiv.addRight m)

theorem reindex [Device] [Scale] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
    {f g : Hy (ℤ → ℂ)} (m : Hy ℤ)
    (he : Ev (∀ k, f k = g (k+m)))
    (hf : ∀ k : Hy ℤ, Ev (f k ≠ 0) → Cost 0 (step y k))
    (hg : ∀ k : Hy ℤ, Ev (g k ≠ 0) → Cost 0 (step y k)) :
    Ev (∑ k ∈ lattice y, f k = ∑ k ∈ lattice y, g k) := by
  have h1 : Ev (∀ k, f k ≠ 0 → k ∈ lattice y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => lattice_mem hy (hf _ h)
  have h2 : Ev (∀ k, g k ≠ 0 → k ∈ lattice y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => lattice_mem hy (hg _ h)
  filter_upwards [he,h1,h2] with _ e a b using lattice_sum y m e a b

/-! ## Packet hypotheses -/

variable [Device] [Scale]

structure PacketOK (y : Hy ℕ) (D : Hy Packet) : Prop where
  cost (q x : Hy ℝ) : Cost 0 (D q x)
  inside (q x : Hy ℝ) (h : Ev (D q x ≠ 0)) : Ev (|x-1| < grid.radius y)
  narrow (q x : Hy ℝ) (h : Ev (D q x ≠ 0)) : Cost ι ((x-q) / Hg y)
  local_germ (q x : Hy ℝ) : Germ (-2) (fun s => D q (x + pitch y * s))
  diag_germ (x : Hy ℝ) : Germ (-2) (fun s => D (1 + rad y * s) (x + rad y * s))

namespace PacketOK

variable [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y) {D : Hy Packet} (P : PacketOK y D)
    {q x : Hy ℝ} {i j : Hy ℕ} {g : Hy (ℝ → ℂ)}

section
include hy P

lemma x_cost (h : Ev (D q x ≠ 0)) : Cost 0 x :=
  (Cost.const 1).of_diff (((exactRadius hy).cost.mono (by upar)).of_le
    ((P.inside q x h).mono le_of_lt))

lemma q_cost (h : Ev (D q x ≠ 0)) : Cost 0 q :=
  (P.x_cost hy h).of_diff (Cost.symm
    ((((P.narrow _ _ h).mul (exactHg hy).cost).mono (by upar)).congr
      ((exactHg hy).pos.mono fun hp => div_mul_cancel₀ _ hp.ne')))

omit [Fact Scale.Ok] hy in
lemma scaled {d : Hy ℝ} (h : Ev (D q (q+d) ≠ 0)) : Cost ι (d / Hg y) := by
  simpa only [add_sub_cancel_left] using P.narrow _ _ h

omit hy in
private lemma weighted_germ (hj : Ev (j ∈ nodes)) (d : Hy ℝ) :
    Germ (-2) (fun s =>
      0.04 * D (1 + rad y * s) (1 + rad y * s + d) * dp j (d / Hg y)) := by
  by_cases h : Cost ι (d / Hg y)
  · have G : Germ (-2) (fun s => D (1 + rad y * s) (1 + rad y * s + d)) :=
      (P.diag_germ (1+d)).of_eq (fun _ _ => .of_forall (congrArg _ (add_right_comm ..)))
    exact ((Germ.const (.const _)).mul_left G).mul_right
      (.const (dp_unit (node_std hj) (h.mono (by upar))))
  · refine Germ.zero.of_eq (fun s _ => ?_)
    have e : Ev (D (1 + rad y * s) (1 + rad y * s + d) = 0) :=
      not_not.mp fun e => h (P.scaled (ev_not.mpr e))
    filter_upwards [e] with _ e
    rw [e, mul_zero, zero_mul]

theorem moment_germ (hj : Ev (j ∈ nodes)) :
    Germ (-3) (fun s => pMoment y D (1 + rad y * s) j) := by
  refine Germ.mono (a := -1 + -2) ?_ (by upar)
  exact .sum_big (lattice_card hy) (fun _ _ => P.weighted_germ hj _)

end

/-! ## Centered response → differential formula -/

section
include hy

omit [Fact Scale.Ok] in
theorem smooth (hg : RequestOK y g) : Smooth 0 (Hg y) g := by
  refine ⟨(exactHg hy).pos, hg.1, fun j hj x => .of_one ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) (hg.2.2 j hj x)
  filter_upwards [(exactHg hy).pos] with _ p
  rw [jet, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg p.le]

omit [Fact Scale.Ok] in
private lemma at_jet (hg : RequestOK y g) (h : Ev (jet (Hg y) g q j ≠ 0)) :
    Cost 0 ((q-1)/rad y) := by
  refine (Cost.const 1).of_le ?_
  filter_upwards [hg.2.1, h, (exactRad hy).pos] with _ e n p
  rw [Real.norm_eq_abs, abs_div, abs_of_pos p, div_le_one p]
  by_contra! h
  have E : Filter.EventuallyEq (nhds q) g 0 := by
    filter_upwards [(continuous_id'.sub continuous_const).abs.continuousAt.eventually
      (lt_mem_nhds h)] with x hx using (e x).2 hx
  exact n (by simp [jet, E.iteratedDeriv_eq])

end

omit [Scale] [Fact Scale.Ok] in
private lemma diff_sum [UIdx] (y : ℕ) (D : Packet) (g) (q) :
    diffRead y g (pCoeff y D) q =
    ∑ j ∈ nodes, series (fun i => pCoeff y D i j) ((q-1)/rad y) * jet (Hg y) g q j := by
  rw [diffRead, sum_comm]
  simp only [series, sum_mul, nodes, rad, jet, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

omit [Scale] [Fact Scale.Ok] in
private lemma moment_sum [UIdx] (y : ℕ) (D : Packet) (g) (q) :
    ∑ j ∈ nodes, pMoment y D q j * jet (Hg y) g q j =
    ∑ k ∈ lattice y, 0.04 * D q (q + step y k) * expand (Hg y) g q (step y k) := by
  simp only [pMoment, expand, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

section
include hy P

theorem centered (hg : RequestOK y g) (q : Hy ℝ) :
    Cost (20 * (A:ℝ)) (center y D g q - diffRead y g (pCoeff y D) q) := by
  have S := smooth hy hg
  refine Cost.tri (y := ∑ j ∈ nodes, pMoment y D q j * jet (Hg y) g q j) ?_ ?_
  · simp only [center, moment_sum]
    refine (Cost.sum_big_diff (a := 0 + cpOrder * ι) (lattice_card hy)
      (fun k _ => ?_)).mono (by upar)
    simp only [← mul_sub]
    refine .of_full (fun h => ?_)
    exact ((Cost.const _).mul_left (P.cost ..)).mul_left
      (S.taylor q (P.scaled (h.mono fun h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2)))
  · simp only [diff_sum]
    refine Cost.sum_diff std_nodes (fun j hj => ?_)
    simp only [← sub_mul]
    refine .of_full (fun h => ?_)
    have ht := at_jet hy hg (h.mono fun h => (mul_ne_zero_iff.mp h).2)
    have c := (P.moment_germ hy hj).2 _ ht
    refine Cost.mul_right ((c.mono (by upar)).of_eq ?_)
      (S.bound _ (hj.mono fun hj => (mem_nodes.mp hj).le) _)
    filter_upwards [(exactRad hy).pos] with _ p
    rw [mul_div_cancel₀ _ p.ne', add_sub_cancel]
    rfl

end

end PacketOK

/-! ## Density response and recentering -/

def tone (u : Fin 4) (z : ℂ) : ℂ := density u.val z

omit [Scale] [Device] in
theorem density_idx (u k) (z) : (density (idx u k) z : ℂ) = tone u z := by
  have h : (-Complex.I)^(idx u k) = (-Complex.I)^(u.val : ℤ) := by
    rw [idx, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero), zpow_mul, zpow_ofNat,
      show (-Complex.I)^4 = 1 by rw [(by decide : Even 4).neg_pow, Complex.I_pow_four],
      one_zpow, mul_one]
  simp only [tone, density, h]

omit [Scale] [Device] in
theorem tone_eq (u) (z) :
    tone u z = 1/2 + ((0.01 * conj (phase u)) * z + (0.01 * phase u) * conj z) := by
  simp only [tone, density, phase, zpow_natCast, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, ← Complex.add_conj, map_pow,
    Complex.conj_I, map_mul, map_neg, neg_neg]
  rw [show conj (0.01:ℂ) = 0.01 by
    simpa only [Complex.ofReal_ofScientific] using Complex.conj_ofReal 0.01]

omit [Scale] [Device] in
theorem cancel (z : ℂ) :
    ∑ u, phase u * tone u z = 0.04 * z := by
  simp [tone_eq, Fin.sum_univ_four, phase]
  ring_nf
  rw [Complex.I_sq, Complex.I_pow_four]
  ring

def latticeSum [UIdx] (y : ℕ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ lattice y, F (x + step y k)

section
variable [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
  {F : Hy (ℝ → ℂ)}
  (hf : ∀ x : Hy ℝ, Ev (F x ≠ 0) → Cost 0 x)
  (hG : ∀ x : Hy ℝ, Germ (-2) (fun s => F (x + pitch y * s)))
  {x z : Hy ℝ}
include hy

include hf in
theorem latticeSum_eq (hx : Cost 0 x) (hz : Cost 0 z)
    {m : Hy ℤ} (e : Ev (x = z + step y m)) :
    Ev (latticeSum y F x = latticeSum y F z) := by
  refine reindex hy m ?_
    (fun _ h => ((hf _ h).sub hx).congr (.of_forall (add_sub_cancel_left ..)))
    (fun _ h => ((hf _ h).sub hz).congr (.of_forall (add_sub_cancel_left ..)))
  filter_upwards [e] with _ e k
  rw [e, add_assoc, add_comm k, step, step, step, Int.cast_add, mul_add]

include hG in
theorem latticeSum_germ (x : Hy ℝ) :
    Germ (-3) (fun s => latticeSum y F (x + pitch y * s)) := by
  refine Germ.mono (a := -1 + -2) ?_ (by upar)
  refine .sum_big (lattice_card hy) (fun k _ => (hG (x + step y k)).of_eq
    (fun _ _ => .of_forall (congrArg _ (add_right_comm ..))))

include hf hG in
theorem recenter (hx : Cost 0 x) (hz : Cost 0 z) :
    Cost (20 * (A:ℝ)) (latticeSum y F z - latticeSum y F x) := by
  let t : Hy ℝ := (z-x)/pitch y
  let s : Hy ℝ := Int.fract t
  have hs : Cost 0 s := (Cost.const 1).of_le (.of_forall
    ((abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le))
  have hp := exactPitch hy
  have c {s : Hy ℝ} (hs : Cost 0 s) : Cost 0 (x + pitch y * s) :=
    hx.add ((hp.cost.mul_right hs).mono (by upar))
  have e : Ev (latticeSum y F z = latticeSum y F (x + pitch y * s)) := by
    refine latticeSum_eq hy hf hz (c hs) (m := ⌊t⌋) ?_
    filter_upwards [hp.pos] with _ p
    dsimp [s, t]
    rw [step, add_assoc, ← mul_add, Int.fract_add_floor, mul_div_cancel₀ _ p.ne', add_sub_cancel]
  have G := latticeSum_germ hy hG x
  have C : Cost (-3) (latticeSum y F x) := by
    simpa only [mul_zero, add_zero] using G.cost (Cost.const 0)
  refine ((((G.sub (.const C)).vanish (fun i hi => ?_) hs).mono (by upar)).of_eq
    (e.mono fun e => congrArg (· - latticeSum y F x) e))
  exact .diff_of_eq (latticeSum_eq hy hf (c (node_cost hi)) hx (m := ↑i)
    (.of_forall (by intro; rw [step, Int.cast_natCast])))

end

def toneSum [UIdx] (y : ℕ) (D : Packet) (g : ℝ → ℂ) (q : ℝ) (u : Fin 4) (x : ℝ) : ℂ :=
  latticeSum y (fun z => D q z * tone u (g z)) x

omit [Scale] in
theorem toneSum_center [UIdx] (y D g q) :
    ∑ u, phase u * toneSum y D g q u q = center y D g q := by
  simp only [toneSum, latticeSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_comm (0.04 : ℂ), mul_assoc, ← cancel, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

namespace PacketOK

variable [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y) {D : Hy Packet} (P : PacketOK y D)
    {g : Hy (ℝ → ℂ)}

include hy in
theorem tone_germ (hg : RequestOK y g) (u : Hy (Fin 4)) (x : Hy ℝ) :
    Germ 0 (fun s => tone u (g (x + pitch y * s))) := by
  have G := (smooth hy hg).germ x (((exactPitch hy).cost.div (exactHg hy)).mono (by upar))
  have p := phase_cost u
  simp only [tone_eq]
  exact .add (.const (.const _)) (.add
    (.mul_left (.const (.mul_left (.const _) p.conj)) G)
    (.mul_left (.const (.mul_left (.const _) p)) G.conj))

include hy P in
theorem recenter_tone (hg : RequestOK y g) (q : Hy ℝ) (u : Hy (Fin 4)) :
    Cost (20 * (A:ℝ)) (toneSum y D g q u (grid.point y u.val) - toneSum y D g q u q) := by
  unfold toneSum
  by_cases hq : Cost 0 q
  · exact recenter hy (F := fun z => D q z * tone u (g z))
      (fun _ h => P.x_cost hy (h.mono fun h => (mul_ne_zero_iff.mp h).1))
      (fun x => (P.local_germ q x).mul_right (tone_germ hy hg u x)) hq (point_u hy u)
  · have e : Ev (∀ x, D q x = 0) :=
      ev_forall.mpr fun _ => not_not.mp fun h => hq (P.q_cost hy (ev_not.mpr h))
    refine Cost.diff_of_eq (e.mono ?_)
    intro _ e
    simp only [latticeSum, e, zero_mul]

end PacketOK

/-! ## Filtering -/

def filterDot (w : FilterShape) (F : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range w.n, (w.c j : ℂ) * F j

omit [Device] [Scale] in
lemma filter_zero [UIdx] {w : FilterShape} (h : w.Order cpOrder)
    (c : ℕ → ℂ) : filterDot w (fun j => series c j) = 0 := by
  simp only [filterDot, series, mul_sum, Complex.ofReal_natCast]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  simp only [mul_left_comm _ (c i), ← mul_sum]
  have e := congrArg Complex.ofReal (h i (mem_nodes.mp hi))
  push_cast at e
  rw [e, mul_zero]

omit [Device] in
lemma filter_cost [Fact Scale.Ok] {w : Hy FilterShape} (hw : Std YY w)
    (ho : Ev (w.Order cpOrder))
    {F : Hy (ℝ → ℂ)} (h : Germ (-2) F) :
    Cost (40 * (A:ℝ)) (filterDot w (fun j => F j)) := by
  have he : Ev (filterDot w (fun j => series (coeff F) j) = 0) :=
    ho.mono fun ho => filter_zero ho _
  refine (Cost.of_zero he).of_diff ?_
  refine Cost.sum_diff (hw.map (fun w => range w.n)) (fun j hj => ?_)
  have sj : Std YY j := (hw.map FilterShape.n).of_le (hj.mono fun hj => (mem_range.mp hj).le)
  simp only [← mul_sub]
  exact (Cost.std ((hw.map FilterShape.c).app sj)).ofReal.mul_left
    ((h.2 _ (.std (sj.map Nat.cast))).mono (by upar))

def residual (w : FilterShape) (e : ℤ → ℝ) (i : ℤ) : ℂ :=
  filterDot w (fun j => e (i - 4*j))

def subSum [UIdx] (y : ℕ) (D : Packet) (q : ℝ) (u : Fin 4) (b : ℤ → ℂ) : ℂ :=
  ∑ k ∈ lattice y, D q (grid.point y (idx u k)) * b (idx u k)

omit [Scale] in
private lemma swap [UIdx] (y : ℕ) (F : ℝ → ℂ) (u : Fin 4) (w : FilterShape) (e : ℤ → ℝ)
    (h : ∀ j ∈ range w.n,
      ∑ k ∈ lattice y, F (grid.point y (idx u k) + pitch y * j) * e (idx u k) =
      ∑ k ∈ lattice y, F (grid.point y (idx u k)) * e (idx u k - 4*j)) :
    ∑ k ∈ lattice y, F (grid.point y (idx u k)) * residual w e (idx u k) =
    ∑ k ∈ lattice y,
      filterDot w (fun j => F (grid.point y (idx u k) + pitch y * j)) * e (idx u k) := by
  simp only [residual, filterDot, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [mul_left_comm _ (w.c j : ℂ), ← mul_sum, h j hj]

namespace PacketOK

variable [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y) {D : Hy Packet} (P : PacketOK y D)
  (q : Hy ℝ) (u : Hy (Fin 4)) {w : Hy FilterShape}

include hy P

private lemma swap_index (e : Hy (ℤ → ℝ)) {j : Hy ℕ} (hj : Std YY j) :
    Ev (∑ k ∈ lattice y, D q (grid.point y (idx u k) + pitch y * j) * e (idx u k) =
        ∑ k ∈ lattice y, D q (grid.point y (idx u k)) * e (idx u k - 4*j)) := by
  have c {k : Hy ℤ} (h : Cost 0 (grid.point y (idx u k))) : Cost 0 (step y k) :=
    (h.sub (point_u hy u)).congr (.of_forall (by intro; rw [point_idx, add_sub_cancel_left]))
  have p : Cost 0 (pitch y * j) :=
    ((exactPitch hy).cost.mono (by upar)).mul_right (.std (hj.map Nat.cast))
  refine reindex hy j (.of_forall ?_) (fun k h => c ?_)
    (fun _ h => c (P.x_cost hy (h.mono fun h => (mul_ne_zero_iff.mp h).1)))
  · intro _ k
    rw [point_idx_add, show idx u (k + ↑j) - 4*j = idx u k by unfold idx; omega]
  · exact ((P.x_cost hy (h.mono fun h => (mul_ne_zero_iff.mp h).1)).sub p).congr
      (.of_forall (add_sub_cancel_right ..))

theorem residual_cost (hw : Std YY w) (ho : Ev (w.Order cpOrder))
    {e : Hy (ℤ → ℝ)} (he : Ev (∀ i, |e i| ≤ 1)) :
    Cost (20 * (A:ℝ)) (subSum y D q u (residual w e)) := by
  have hs : Ev (∀ j ∈ range w.n,
      ∑ k ∈ lattice y, D q (grid.point y (idx u k) + pitch y * j) * e (idx u k) =
      ∑ k ∈ lattice y, D q (grid.point y (idx u k)) * e (idx u k - 4*j)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj =>
      P.swap_index hy q u e ((hw.map FilterShape.n).of_le
        (hj.mono fun hj => (mem_range.mp hj).le))
  refine Cost.of_eq ?_ (hs.mono fun hs => swap y (D q) u w e hs)
  refine (Cost.sum_big (a := 40 * (A:ℝ)) (lattice_card hy) (fun k _ => ?_)).mono (by upar)
  exact (filter_cost hw ho (P.local_germ q (grid.point y (idx u k)))).mul_right
    ((Cost.const 1).of_le (he.mono fun he => he (idx u k))).ofReal

omit [Scale] [Device] [Fact Scale.Ok] hy P in
lemma valid_tile [UIdx] {y i}
    (h : |grid.point y i - 1| < grid.radius y) : 0 ≤ i ∧ i < grid.count y := by
  have ⟨r,l⟩ := abs_sub_lt_iff.mp h
  rw [← (grid.point_strictMono y).le_iff_le, ← (grid.point_strictMono y).lt_iff_lt,
    Grid.point_zero, Grid.point_count]
  exact ⟨(sub_lt_comm.mp l).le, sub_lt_iff_lt_add'.mp r⟩

variable {g : Hy (ℝ → ℂ)} {bits : Hy (ℤ → Bool)} (hw : Std YY w) (ho : Ev (w.Order cpOrder))
  (hd : Ev (w.Good grid y (cal.h y ^ (40 * (A:ℝ))) g bits))

include hw ho hd

theorem subSum_tone :
    Cost (20 * (A:ℝ)) (subSum y D q u (fun i => (bits i).toNat) -
      toneSum y D g q u (grid.point y u.val)) := by
  obtain ⟨e, he⟩ := ev_exists.mp hd
  refine (P.residual_cost hy q u hw ho he.left).of_diff ?_
  simp only [subSum, toneSum, latticeSum, ← point_idx, ← sum_sub_distrib, ← mul_sub]
  refine (Cost.sum_big (a := 40 * (A:ℝ)) (lattice_card hy) (fun k _ => ?_)).mono (by upar)
  refine .of_full fun h => (P.cost ..).mul_left ((exactH hy (by upar)).cost.of_le ?_)
  have hi := P.inside _ _ (h.mono fun h => (mul_ne_zero_iff.mp h).1)
  filter_upwards [he.right, hi] with _ he hi
  have H := he (idx u k) (valid_tile hi).1 (valid_tile hi).2
  rw [← density_idx u k, ← Complex.ofReal_natCast]
  simpa only [residual, filterDot, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using H

theorem accurate (hg : RequestOK y g) :
    Cost (20 * (A:ℝ)) (response y D bits q - diffRead y g (pCoeff y D) q) := by
  refine Cost.tri ?_ (P.centered hy hg q)
  simp only [← toneSum_center, response]
  refine .sum_diff (.const _) (fun u _ => ?_)
  simp only [← mul_sub]
  exact (phase_cost u).mul_left
    ((P.subSum_tone hy q u hw ho hd).tri (P.recenter_tone hy hg q u))

end PacketOK

/-! ## Bounds from fourth-tile tests

At interpolation nodes, `pMoment` is recovered (up to small error)
from the grid. Its total packet weight is controlled by cost bounds
on responses for arbitrary bits. We use recentering as above; this
way we don't need exact commensurability of scales.
-/

section
omit [Device]
variable {α : Type*} {S : Hy (Finset α)} {f : Hy (α → ℂ)}

/-- From subset bounds to a total variation bound. -/
private lemma subset_tv
    (h : ∀ b : Hy (α → Bool), Cost 0 (∑ k ∈ S, f k * (b k).toNat)) :
    Cost 0 (∑ k ∈ S, ‖f k‖) := by
  have r : Cost 0 (∑ k ∈ S, |(f k).re|) := by
    refine ((h (fun k => decide (0 ≤ (f k).re))).re.sub
      (h (fun k => decide (¬0 ≤ (f k).re))).re).of_eq (.of_forall ?_)
    intro
    rw [Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    by_cases p : 0 ≤ (f k).re
    · simp [p, abs_of_nonneg p]
    · simp [p, abs_of_neg (not_le.mp p)]
  have i : Cost 0 (∑ k ∈ S, |(f k).im|) := by
    refine ((h (fun k => decide (0 ≤ (f k).im))).im.sub
      (h (fun k => decide (¬0 ≤ (f k).im))).im).of_eq (.of_forall ?_)
    intro
    rw [Complex.im_sum, Complex.im_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    by_cases p : 0 ≤ (f k).im
    · simp [p, abs_of_nonneg p]
    · simp [p, abs_of_neg (not_le.mp p)]
  refine (r.add i).of_le (.of_forall ?_)
  intro
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)), ← sum_add_distrib]
  exact sum_le_sum (fun _ _ => Complex.norm_le_abs_re_add_abs_im _)

end

namespace PacketOK

variable [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y) {D : Hy Packet} (P : PacketOK y D)
  (hR : ∀ b : Hy (ℤ → Bool), Ev (BitsFit y b) → ∀ q : Hy ℝ, Cost 0 (response y D b q))
  {q : Hy ℝ} {i j : Hy ℕ}

private def subBits [UIdx] (y : ℕ) (b : ℤ → Bool) (i : ℤ) : Bool :=
  Stamps.fourth y i && b (i/4)

include P
omit [Fact Scale.Ok] in
private lemma subBits_eq (b : Hy (ℤ → Bool)) :
    Ev (response y D (subBits y b) q =
      ∑ k ∈ lattice y, D q (grid.point y (idx 0 k)) * (b k).toNat) := by
  have he : Ev (∀ i, D q (grid.point y i) ≠ 0 → 0 ≤ i ∧ i < grid.count y) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (P.inside _ _ hi).mono valid_tile
  filter_upwards [he] with _ he
  unfold response
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [phase, Fin.val_zero, pow_zero, one_mul]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : D q (grid.point y (idx 0 k)) = 0
    · rw [h, zero_mul, zero_mul]
    · have ei : idx 0 k % 4 = 0 := by simp [idx]
      have ek : idx 0 k / 4 = k := by simp [idx]
      have hf : Stamps.fourth y (idx 0 k) = true :=
        decide_eq_true ⟨(he _ h).1, (he _ h).2, ei⟩
      rw [subBits, hf, Bool.true_and, ek]
  · intro u _ hu
    refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
    have e : idx u k % 4 ≠ 0 := by unfold idx; omega
    simp [subBits, Stamps.fourth, e]

include hR in
omit [Fact Scale.Ok] in
theorem tv (q : Hy ℝ) :
    Cost 0 (∑ k ∈ lattice y, ‖D q (grid.point y (idx 0 k))‖) := by
  refine subset_tv fun b => (hR (subBits y b) (.of_forall ?_) q).congr (P.subBits_eq b)
  exact fun i h => Stamps.fourth_fit _ _ (Bool.and_eq_true _ _ |>.mp h).1

private def mass [UIdx] (y : ℕ) (D : Packet) (q : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  0.04 * D q x * dp j ((x-q)/Hg y)

include hy

private lemma mass_germ (hj : Ev (j ∈ nodes)) (x : Hy ℝ) :
    Germ (-2) (fun s => mass y D q j (x + pitch y * s)) := by
  have hp : Cost ι (pitch y / Hg y) :=
    ((exactPitch hy).cost.div (exactHg hy)).mono (by upar)
  have e (s : Hy ℝ) : Ev ((x + pitch y * s - q)/Hg y = (x-q)/Hg y + pitch y/Hg y*s) :=
    .of_forall (by intro; rw [add_sub_right_comm, add_div, mul_div_right_comm])
  by_cases h : Cost ι ((x-q)/Hg y)
  · refine ((Germ.const (.const (0.04:ℂ))).mul_left (P.local_germ ..)).mul_right ?_
    have sj := node_std hj
    refine ((Germ.const (.std (sj.map (fun j => (j.factorial : ℂ)⁻¹)))).mul_left
      ((Germ.affine ((h.mono (by upar)).ofReal) hp.ofReal).pow sj)).of_eq (fun s _ => ?_)
    filter_upwards [e s] with _ e
    rw [dp, e, Complex.ofReal_add, Complex.ofReal_mul]
  · refine Germ.zero.of_eq (fun s hs => ?_)
    have hf : Ev (D q (x + pitch y * s) = 0) := by
      by_contra ne
      exact h (((P.narrow _ _ (ev_not.mpr ne)).congr (e s)).sub (hp.mul_right hs)
        |>.congr (.of_forall (add_sub_cancel_right ..)))
    filter_upwards [hf] with _ hf
    rw [mass, hf, mul_zero, zero_mul]

private lemma grid_approx (hq : Cost 0 q) (hj : Ev (j ∈ nodes)) :
    Cost ι (pMoment y D q j - 0.04 * ∑ k ∈ lattice y,
      D q (grid.point y (idx 0 k)) * dp j ((grid.point y (idx 0 k)-q)/Hg y)) := by
  refine ((recenter hy (F := mass y D q j) (fun x h => ?_) (P.mass_germ hy hj)
    (point_u hy 0) hq).mono (by upar)).congr (.of_forall ?_)
  · exact P.x_cost hy (h.mono fun h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2)
  · intro
    simp only [latticeSum, mass, add_sub_cancel_left, pMoment, mul_sum, mul_assoc,
      point_idx]

theorem moment_zero (hq : Cost 0 q) :
    Cost ι (pMoment y D q 0 - 0.04 * response y D (Stamps.fourth y) q) := by
  refine (P.grid_approx hy hq (.of_forall (mem_nodes.mpr rpos))).congr ?_
  filter_upwards [P.subBits_eq (q := q) (fun _ => true)] with _ h
  rw [show subBits y (fun _ => true) = Stamps.fourth y by funext; simp [subBits]] at h
  simp [h, dp]

include hR in
theorem moment_pos (hq : Cost 0 q) (hj : Ev (j ∈ nodes)) (hj' : Ev (0 < j)) :
    Cost ι (pMoment y D q j) := by
  refine Cost.of_diff ((Cost.const _).mul_left (Cost.sum_weight (P.tv hR q)
    (fun _ _ hx => ?_))) (P.grid_approx hy hq hj)
  refine (dp_gain (node_std hj) (P.narrow _ _ hx)).mono ?_
  upar [hj']

omit [Fact Scale.Ok] P in
theorem node_near (hi : Ev (i ∈ nodes)) : Cost β (1 + rad y * i - 1) := by
  simpa only [add_sub_cancel_left] using (exactRad hy).cost.mul_right (node_cost hi)

omit P in
theorem node_unit (hi : Ev (i ∈ nodes)) : Cost 0 (1 + rad y * i) :=
  (Cost.const 1).of_diff ((node_near hy hi).mono (by upar))

include hR

theorem coeff_bound (hi : Ev (i ∈ nodes)) (hj : Ev (j ∈ nodes)) :
    Cost 0 (pCoeff y D i j) := by
  refine coeff_cost (fun k hk => ?_) hi
  have c := node_unit hy hk
  by_cases h : Ev (j = 0)
  · refine ((Cost.const (0.04:ℂ)).mul_left (hR _ (.of_forall (Stamps.fourth_fit _))
      (1 + rad y * k))).of_diff (((P.moment_zero hy c).mono (by upar)).of_eq ?_)
    filter_upwards [h] with _ h
    rw [h]
  · exact (P.moment_pos hy hR c hj ((ev_not.mpr h).mono Nat.pos_of_ne_zero)).mono (by upar)

theorem coeff_leading {z : Hy ℂ}
    (hl : ∀ q : Hy ℝ, Cost β (q-1) →
      Cost (0.8*ι) (0.04 * response y D (Stamps.fourth y) q - z))
    (hi : Ev (i ∈ nodes)) (hj : Ev (j ∈ nodes)) :
    Cost (0.8*ι) (pCoeff y D i j - if i = 0 ∧ j = 0 then z else 0) := by
  by_cases h : Ev (j = 0)
  · refine (coeff_diff (f := fun k => pMoment y D (1 + rad y * k) 0)
      (g := fun _ => z) (fun _ hk =>
        ((P.moment_zero hy (node_unit hy hk)).mono (by upar)).tri
          (hl _ (node_near hy hk))) hi).congr ?_
    filter_upwards [hi,h] with _ hi h
    simp only [pCoeff, h, and_true, coeff_const _ hi]
  · refine (coeff_cost (f := fun k => pMoment y D (1 + rad y * k) j)
      (fun _ hk => (P.moment_pos hy hR (node_unit hy hk) hj
        ((ev_not.mpr h).mono Nat.pos_of_ne_zero)).mono (by upar)) hi).congr ?_
    filter_upwards [ev_not.mpr h] with _ h
    rw [ite_eq_right (fun p => h p.2), sub_zero, pCoeff]

end PacketOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder
