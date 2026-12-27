module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Group
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Meromorphic.Divisor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

theorem logDeriv_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[nhds z] g) :
    logDeriv f z = logDeriv g z := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

namespace MFunc

variable {f g : MFunc} {z : ℂ}

theorem log_mul (hf : f.ord z = 0) (hg : g.ord z = 0) :
    logDeriv (f * g : MFunc) z = logDeriv f z + logDeriv g z := by
  rw [logDeriv_congr (mul_near_left hf g)]
  exact logDeriv_fun_mul z (ord_zero.mp hf) (ord_zero.mp hg)
    (analyticAt hf).differentiableAt (analyticAt hg).differentiableAt

theorem log_zpow (hf : f.ord z = 0) (n : ℤ) :
    logDeriv (f ^ n : MFunc) z = n * logDeriv f z := by
  rw [show (f ^ n).toFun = fun x => f x ^ n from funext (zpow_apply f n)]
  exact logDeriv_fun_zpow (analyticAt hf).differentiableAt _

@[simp] theorem log_const (u : ℂˣ) (z : ℂ) : logDeriv (const u) z = 0 :=
  congrFun (logDeriv_const (u : ℂ)) z

@[simp] theorem log_one (z : ℂ) : logDeriv (1 : MFunc) z = 0 := log_const 1 z

@[simp] theorem log_linear (a z : ℂ) : logDeriv (linear a) z = (z - a)⁻¹ := by
  rw [logDeriv_apply]
  change deriv (fun s => s - a) z / (z - a) = _
  simp

/-- Regular part of the logarithmic derivative at any point. -/
def reg (f : MFunc) (z : ℂ) : ℂ :=
  logDeriv (f / linear z ^ f.ord z : MFunc) z

theorem reg_eq (h : f.ord z = 0) : f.reg z = logDeriv f z := by
  simp [reg, h]

theorem reg_linear (a z : ℂ) : (linear a).reg z = (z - a)⁻¹ := by
  by_cases h : z = a
  · simp [h, reg]
  · rw [reg_eq (by simp [h]), log_linear]

theorem reg_one (z : ℂ) : (1 : MFunc).reg z = 0 := by
  simp [reg]

theorem reg_mul (f g : MFunc) (z : ℂ) :
    (f * g).reg z = f.reg z + g.reg z := by
  rw [reg, ord_mul, zpow_add, ← div_mul_div_comm]
  exact log_mul (by simp) (by simp)

private def regHom (z : ℂ) : MFunc →* Multiplicative ℂ where
  toFun f := .ofAdd (f.reg z)
  map_one' := congrArg _ (reg_one z)
  map_mul' f g := congrArg _ (reg_mul f g z)

theorem reg_inv (f : MFunc) (z : ℂ) : f⁻¹.reg z = -f.reg z :=
  map_inv (regHom z) f

theorem reg_div (f g : MFunc) (z : ℂ) : (f / g).reg z = f.reg z - g.reg z :=
  map_div (regHom z) f g

theorem reg_zpow (f : MFunc) (n : ℤ) (z : ℂ) : (f ^ n).reg z = n * f.reg z := by
  simpa using (show (f ^ n).reg z = n • f.reg z from map_zpow (regHom z) f n)

theorem reg_prod {ι : Type*} (s : Finset ι) (f : ι → MFunc) (z : ℂ) :
    (∏ i ∈ s, f i).reg z = ∑ i ∈ s, (f i).reg z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reg_one]
  | insert i s hi ih => simp [hi, reg_mul, ih]

/-! ### Extracting factors -/
open Set Filter Topology

theorem finite_divisor (f : MFunc) {s : Set ℂ} (hs : IsCompact s) :
    {x ∈ s | f.ord x ≠ 0}.Finite := by
  apply ((MeromorphicOn.divisor f s).finiteSupport hs).subset
  rintro x ⟨hx, hx'⟩
  rw [Function.mem_support, f.meromorphic.meromorphicOn.divisor_apply hx, order_eq]
  simpa using hx'

/-- Zeros and poles in a compact set. -/
def cuts (f : MFunc) {s : Set ℂ} (hs : IsCompact s) : Finset ℂ :=
  (f.finite_divisor hs).toFinset

theorem mem_cuts {s : Set ℂ} {hs : IsCompact s} :
    z ∈ f.cuts hs ↔ z ∈ s ∧ f.ord z ≠ 0 := by
  simp [cuts]

/-- A sum converges over any finite sets eventually catching each active term. -/
theorem tendsto_parts {ι : Type*} {l : Filter ι} {s : ι → Finset ℂ}
    {v : ℂ → ℂ} {x} (hv : HasSum v x)
    (ev : ∀ a, v a ≠ 0 → ∀ᶠ i in l, a ∈ s i) :
    Tendsto (fun i => ∑ a ∈ s i, v a) l (𝓝 x) := by
  intro t ht
  obtain ⟨r, h⟩ := eventually_atTop.1 (hv.eventually ht)
  have : ∀ᶠ i in l, ∀ a ∈ r, v a ≠ 0 → a ∈ s i :=
    r.eventually_all.mpr fun _ _ => eventually_imp_distrib_left.mpr (ev _)
  rw [mem_map]
  filter_upwards [this] with i hi
  change ∑ a ∈ s i, v a ∈ t
  rw [Finset.sum_subset (s₂ := r ∪ s i) Finset.subset_union_right (by
    rintro a ha h'
    exact not_not.mp (mt (hi a ((Finset.mem_union.mp ha).resolve_right h')) h'))]
  exact h _ Finset.subset_union_left

def factors (f : MFunc) (s : Finset ℂ) : MFunc :=
  ∏ a ∈ s, (linear a) ^ f.ord a

theorem ord_factors (f : MFunc) (s : Finset ℂ) (z) :
    (f.factors s).ord z = if z ∈ s then f.ord z else 0 := by
  simp [factors]

theorem norm_factors (f : MFunc) {s : Finset ℂ} (hz : z ∉ s) :
    ‖f.factors s z‖ = ∏ a ∈ s, ‖z - a‖ ^ f.ord a := by
  rw [factors, prod_apply]
  · simp [norm_prod]
  intro a ha
  simp [(ne_of_mem_of_not_mem ha hz).symm]

/-- Remainder after dividing by factors at a finite set. -/
def remainder (f : MFunc) (s : Finset ℂ) : MFunc :=
  f / f.factors s

theorem ord_rem (f : MFunc) (s : Finset ℂ) (z) :
    (f.remainder s).ord z = if z ∈ s then 0 else f.ord z := by
  rw [remainder, ord_div, ord_factors]
  split <;> simp

theorem ord_rem_cuts (f : MFunc) {s : Set ℂ} (hs : IsCompact s) (hz : z ∈ s) :
    (f.remainder (f.cuts hs)).ord z = 0 := by
  simp +contextual [ord_rem, mem_cuts, hz]

theorem norm_eq (f : MFunc) {s : Finset ℂ} (hz : z ∉ s) :
    ‖f z‖ = ‖f.factors s z‖ * ‖f.remainder s z‖ := by
  rw [← norm_mul, ← mul_apply_left (by simp [ord_factors, hz]), remainder, mul_div_cancel]

theorem log_rem_cuts (f : MFunc) {s : Set ℂ} (hs : IsCompact s) (hz : z ∈ s) :
    logDeriv (f.remainder (f.cuts hs)) z =
      f.reg z - ∑ a ∈ f.cuts hs, (f.ord a : ℂ) * (z - a)⁻¹ := by
  rw [← reg_eq (f.ord_rem_cuts hs hz)]
  simp [remainder, factors, reg_div, reg_prod, reg_zpow, reg_linear]

end MFunc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
