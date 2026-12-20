module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.BaireMeasurable


/-!
## Weighted jets via asymptotics on rays

For analytic traces in polydisks we test a weighted order condition
on generic rays. Increment on axis i is a direction scaled by
`r ^ (β i)` as real `r → 0+`. This is convenient for multiplication,
division (once the leading factor is controlled), and change of frame.

`Van`: generic lower order bound.
`Leads`: leading term on generic directions.
`Band`: exact leading behavior with two-sided order bound.
Here "generic" uses the Baire residual filter; in fact finite unions
of proper zero sets are all the exceptions needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open Filter Topology Asymptotics

def scale (s r : ℝ) : ℂ := ((r ^ s : ℝ) : ℂ)

@[simp] lemma scale_zero (r : ℝ) : scale 0 r = 1 := by simp [scale]
lemma scale_add (s t : ℝ) {r : ℝ} (hr : 0 < r) :
    scale (s+t) r = scale s r * scale t r := by simp [scale, Real.rpow_add hr]
lemma scale_ne (s : ℝ) {r : ℝ} (hr : 0 < r) : scale s r ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr s).ne'

lemma scale_lim {s : ℝ} (hs : 0 < s) : Tendsto (scale s) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => r ^ s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).rpow_const (Or.inr hs.le))
  unfold scale
  simpa only [Complex.ofReal_zero] using t.ofReal

variable {ι : Type} (β : ι → ℝ)

def ray (d : ι → ℂ) (r : ℝ) (i : ι) : ℂ := d i * scale (β i) r

def Van (f : (ι → ℂ) → ℂ) (s : ℝ) : Prop :=
  ∀ᶠ d in residual (ι → ℂ), (fun r => f (ray β d r) / scale s r)
    =O[𝓝[>] 0] fun _ => (1 : ℂ)

def Leads (f : (ι → ℂ) → ℂ) (s : ℝ) (p : (ι → ℂ) → ℂ) : Prop :=
  ∀ᶠ d in residual (ι → ℂ),
    Tendsto (fun r => f (ray β d r) / scale s r) (𝓝[>] 0) (𝓝 (p d))

def Band (f : (ι → ℂ) → ℂ) (a b : ℝ) : Prop :=
  ∃ s p, a ≤ s ∧ s ≤ b ∧ Leads β f s p ∧ ∀ᶠ d in residual (ι → ℂ), p d ≠ 0

variable {β} {f g p q : (ι → ℂ) → ℂ} {s t : ℝ}

lemma Leads.van (h : Leads β f s p) : Van β f s :=
  h.mono fun _ hd => hd.isBigO_one _
lemma Van.lower (h : Van β f s) (ht : t < s) : Leads β f t (fun _ => 0) := by
  filter_upwards [h] with d hd
  have u := hd.mul (isBigO_refl (scale (s - t)) _)
  simp only [one_mul] at u
  refine (u.trans_tendsto (scale_lim (by linarith))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [show scale s r = scale (s-t) r * scale t r by rw [← scale_add _ _ hr, sub_add_cancel]]
  field_simp [scale_ne _ hr]

lemma Van.mono (h : Van β f s) (ht : t ≤ s) : Van β f t := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact h
  · exact (h.lower hlt).van

lemma Leads.zero : Leads β (fun _ => 0) s (fun _ => 0) := by simp [Leads]

lemma Leads.const (c : ℂ) : Leads β (fun _ => c) 0 (fun _ => c) := by simp [Leads]

lemma Van.zero : Van β (fun _ => 0) s := Leads.zero.van

lemma Van.add (h : Van β f s) (k : Van β g s) :
    Van β (fun t => f t + g t) s := by
  filter_upwards [h,k] with d hd kd
  simpa only [add_div] using hd.add kd

lemma Leads.add (h : Leads β f s p) (k : Leads β g s q) :
    Leads β (fun t => f t + g t) s (fun d => p d + q d) := by
  filter_upwards [h,k] with d hd kd
  simpa only [add_div] using hd.add kd

lemma Van.mul (h : Van β f s) (k : Van β g t) :
    Van β (fun r => f r * g r) (s+t) := by
  filter_upwards [h,k] with d hd kd
  refine (hd.mul kd).congr' ?_ (by simp)
  filter_upwards [self_mem_nhdsWithin] with _ hr
  rw [scale_add _ _ hr, div_mul_div_comm]

lemma Leads.mul (h : Leads β f s p) (k : Leads β g t q) :
    Leads β (fun r => f r * g r) (s+t) (fun d => p d * q d) := by
  filter_upwards [h,k] with d hd kd
  refine (hd.mul kd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with _ hr
  rw [scale_add _ _ hr, div_mul_div_comm]

lemma Van.cmul (h : Van β f s) (c : ℂ) : Van β (fun r => c * f r) s := by
  simpa only [zero_add] using (Leads.const c).van.mul h

lemma Leads.cmul (h : Leads β f s p) (c : ℂ) :
    Leads β (fun r => c * f r) s (fun d => c * p d) := by
  simpa only [zero_add] using (Leads.const c).mul h

variable {a b a' b' : ℝ}

lemma Band.const (c : ℂ) (hc : c ≠ 0) : Band β (fun _ => c) 0 0 :=
  ⟨_, _, le_rfl, le_rfl, Leads.const c, Eventually.of_forall fun _ => hc⟩

lemma Band.van (h : Band β f a b) : Van β f a := by
  obtain ⟨_, _, hl, _, h', _⟩ := h
  exact h'.van.mono hl

lemma Band.mono (h : Band β f a b) (hl : a' ≤ a) (hu : b ≤ b') : Band β f a' b' := by
  obtain ⟨_, _, hl', hu', h'⟩ := h
  exact ⟨_, _, hl.trans hl', hu'.trans hu, h'⟩

lemma Band.mul (h : Band β f a b) (k : Band β g a' b') :
    Band β (fun t => f t * g t) (a+a') (b+b') := by
  obtain ⟨_, _, hl, hu, h', hn⟩ := h
  obtain ⟨_, _, kl, ku, k', kn⟩ := k
  refine ⟨_, _, add_le_add hl kl, add_le_add hu ku, h'.mul k', ?_⟩
  filter_upwards [hn,kn] using fun _ hx kx => mul_ne_zero hx kx

lemma Band.cancel (h : Band β f a b) (k : Van β (fun r => f r * g r) s)
    (ht : t ≤ s - b) : Van β g t := by
  obtain ⟨w, p, -, wu, h', hn⟩ := h
  replace k := k.mono (show w + t ≤ s by linarith)
  filter_upwards [h', hn, k] with d hd nd kd
  refine (((hd.inv₀ nd).isBigO_one ℂ).mul kd).congr' ?_ (by simp)
  filter_upwards [self_mem_nhdsWithin, hd.eventually_ne nd] with r hr hr'
  rw [scale_add _ _ hr, ← div_mul_div_comm, inv_mul_cancel_left₀ hr']

lemma Van.homeo (e : (ι → ℂ) ≃ₜ (ι → ℂ))
    (he : ∀ d r, e (ray β d r) = ray β (e d) r) :
    Van β (fun t => f (e t)) s ↔ Van β f s := by
  unfold Van
  conv => rhs; rw [← e.residual_map_eq, eventually_map]
  simp_rw [he]

section finite

variable {J : Type} {u : Finset J} {F P : J → (ι → ℂ) → ℂ} {A B : J → ℝ}

lemma Van.sum (h : ∀ j ∈ u, Van β (F j) s) :
    Van β (fun t => ∑ j ∈ u, F j t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Van.zero]
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma Leads.sum (h : ∀ j ∈ u, Leads β (F j) s (P j)) :
    Leads β (fun t => ∑ j ∈ u, F j t) s (fun d => ∑ j ∈ u, P j d) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Leads.zero]
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma Leads.prod (h : ∀ j ∈ u, Leads β (F j) (A j) (P j)) :
    Leads β (fun t => ∏ j ∈ u, F j t) (∑ j ∈ u, A j) (fun d => ∏ j ∈ u, P j d) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Leads.const]
  | insert j u hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (by simp)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma Band.prod (h : ∀ j ∈ u, Band β (F j) (A j) (B j)) :
    Band β (fun t => ∏ j ∈ u, F j t) (∑ j ∈ u, A j) (∑ j ∈ u, B j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Band.const]
  | insert j u hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (by simp)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end finite

lemma Leads.pow (h : Leads β f s p) (n : ℕ) :
    Leads β (fun t => f t ^ n) (n * s) (fun d => p d ^ n) := by
  induction n with
  | zero => simp [Leads.const]
  | succ n ih => simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.mul h

lemma Band.pow (h : Band β f a b) (n : ℕ) :
    Band β (fun t => f t ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simp [Band.const]
  | succ n ih => simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.mul h

lemma Leads.coord (i : ι) : Leads β (fun t => t i) (β i) (fun d => d i) := by
  refine Eventually.of_forall (fun _ => tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with _ hr
  simp [ray, scale_ne _ hr]

lemma Leads.analytic_comp (h : Leads β f s p) (hs : 0 < s)
    {w : ℂ → ℂ} {n : ℕ} (hw : AnalyticAt ℂ w 0)
    (hn : analyticOrderAt w 0 = n) :
    ∃ c : ℂ, c ≠ 0 ∧ Leads β (fun t => w (f t)) (n * s) (fun d => c * p d ^ n) := by
  obtain ⟨g, hg, hg0, he⟩ := hw.analyticOrderAt_eq_natCast.mp hn
  refine ⟨_, hg0, ?_⟩
  filter_upwards [h.van.lower hs, h.pow n] with d lim pow
  simp only [scale_zero, div_one] at lim
  refine ((hg.continuousAt.tendsto.comp lim).mul pow).congr' ?_
  filter_upwards [lim.eventually he] with r hr
  rw [Function.comp_apply, hr, sub_zero, smul_eq_mul, mul_comm (_ ^ n), mul_div_assoc]

lemma Band.analytic_comp (h : Band β f a b) (ha : 0 < a)
    {w : ℂ → ℂ} {n : ℕ} (hw : AnalyticAt ℂ w 0)
    (hn : analyticOrderAt w 0 = n) :
    Band β (fun t => w (f t)) (n * a) (n * b) := by
  obtain ⟨s, p, hl, hu, h', hp⟩ := h
  obtain ⟨c, hc, hc'⟩ := h'.analytic_comp (ha.trans_le hl) hw hn
  refine ⟨_, _, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n), hc', ?_⟩
  exact hp.mono fun _ hd => mul_ne_zero hc (pow_ne_zero _ hd)

variable [Fintype ι]

lemma Leads.unique (h : Leads β f s p) (k : Leads β f s q)
    (hp : Continuous p) (hq : Continuous q) : p = q := by
  apply hp.ext_on (dense_of_mem_residual (h.and k)) hq
  rintro d ⟨hd,kd⟩
  exact tendsto_nhds_unique hd kd

private lemma residual_ne (hp : AnalyticOnNhd ℂ p Set.univ)
    (hn : ∃ d, p d ≠ 0) : ∀ᶠ d in residual (ι → ℂ), p d ≠ 0 := by
  apply residual_of_dense_open (isOpen_ne_fun (continuousOn_univ.mp hp.continuousOn) continuous_const)
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  by_contra he
  have hev : p =ᶠ[𝓝 x] (fun _ => 0) :=
    (hU.eventually_mem hx).mono (fun _ hd => by by_contra hn; exact he ⟨_, hd, hn⟩)
  obtain ⟨d, hd⟩ := hn
  exact hd (hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ x) hev (Set.mem_univ d))

private lemma applyAna (i : ι) (d : ι → ℂ) :
    AnalyticAt ℂ (fun t => t i) d :=
  (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt d

lemma Band.coord (i : ι) : Band β (fun t => t i) (β i) (β i) :=
  ⟨_, _, le_refl _, le_refl _, Leads.coord i,
    residual_ne (fun _ _ => applyAna ..) ⟨fun _ => 1, one_ne_zero⟩⟩

lemma Band.linear (hl : ∀ i, a ≤ β i) (hu : ∀ i, β i ≤ b)
    (v : ι → ℂ) (hv : ∃ i, v i ≠ 0) :
    Band β (fun t => ∑ i, v i * t i) a b := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun i => v i ≠ 0)) β
    (by simpa [Finset.filter_nonempty_iff] using hv)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  let c j := if β i = β j then v j else 0
  refine ⟨β i, fun d => ∑ j, c j * d j, hl i, hu i, Leads.sum ?_, residual_ne ?_ ?_⟩
  · intro j _
    by_cases he : v j = 0
    · simp [c, he, Leads.zero]
    have h := (Leads.coord (β := β) j).cmul (v j)
    rcases (hmin j he).eq_or_lt with e | e
    · simpa [c, e] using h
    · simpa [c, e.ne] using h.van.lower e
  · intro d _
    exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (applyAna ..))
  · exact ⟨Pi.single i 1, by simp [Pi.single_apply, c, hi]⟩


/-! ### Reading off vanishing from distinct leading multiindices -/

variable {J : Type} [Fintype J]

open MvPolynomial in
private lemma monomial_indep (n : J → ι → ℕ) (hn : Function.Injective n)
    (c : J → ℂ) (h : ∀ d : ι → ℂ, ∑ j, c j * ∏ i, d i ^ n j i = 0)
    (j : J) : c j = 0 := by
  classical
  let m := Finsupp.equivFunOnFinite.symm ∘ n
  have hm : Function.Injective m := Finsupp.equivFunOnFinite.symm.injective.comp hn
  have e : ∑ k, monomial (m k) (c k) = 0 := by
    refine MvPolynomial.funext (fun d => ?_)
    simp only [map_sum, eval_monomial, map_zero]
    simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact h d
  simpa [coeff_sum, coeff_monomial, hm.eq_iff] using congrArg (fun p : MvPolynomial ι ℂ => p.coeff (m j)) e

private lemma van_sum_iff (n : J → ι → ℕ) (hn : Function.Injective n)
    (age : J → ℝ) (F : J → (ι → ℂ) → ℂ)
    (u : J → ℂ) (hu : ∀ j, u j ≠ 0)
    (hf : ∀ j, Leads β (F j) (age j) (fun d => u j * ∏ i, d i ^ n j i))
    (c : J → ℂ) :
    Van β (fun t => ∑ j, c j * F j t) s ↔ ∀ j, age j < s → c j = 0 := by
  classical
  constructor
  · intro h k hk
    by_contra hk'
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun j => c j ≠ 0))
      age ⟨k, by simp [hk']⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    let a l := if age l = age j then c l * u l else 0
    have lead : Leads β (fun t => ∑ l, c l * F l t) (age j)
        (fun d => ∑ l, a l * ∏ i, d i ^ n l i) := by
      refine Leads.sum fun l _ => ?_
      by_cases hz : c l = 0
      · simp [a, hz, Leads.zero]
      rcases (hmin l hz).eq_or_lt with e | e
      · simpa [a, ← e, mul_assoc] using (hf l).cmul (c l)
      · simpa [a, e.ne'] using ((hf l).cmul (c l)).van.lower e
    have eq := lead.unique (h.lower ((hmin k hk').trans_lt hk)) (by fun_prop) continuous_const
    have eq' := monomial_indep n hn a (congrFun eq) j
    exact mul_ne_zero hj (hu j) (by simpa only [a, ite_true] using eq')
  · intro h
    refine Van.sum fun j _ => ?_
    rcases lt_or_ge (age j) s with e | e
    · simp [h j e, Van.zero]
    · exact (((hf j).van).cmul (c j)).mono e

lemma van_tensor_iff (hb : ∀ i, 0 < β i) (n : J → ι → ℕ)
    (hn : Function.Injective n) (F : J → ι → ℂ → ℂ)
    (ha : ∀ j i, AnalyticAt ℂ (F j i) 0)
    (ho : ∀ j i, analyticOrderAt (F j i) 0 = n j i) (c : J → ℂ) :
    Van β (fun t => ∑ j, c j * ∏ i, F j i (t i)) s ↔
      ∀ j, ∑ i, (n j i : ℝ) * β i < s → c j = 0 := by
  choose u hu h using fun j i => (Leads.coord i).analytic_comp (hb i) (ha j i) (ho j i)
  refine van_sum_iff n hn _ (fun j t => ∏ i, F j i (t i)) (fun j => ∏ i, u j i)
    (fun j => Finset.prod_ne_zero_iff.mpr (fun i _ => hu j i)) (fun j => ?_) c
  simpa only [Finset.prod_mul_distrib] using Leads.prod
    (F := fun i t => F j i (t i)) (u := Finset.univ)
    (P := fun i d => u j i * d i ^ n j i) (fun i _ => h j i)


/-! ### Dedekind argument for separating summands -/
omit [Fintype J] [Fintype ι] in
private lemma isolate_aux {G : Type} [AddMonoid G] (χ : J → G → ℂ)
    (hz : ∀ j, χ j 0 = 1) (hm : ∀ j x y, χ j (x+y) = χ j x * χ j y)
    (hi : Function.Injective χ) (j : J)
    (u : Finset J) (hj : j ∉ u) (F : J → (ι → ℂ) → ℂ)
    (h : ∀ x, Van β (fun t => χ j x * F j t + ∑ k ∈ u, χ k x * F k t) s) :
    Van β (F j) s := by
  classical
  induction u using Finset.induction_on generalizing F with
  | empty => simpa [hz] using h 0
  | insert k u hk ih =>
    simp only [Finset.mem_insert, not_or] at hj
    obtain ⟨y, hy⟩ := Function.ne_iff.mp (hi.ne hj.1)
    let F' l t := (χ l y + (- χ k y)) * F l t
    have hh (x) : Van β (fun t => χ j x * F' j t + ∑ l ∈ u, χ l x * F' l t) s := by
      have id (l) (t) : χ l x * F' l t =
          χ l (x+y) * F l t + (- χ k y) * (χ l x * F l t) := by rw [hm]; unfold F'; ring
      convert! (h (x+y)).add ((h x).cmul (- χ k y)) using 1
      funext t
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_insert hk, hm]
      ring
    have hn : χ j y + (- χ k y) ≠ 0 := sub_ne_zero.mpr hy
    simpa only [F', inv_mul_cancel_left₀ hn] using (ih hj.2 F' hh).cmul (χ j y + (- χ k y))⁻¹

omit [Fintype ι] in
lemma isolate {G : Type} [AddMonoid G] (χ : J → G → ℂ)
    (hz : ∀ j, χ j 0 = 1) (hm : ∀ j x y, χ j (x+y) = χ j x * χ j y)
    (hi : Function.Injective χ)
    (F : J → (ι → ℂ) → ℂ)
    (h : ∀ x, Van β (fun t => ∑ k, χ k x * F k t) s) (j : J) :
    Van β (F j) s := by
  classical
  refine isolate_aux χ hz hm hi j (Finset.univ.erase j) (by simp) F fun x => ?_
  convert! h x using 1
  funext t
  exact Finset.add_sum_erase _ (fun k => χ k x * F k t) (Finset.mem_univ j)

end OAI.NumberTheory.BSD.C04.First.GeoInj
