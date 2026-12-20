module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Term

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E]

def Mixed (f : E → ℝ) : Prop :=
  ∀ (x : E) ⦃p q : E⦄, 0 ≤ p → 0 ≤ q →
    f (x+p) + f (x+q) ≤ f x + f (x+p+q)

namespace Mixed

private theorem convex_of_mid {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ x d, 0 ≤ d → f (x+d) + f (x+d) ≤ f x + f (x+d+d)) :
    ConvexOn ℝ univ f := by
  have h' (x y z) (e : x+z = y+y) : f y + f y ≤ f x + f z := by
    rcases le_total x y with hxy|hyx
    · convert h x (y-x) (by cash) using 2 <;> congr 1 <;> cash
    · rw [add_comm (f x)]
      convert h z (y-z) (by cash) using 2 <;> congr 1 <;> cash
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain rfl : a = 1-b := by cash
  let p (t : ℝ) := (1-t)*x + t*y
  let g (t : ℝ) := f (p t) - ((1-t)*f x + t*f y)
  have g0 : g 0 = 0 := by simp [g, p]
  have g1 : g 1 = 0 := by simp [g, p]
  have gm (s t u) (e : s+u = t+t) : g t + g t ≤ g s + g u := by
    have eq : p s + p u = p t + p t := by unfold p; cash
    cash only [e, h' _ _ _ eq] unfold [g]
  obtain ⟨t, ⟨t0,t1⟩, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) (f := g) (by unfold g p; fun_prop)
  suffices ht : g t ≤ 0 from sub_nonpos.mp ((hm (show b ∈ Icc 0 1 from ⟨hb, by cash⟩)).trans ht)
  rcases le_total (t+t) 1 with ht|ht
  · have hmax : g (t+t) ≤ g t := hm (show t+t ∈ Icc 0 1 from ⟨by cash, ht⟩)
    cash -zeta only [hmax, g0, gm 0 t (t+t) (by ring)]
  · have hmax : g (t+t-1) ≤ g t := hm (show t+t-1 ∈ Icc 0 1 from ⟨by cash, by cash⟩)
    cash -zeta only [hmax, g1, gm (t+t-1) t 1 (by ring)]

variable [PosSMulMono ℝ E] {f : E → ℝ} {p q : E}

theorem convex_line (h : Mixed f) (hc : Continuous f) (x : E) (hp : 0 ≤ p) :
    ConvexOn ℝ univ (fun t : ℝ => f (x + t • p)) := by
  apply convex_of_mid (by fun_prop)
  intro s d hd
  simp only [add_smul, ← add_assoc]
  exact h _ (smul_nonneg hd hp) (smul_nonneg hd hp)

private def g (f : E → ℝ) (x p : E) : ℝ :=
  sInf (slope (fun t : ℝ => f (x+t•p)) 0 '' {y | y ∈ (univ : Set ℝ) ∧ 0 < y})

variable (h : Mixed f) (hc : Continuous f) (x : E)

include h hc

private theorem deriv (hp : 0 ≤ p) :
    HasDerivWithinAt (fun t : ℝ => f (x+t•p)) (g f x p) (Ioi 0) 0 :=
  (h.convex_line hc x hp).hasDerivWithinAt_sInf_slope_of_mem_interior (by simp)

private theorem g_le (hp : 0 ≤ p) : g f x p ≤ f (x+p) - f x := by
  simpa [slope_def_field] using
    (h.convex_line hc x hp).le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ 1)
      zero_lt_one (h.deriv hc x hp)

private theorem g_limit (hp : 0 ≤ p) :
    Tendsto (fun t : ℝ => (f (x+t•p) - f x)/t) (𝓝[>] 0) (𝓝 (g f x p)) := by
  simpa [slope_fun_def_field] using hasDerivWithinAt_iff_tendsto_slope.mp (h.deriv hc x hp)

private theorem g_zero : g f x 0 = 0 :=
  tendsto_nhds_unique (h.g_limit hc x (p := 0) le_rfl) (by simp)


private theorem g_smul (hp : 0 ≤ p) (t : ℝ) (ht : 0 ≤ t) :
    g f x (t • p) = t * g f x p := by
  rcases ht.eq_or_lt with e|ht
  · subst t; simp [h.g_zero hc x]
  apply tendsto_nhds_unique (h.g_limit hc x (smul_nonneg ht.le hp))
  have re : Tendsto (fun s => s*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have he : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using he.mul_const t
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hs ht
  refine (((h.g_limit hc x hp).comp re).const_mul t).congr' ?_
  filter_upwards with s
  simp only [Function.comp_def, mul_smul]
  cash

variable [IsOrderedAddMonoid E]

private theorem g_mixed {r} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    g f x (r+p) + g f x (r+q) ≤ g f x r + g f x (r+p+q) := by
  apply le_of_tendsto_of_tendsto
    ((h.g_limit hc x (add_nonneg hr hp)).add (h.g_limit hc x (add_nonneg hr hq)))
    ((h.g_limit hc x hr).add (h.g_limit hc x (add_nonneg (add_nonneg hr hp) hq)))
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [smul_add, ← add_assoc]
  change 0 < s at hs
  cash only [hs, h (x+s•r) (smul_nonneg hs.le hp) (smul_nonneg hs.le hq)]

private theorem g_add (hp : 0 ≤ p) (hq : 0 ≤ q) :
    g f x (p+q) = g f x p + g f x q := by
  -- Divide doubled parallelogram; three mixed inequalities
  -- and degree-one homogeneity force the fourth to be equality.
  have h₀ := h.g_mixed hc x (r := 0) le_rfl hp hq
  simp only [zero_add, h.g_zero hc x] at h₀
  have h₁ := h.g_mixed hc x hp hq hq
  have h₂ := h.g_mixed hc x hq hp hp
  rw [add_comm q p] at h₂
  have h₃ := h.g_mixed hc x (add_nonneg hp hq) hp hq
  rw [show p+q+p+q = (2 : ℝ) • (p+q) by rw [two_smul, add_assoc (p+q)],
    h.g_smul hc x (add_nonneg hp hq) 2 (by norm_num)] at h₃
  cash

private theorem linear_extend (u : E) (hu : 0 ≤ u) (dom : ∀ r : E, r ≤ ‖r‖ • u) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ {p}, 0 ≤ p → L p = g f x p := by
  let b (r : E) := ‖-r‖ • u
  let a (r : E) := r + b r
  have hb (r : E) : 0 ≤ b r := smul_nonneg (norm_nonneg _) hu
  have ha (r : E) : 0 ≤ a r := by
    have := add_le_add_right (dom (-r)) r
    simpa [a, b] using this
  let v (r : E) := g f x (a r) - g f x (b r)
  have rep (r : E) {p q} (hp : 0 ≤ p) (hq : 0 ≤ q) (e : r = p - q) :
      v r = g f x p - g f x q := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← h.g_add hc x (ha r) hq, ← h.g_add hc x hp (hb r)]
    rw [show a r + q = p + b r by unfold a; rw [add_right_comm, e, sub_add_cancel]]
  have addv (r s : E) : v (r+s) = v r + v s := by
    rw [rep (r+s) (add_nonneg (ha r) (ha s)) (add_nonneg (hb r) (hb s)) (by unfold a; abel),
      h.g_add hc x (ha r) (ha s), h.g_add hc x (hb r) (hb s)]
    unfold v; ring
  have vv (t : ℝ) (r : E) (ht : 0 ≤ t) : v (t • r) = t • v r := by
    rw [rep (t • r) (smul_nonneg ht (ha r)) (smul_nonneg ht (hb r))
        (by unfold a; rw [smul_add, add_sub_cancel_right]),
      h.g_smul hc x (ha r) t ht, h.g_smul hc x (hb r) t ht]
    exact (mul_sub ..).symm
  have v0 : v 0 = 0 := by simpa using vv 0 0 le_rfl
  have smulv (t : ℝ) (r : E) : v (t • r) = t • v r := by
    rcases le_total 0 t with ht|ht
    · exact vv t r ht
    have s := addv (t • r) ((-t) • r)
    rw [vv (-t) _ (neg_nonneg.mpr ht), neg_smul, neg_smul, add_neg_cancel, v0, ← sub_eq_add_neg]
      at s
    exact sub_eq_zero.mp s.symm
  refine ⟨⟨⟨v, addv⟩, smulv⟩, ?_⟩
  intro p hp
  change v p = g f x p
  simpa only [h.g_zero hc x, sub_zero] using rep p hp le_rfl (sub_zero _).symm


variable [FiniteDimensional ℝ E]

theorem diff_Ici (u : E) (hu : 0 ≤ u) (dom : ∀ r : E, r ≤ ‖r‖ • u) :
    DifferentiableWithinAt ℝ f (Ici x) x := by
  obtain ⟨L, hL⟩ := h.linear_extend hc x u hu dom
  refine ⟨L.toContinuousLinearMap, hasFDerivWithinAt_iff_isLittleO.mpr ?_⟩
  change (fun y => f y - f x - L (y-x)) =o[𝓝[Ici x] x] (fun y => y-x)
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c cpos
  have est := Asymptotics.isLittleO_iff.mp
    (hasDerivWithinAt_iff_isLittleO.mp (h.deriv hc x hu).Ici_of_Ioi) cpos
  have tend : Tendsto (fun y => ‖y-x‖) (𝓝[Ici x] x) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => norm_nonneg _⟩
    simpa [ContinuousWithinAt] using (show Continuous (fun y => ‖y-x‖) from by fun_prop).continuousWithinAt
      (x := x) (s := Ici x)
  filter_upwards [self_mem_nhdsWithin, tend.eventually est] with y hy hest
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_norm,
    ← hL hu, ← map_smul] at hest
  have hp : 0 ≤ y-x := sub_nonneg.mpr hy
  have nn := h.g_le hc x hp
  rw [← hL hp, add_sub_cancel] at nn
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr nn)]
  have hq := sub_nonneg.mpr (dom (y-x))
  have low := h.g_le hc x hq
  rw [← hL hq, map_sub] at low
  have hi := h x hp hq
  rw [add_assoc, add_sub_cancel, add_sub_cancel] at hi
  cash only [low, hi, hest]

theorem diff_Iic (u : E) (hu : 0 ≤ u) (dom : ∀ r : E, r ≤ ‖r‖ • u) :
    DifferentiableWithinAt ℝ f (Iic x) x := by
  have m : Mixed (fun y => f (-y)) := by
    intro y p q hp hq
    have t := h (-(y+p+q)) hq hp
    rw [show -(y+p+q)+p = -(y+q) by abel, show -(y+p+q)+q = -(y+p) by abel,
      show -(y+p)+p = -y by abel] at t
    exact t.trans_eq (add_comm _ _)
  have d := (m.diff_Ici (by fun_prop) (-x) u hu dom).comp x
    (show DifferentiableWithinAt ℝ (fun y => -y) (Iic x) x by fun_prop)
    (fun _ hy => neg_le_neg hy)
  simpa only [Function.comp_def, neg_neg] using d

end Mixed

section Comparison

variable [PosSMulMono ℝ E] [IsOrderedAddMonoid E]
variable {f : E → ℝ} {x p : E} {D : E →L[ℝ] ℝ}

private theorem slope_limit
    (hf : HasFDerivWithinAt f D (Ici x) x) (hp : 0 ≤ p) :
    Tendsto (fun t : ℝ => (f (x+t•p)-f x)/t) (𝓝[>] 0) (𝓝 (D p)) := by
  have h : HasDerivWithinAt (fun t : ℝ => x+t•p) p (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const p |>.const_add x).hasDerivWithinAt
      (s := Ioi 0)
  have k : HasDerivWithinAt (fun t : ℝ => f (x+t•p)) (D p) (Ioi 0) 0 := by
    have hf' : HasFDerivWithinAt f D (Ici x) (x+(0 : ℝ)•p) := by simpa using hf
    exact hf'.comp_hasDerivWithinAt 0 h
      (fun t ht => le_add_of_nonneg_right (smul_nonneg (le_of_lt ht) hp))
  simpa [slope_fun_def_field] using hasDerivWithinAt_iff_tendsto_slope.mp k

private theorem endpoint
    (hf : HasFDerivWithinAt f D (Ici x) x) (hp : 0 ≤ p)
    (double : ∀ (t : ℝ), 0 ≤ t → 2 * f (x+t•p) = f (x+t•p+t•p)) :
    f (x+p) = D p := by
  have hz : f x = 0 := by
    have h := double 0 le_rfl
    simp at h; cash
  have lim : Tendsto (fun n : ℕ => (2⁻¹:ℝ)^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => pow_pos (show 0 < (2⁻¹:ℝ) by norm_num) n⟩
  apply tendsto_nhds_unique _ ((slope_limit hf hp).comp lim)
  refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
  intro n
  simp only [Function.comp_apply, hz, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := double (2⁻¹^(n+1)) (by positivity)
    rw [add_assoc, ← add_smul, show (2⁻¹:ℝ)^(n+1)+2⁻¹^(n+1)=2⁻¹^n by ring] at h
    rw [ih, ← h, pow_succ]
    ring

theorem compare_cross (hm : Monotone f) (hd : DifferentiableWithinAt ℝ f (Ici x) x)
    {q r : E} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (pos : ∀ t : ℝ, 0 ≤ (t^2)•r + t•(p-q-r) + q)
    (double_p : ∀ t : ℝ, 0 ≤ t → 2 * f (x+t•p) = f (x+t•p+t•p))
    (double_q : ∀ t : ℝ, 0 ≤ t → 2 * f (x+t•q) = f (x+t•q+t•q))
    (vanish : ∀ t : ℝ, 0 ≤ t → f (x+t•r) = 0) :
    f (x+p) = f (x+q) := by
  obtain ⟨D, hD⟩ := hd
  have hz : f x = 0 := by simpa using vanish 0 le_rfl
  have nn (z : E) (hz : 0 ≤ z) : 0 ≤ D z := by
    apply ge_of_tendsto (slope_limit hD hz)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (sub_nonneg.mpr (hm (le_add_of_nonneg_right (smul_nonneg (le_of_lt ht) hz))))
      (le_of_lt ht)
  have z : D r = 0 := by
    refine tendsto_nhds_unique (slope_limit hD hr) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [vanish t (le_of_lt ht), hz]
  rw [endpoint hD hp double_p, endpoint hD hq double_q]
  by_contra ne
  have H := nn _ (pos ((-D q - 1)/(D p-D q)))
  simp only [map_add, map_smul, map_sub, z, mul_zero, zero_add, sub_zero, smul_eq_mul] at H
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at H
  cash

end Comparison
end OAI.NumberTheory.BSD.C05.Term
