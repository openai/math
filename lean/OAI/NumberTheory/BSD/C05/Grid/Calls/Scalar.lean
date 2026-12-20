module

public import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Calls

def Tail (f : ℝ → ℝ) (r χ : ℝ) : Prop :=
  Tendsto (fun x => f x - x * r) atTop (𝓝 χ)

namespace Tail

variable {f : ℝ → ℝ} {r χ : ℝ}

theorem euler (h : Tail f r χ) :
    Tendsto (fun x => 2 * f x - f (2 * x)) atTop (𝓝 χ) := by
  unfold Tail at h
  have t : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by cash)
  have g := (h.const_mul 2).sub (h.comp t)
  rw [show 2 * χ - χ = χ by cash] at g
  apply g.congr
  intro x; rw [Function.comp_apply]; cash

theorem cut (h : Tail f r χ) (a : ℝ) :
    Tendsto (fun x => f x - f (x + a) + a * r) atTop (𝓝 0) := by
  unfold Tail at h
  have t : Tendsto (fun x : ℝ => x + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_id
  have g := h.sub (h.comp t)
  rw [sub_self] at g
  apply g.congr
  intro x; rw [Function.comp_apply]; cash

theorem pencil (h : Tail f r χ) (a b : ℝ) :
    Tendsto (fun x => f x - (f (x + a) + f (x + b)) + f (x + a + b)) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_id
  have g := (h.cut b).sub ((h.cut b).comp t)
  rw [sub_self] at g
  apply g.congr
  intro x; rw [Function.comp_apply]; cash

/-- Combining the h¹ and cokernel errors for the spectator. -/
theorem cheap (h : Tail f r χ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℝ, ∀ᶠ T : ℝ in atTop,
      let l1 := fun x => 2 * f (x + (1/2)*y^2)
      let l2 := fun x => 3 * f (x + (2/3)*y^2)
      2 * (l1 0 - (2*l1 T - l1 (2*T))) +
        2 * (l2 T - (2*l1 T - f T)) ≤ ε := by
  unfold Tail at h
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h.eventually (Ioo_mem_nhds (show χ - ε/64 < χ by cash)
      (show χ < χ + ε/64 by cash)))
  change ∀ x ≥ M, χ - ε/64 < f x - x * r ∧ f x - x * r < χ + ε/64 at hM
  obtain ⟨y, hy⟩ : ∃ y : ℝ, M ≤ (1/2)*y^2 :=
    ⟨M+1, by cash only [sq_nonneg M]⟩
  use y
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 0] with T hT h0
  cash only [hM T hT, hM (0 + (1/2)*y^2) (by cash),
    hM (T + (1/2)*y^2) (by cash), hM (2*T + (1/2)*y^2) (by cash),
    hM (T + (2/3)*y^2) (by cash), hε]

end Tail

/-- The normalized length with a spectator added with old cross vector c
and scalar cross s, then its axis offset increased by a (> -1).
Here `f t` denotes old normalized length at old center A + t[c]. -/
def spec (f : ℝ → ℝ) (s a T : ℝ) : ℝ :=
  let t := a/(1+a)
  let d := T + (s + t*s^2)
  (1+a) * if 0 < d then d * f (t - (1+t*s)^2/d) else 0

private theorem euler_upper {f : ℝ → ℝ} (hm : Monotone f) (t c z : ℝ) {T : ℝ}
    (hT : 0 < T) (hd : 0 < T+z) :
    2 * ((T+z)*f (t - c^2/(T+z))) - ((2*T+z)*f (t - c^2/(2*T+z))) ≤
      z*f (t - c^2/(T+z)) := by
  have h : (2*T+z)*f (t - c^2/(T+z)) ≤ (2*T+z)*f (t - c^2/(2*T+z)) := by
    refine mul_le_mul_of_nonneg_left (hm (sub_le_sub le_rfl ?_)) (by cash)
    exact div_le_div_of_nonneg_left (by cash) hd (by cash)
  cash only [h]

private theorem zero_euler {f : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) (ha : a = -1/(1+s)) {T : ℝ} (hT : 0 < T) :
    2 * spec f s a T - spec f s a (2*T) = 0 := by
  have e : a/(1+a)*s = -1 := by cash
  have z : s + a/(1+a)*s^2 = 0 := by cash
  simp only [spec, e, z, add_zero, ite_eq_left hT, ite_eq_left (show 0 < 2*T by cash),
    add_neg_cancel, zero_pow (by decide : 2 ≠ 0), zero_div]
  cash only

private theorem prev_euler {f : ℝ → ℝ} (hm : Monotone f) (hc : Continuous f)
    {s a m b : ℝ} (hp : 0 < 1+a) (hM : 0 < m)
    (ha : m * (1 + a * (1+s)) = -1) (hb : b < s * f (a/(1+a))) :
    ∀ᶠ T in atTop, b < -m * (2 * spec f s a T - spec f s a (2*T)) := by
  let t := a/(1+a)
  let z := s + t*s^2
  let c := 1 + t*s
  have scale : -m * ((1+a)*z) = s := by
    have hz : (1+a)*z = (1+a)*s + a*s^2 := by cash
    rw [hz]
    cash only [ha]
  have ht : Tendsto (fun T => T + z) atTop atTop :=
    tendsto_atTop_add_const_right _ z tendsto_id
  have hw : Tendsto (fun T => t - c^2/(T+z)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      ((tendsto_const_nhds (x := c^2)).div_atTop ht)
  have hf : Tendsto (fun T => s * f (t - c^2/(T+z))) atTop (𝓝 (s * f t)) :=
    ((hc.tendsto t).comp hw).const_mul s
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0),
    hf.eventually (lt_mem_nhds hb)] with T hT hd hF
  apply lt_of_lt_of_le hF
  change 0 < T + z at hd
  have h2 : 0 < 2*T + z := by cash only [hd,hT]
  unfold spec
  dsimp only
  rw [ite_eq_left hd, ite_eq_left h2]
  have g := mul_le_mul_of_nonpos_left (euler_upper hm t c z hT hd)
    (show -m*(1+a) ≤ 0 by cash)
  cash only [g, scale]

/-- Monomial estimate.

`a` is the source offset on the spectator, `w` the wall thickness,
`m` the degree; the target offset is 0. The degree m monomial image
has length `L` by the monomial identity on a left exact ray. Its Euler
expression is at least the unraised original length up to ε. -/
theorem monomial_estimate {f : ℝ → ℝ} (hm : Monotone f) (hc : Continuous f)
    {s : ℝ} (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w a : ℝ), 0 < m ∧ 0 < w ∧ -1 < a-w ∧ a + m*w = 0 ∧
      ∀ᶠ T : ℝ in atTop,
        let L := fun x => ((m : ℝ)+1)*spec f s a x - m*spec f s (a-w) x
        s * f (-1/s) ≤ 2 * L T - L (2*T) + ε := by
  let a := -1/(1+s)
  have ha0 : a < 0 := by cash
  have ha1 : -1 < a := by cash
  have ha : a * (1+s) = -1 := by cash
  let w : ℕ → ℝ := fun m => -a * (1/m)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-a)
  have ht : Tendsto (fun m => a-w m) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub hw
  have hg : Tendsto (fun m => (a-w m)/(1+(a-w m))) atTop (𝓝 (-1/s)) := by
    rw [show -1/s = a/(1+a) by cash]
    exact ht.div (tendsto_const_nhds.add ht) (by cash)
  have hf := ((hc.tendsto _).comp hg).const_mul s
  obtain ⟨m, hM, hmw, hb⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (lt_mem_nhds ha1)).and
      (hf.eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
  change -1 < a - w m at hmw
  change _ < s * f ((a-w m)/(1+(a-w m))) at hb
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hM
  have he : a + m * w m = 0 := by cash
  refine ⟨m, w m, a, hM, by cash, hmw, he, ?_⟩
  have e := prev_euler hm hc (by cash only [hmw]) hm' (by cash -zeta only [he, ha]) hb
  filter_upwards [eventually_gt_atTop 0, e] with T hT h
  cash only [zero_euler (f := f) hs (a := a) rfl hT, h]

/-- All competitors are asymptotic lower bounds, and some are nearly upper bounds. -/
theorem squeeze {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    (s : Set ℝ)
    (lower : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a ≤ f i + ε)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ a ∈ s, ∀ᶠ i in l, f i ≤ a + ε) :
    Tendsto f l (𝓝 (sSup s)) := by
  obtain ⟨x,hx,hix⟩ := upper 1 zero_lt_one
  have bdd : BddAbove s := by
    refine ⟨x+2, fun a ha => ?_⟩
    obtain ⟨i,h₁,h₂⟩ := ((lower a ha 1 zero_lt_one).and hix).exists
    show a ≤ x + 2
    cash only [h₁,h₂]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b,hb,hab⟩ := exists_lt_of_lt_csSup ⟨x,hx⟩ ha
    exact (lower b hb ((b-a)/2) (by cash only [hab])).mono fun i hi => by cash only [hi,hab]
  · obtain ⟨b,hb,h⟩ := upper ((a-sSup s)/2) (by cash only [ha])
    exact h.mono fun i hi => by cash only [ha,hi,le_csSup bdd hb]

end OAI.NumberTheory.BSD.C05.Calls
