module

public import OAI.NumberTheory.BSD.C11.B.Noise
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.BSD.C10.Local.Noise
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup

open MeasureTheory C10
open scoped Real

@[expose] public section

/-- The metrics of interest, additive length units. -/
structure Stats where
  mass : ℝ
  cost : ℝ
  width : ℝ
  /-- Mean minus synthetic mean. -/
  slip : ℝ

def Stats.mse (x : Stats) : ℝ := x.slip ^ 2 / x.mass

def precision (K τ : ℝ) : ℝ := τ / (8*K)

lemma precision_pos {K τ : ℝ} (hK : 1 ≤ K) (hτ : 0 < τ) :
    0 < precision K τ := by unfold precision; cash

def bound (K : ℝ) : ℝ := 16*K^3

lemma le_bound {K : ℝ} (hK : 1 ≤ K) : K ≤ bound K := by unfold bound; cash

variable {R : Type} [Fintype R]

/-- Input inequalities, pointwise in noise. -/
structure Batch (K τ n V : ℝ) (d : R → ℝ) (x : R → Stats) : Prop where
  m_nonneg (r) : 0 ≤ (x r).mass
  c_nonneg (r) : 0 ≤ (x r).cost
  d_nonneg (r) : 0 ≤ d r
  upper (r) : (x r).width ≤ 2*K*n*(x r).mass
  total : ∑ r, (x r).mass = V
  loss : ∑ r, d r * (x r).mass ≤ precision K τ ^ 2 * V
  lower : V*n/(2*K) ≤ ∑ r, (x r).width
  cost : ∑ r, (x r).cost ≤ V*K
  compare (z : R → ℝ) :
    ∑ r, z r * (x r).slip ≤
      (precision K τ * √n) * √(V * ∑ r, z r ^ 2 * (x r).mass)

variable {ι : Type} [Fintype ι]

structure Regular (x : (ι → Θ) → Stats) : Prop where
  mass : Continuous (fun θ => (x θ).mass)
  width : Continuous (fun θ => (x θ).width)
  cost : Continuous (fun θ => (x θ).cost)
  slip : Continuous (fun θ => (x θ).slip)

def avgMass (N : Noise) (x : (ι → Θ) → Stats) : ℝ :=
  N.E (fun θ => (x θ).mass)

/-- Target inequalities in conditional expectation. -/
structure Wins (N : Noise) (K τ n loss : ℝ) (x : (ι → Θ) → Stats) : Prop where
  pos : 0 < avgMass N x
  small : loss < τ ^ 2
  width : n / bound K * avgMass N x ≤ N.E (fun θ => (x θ).width)
  cost : N.E (fun θ => (x θ).cost) ≤ bound K * avgMass N x
  mse : N.E (fun θ => (x θ).mse) ≤ τ ^ 2 * n * avgMass N x

end

private def price (K τ : ℝ) : ℝ := 16*K^2/τ^2

private def profit (K τ n loss : ℝ) (x : Stats) : ℝ :=
  (8*K/n) * x.width - x.mass - K⁻¹ * x.cost -
  price K τ * (loss*x.mass) - (price K τ/n) * x.mse

namespace Batch

variable {R : Type} [Fintype R] {K τ n V : ℝ} {d : R → ℝ}
  {x : R → Stats} (h : Batch K τ n V d x)
include h

private lemma mse_nonneg (r) : 0 ≤ (x r).mse :=
  div_nonneg (sq_nonneg _) (h.m_nonneg r)

/-- Use charge equal to normalized discrepancy. -/
private lemma sum_mse (hn : 0 < n) (hV : 0 < V) :
    ∑ r, (x r).mse ≤ precision K τ ^ 2 * n * V := by
  let E := ∑ r, (x r).mse
  have hE : 0 ≤ E := Finset.sum_nonneg (fun r _ => h.mse_nonneg _)
  have b := h.compare (fun r => (x r).slip / (x r).mass)
  have e₁ (y : Stats) : y.slip / y.mass * y.slip = y.mse := by rw [Stats.mse, sq, div_mul_eq_mul_div]
  have e₂ (y : Stats) : (y.slip / y.mass)^2 * y.mass = y.mse := by
    unfold Stats.mse; cash
  simp only [e₁, e₂] at b
  change E ≤ (precision K τ * √n) * √(V*E) at b
  change E ≤ _
  have u := pow_le_pow_left₀ hE b 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt (mul_nonneg hV.le hE)] at u
  cash -zeta only [u, hE, hV, hn]

private lemma mse_le (hn : 0 < n) (hV : 0 < V) (r : R) :
    (x r).mse ≤ precision K τ ^ 2 * n * V :=
  le_trans (Finset.single_le_sum (f := fun r => (x r).mse)
    (fun r _ => h.mse_nonneg r) (Finset.mem_univ r)) (h.sum_mse hn hV)

private lemma profit_sum (hK : 1 ≤ K) (hτ : 0 < τ) (hn : 0 < n) (hV : 0 < V) :
    V ≤ ∑ r, profit K τ n (d r) (x r) := by
  simp only [profit, Finset.sum_sub_distrib, ← Finset.mul_sum, h.total]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have wm : 4*V ≤ (8*K/n) * ∑ r, (x r).width := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.lower (by positivity))
    apply le_of_eq
    field_simp
    ring
  have cm : K⁻¹ * ∑ r, (x r).cost ≤ V := by cash [h.cost]
  have p : price K τ * precision K τ ^ 2 = 1/4 := by
    unfold price precision
    field_simp; ring
  have p0 : 0 ≤ price K τ := by unfold price; cash
  have dm : price K τ * ∑ r, d r * (x r).mass ≤ V/4 := by
    cash only [p, p0, h.loss]
  have em : (price K τ/n) * ∑ r, (x r).mse ≤ V/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (h.sum_mse hn hV) (div_nonneg p0 hn.le))
    rw [mul_assoc, div_mul_eq_mul_div, ← mul_assoc, p]
    cash only [hn]
  cash only [wm,cm,dm,em,hV]

end Batch

private lemma four_bounds {a b c d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : 0 < s-a-b-c-d) : max (max a b) (max c d) < s := by
  simp only [max_lt_iff]
  exact ⟨⟨by cash, by cash⟩, by cash, by cash⟩

private lemma of_profit_pos {K τ n m w c d e : ℝ}
    (hK : 1 ≤ K) (hτ : 0 < τ) (hn : 0 < n)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : w ≤ 2*K*n*m)
    (hp : 0 < (8*K/n) * w - m - K⁻¹ * c -
      price K τ * (d*m) - (price K τ/n) * e) :
    0 < m ∧ d < τ^2 ∧
      n / bound K * m ≤ w ∧ c ≤ bound K * m ∧ e ≤ τ^2*n*m := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hq : 0 < price K τ := by unfold price; positivity
  have qτ : price K τ * τ^2 = 16*K^2 := div_mul_cancel₀ _ (by positivity)
  have P : max (max m (K⁻¹*c)) (max (price K τ*(d*m)) (price K τ/n*e)) < 8*K/n*w := by
    have hd' : 0 ≤ price K τ * (d*m) := by positivity
    have he' : 0 ≤ price K τ / n * e := by positivity
    have hc' : 0 ≤ K⁻¹ * c := by positivity
    exact four_bounds hm hc' hd' he' hp
  have W : 8*K/n*w ≤ 16*K^2*m := by
    apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
    apply le_of_eq
    field_simp
    ring
  obtain ⟨⟨mm,cc⟩,dd,ee⟩ := show _ from (by simpa only [max_lt_iff] using lt_of_lt_of_le P W)
  have m0 : 0 < m := by cash only [mm,hm]
  refine ⟨m0, ?_, ?_, ?_, ?_⟩
  · rw [← qτ, mul_assoc] at dd
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left dd hq.le) hm
  · have b : 8*K ≤ bound K := by unfold bound; cash only [hK]
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn.le (by positivity) b) hm)
    have a := (max_lt_iff.mp (max_lt_iff.mp P).1).1
    rw [← inv_div, inv_mul_le_iff₀ (by positivity)]
    exact a.le
  · unfold bound; cash only [cc,hk]
  · rw [← qτ, mul_assoc] at ee
    cash only [ee,hq,hn]

section integrate

variable {R ι κ : Type} [Fintype R] [Fintype ι] [Fintype κ] {d : R → ℝ}
  {x : R → (ι → Θ) → Stats}
  (N : Noise) {K τ n V : ℝ} (hn : 0 < n) (hV : 0 < V) (hK : 1 ≤ K) (hτ : 0 < τ)
  (hb : ∀ θ, Batch K τ n V d (fun r => x r θ))
  (hr : ∀ r, Regular (x r))

include hn hV hb hr

private lemma integ_mse (r : R) : Integrable (fun θ => (x r θ).mse) (N.prod ι) := by
  refine (integrable_const (precision K τ ^ 2 * n * V)).mono' ?_ (Filter.Eventually.of_forall fun θ => ?_)
  · exact (((hr r).slip.measurable.pow_const 2).div (hr r).mass.measurable).aestronglyMeasurable
  · rw [Real.norm_of_nonneg ((hb θ).mse_nonneg r)]
    exact (hb θ).mse_le hn hV r

private lemma integ (r : R) :
    Integrable (fun θ => profit K τ n (d r) (x r θ)) (N.prod ι) :=
  let m := N.integrable (hr r).mass
  ((((N.integrable (hr r).width).const_mul _ |>.sub m).sub
    ((N.integrable (hr r).cost).const_mul _)).sub ((m.const_mul _).const_mul _)).sub
    ((integ_mse N hn hV hb hr r).const_mul _)

include hK hτ

private lemma wins {r : R} (hp : 0 < N.E (fun θ => profit K τ n (d r) (x r θ))) :
    Wins N K τ n (d r) (x r) := by
  simp only [profit, Noise.E] at hp
  rw [integral_sub _ ((integ_mse N hn hV hb hr r).const_mul _),
    ← Noise.E, ← Noise.E, N.E_sub, N.E_sub, N.E_sub] at hp
  · simp only [N.E_const_mul] at hp
    have ub := N.E_mono (g := fun θ => 2*K*n*(x r θ).mass) (hr r).width (continuous_const.mul (hr r).mass)
      (fun θ => (hb θ).upper r)
    rw [N.E_const_mul] at ub
    obtain ⟨m,l,w,c,e⟩ := of_profit_pos hK hτ hn
      (integral_nonneg fun θ => (hb θ).m_nonneg r)
      (integral_nonneg fun θ => (hb θ).c_nonneg r)
      ((hb (fun _ => ⟨0, by constructor <;> norm_num⟩)).d_nonneg r)
      (integral_nonneg fun θ => (hb θ).mse_nonneg r)
      ub hp
    exact ⟨m,l,w,c,e⟩
  all_goals try apply N.integrable
  all_goals
    repeat' first
    | apply Continuous.sub
    | apply Continuous.mul
    | exact continuous_const
    | exact (hr r).mass
    | exact (hr r).width
    | exact (hr r).cost

private lemma select_pos : ∃ r, 0 < N.E (fun θ => profit K τ n (d r) (x r θ)) := by
  by_contra! h
  have neg : ∑ r, N.E (fun θ => profit K τ n (d r) (x r θ)) ≤ 0 :=
    Finset.sum_nonpos (fun r _ => h r)
  have i := integ N hn hV hb hr
  apply not_le_of_gt hV
  calc
    V = ∫ _ : ι → Θ, V ∂N.prod ι := (N.E_const V).symm
    _ ≤ ∫ θ, ∑ r, profit K τ n (d r) (x r θ) ∂N.prod ι :=
      integral_mono (integrable_const _) (integrable_finsetSum _ fun r _ => i r)
        (fun θ => (hb θ).profit_sum hK hτ hn hV)
    _ ≤ 0 := by rw [integral_finsetSum _ (fun r _ => i r)]; exact neg

end integrate

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : Noise}

private lemma freeze_pos {f : (ι → Θ) → ℝ} (hi : Integrable f (N.prod ι))
    (hf : 0 < N.E f) (e : κ ↪ ι) :
    ∃ η : (κ → Θ) → (ι → Θ),
      (∀ θ i, η θ (e i) = θ i) ∧
      (∀ j ∉ Set.range e, ∀ θ θ', η θ j = η θ' j) ∧
      Continuous η ∧
      0 < N.E (f ∘ η) := by
  classical
  let J := {j // j ∉ Set.range e}
  let p : κ ⊕ J ≃ ι :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  let s := (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ J => Θ)).symm
  let g := s.trans (MeasurableEquiv.piCongrLeft (fun _ => Θ) p)
  have mp : MeasurePreserving g ((N.prod κ).prod (N.prod J)) (N.prod ι) :=
    (measurePreserving_piCongrLeft (fun _ => N.law) p).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => N.law))
  have int := mp.integral_comp g.measurableEmbedding f
  rw [integral_prod_symm (fun x => f (g x)) (mp.integrable_comp_of_integrable hi)] at int
  obtain ⟨y, hy⟩ : ∃ y, 0 < N.E (fun θ => f (g (θ, y))) := by
    by_contra! h
    apply not_le_of_gt hf
    rw [Noise.E, ← int]
    exact integral_nonpos h
  have app (θ i) : g (θ,y) (p i) = s (θ,y) i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Θ) p (s _) i
  refine ⟨fun θ => g (θ,y), ?_, ?_, ?_, hy⟩
  · intro θ i; beta_reduce; rw [← show p (.inl i) = e i from rfl, app]; rfl
  · intro j hj θ θ'; beta_reduce
    let i := Sum.inr (α := κ) (⟨j,hj⟩ : J)
    rw [← show p i = j from rfl]
    rw [app, app]
    rfl
  · apply continuous_pi; intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    simp only [app]
    cases i with
    | inl i => exact continuous_apply i
    | inr _ => exact continuous_const

variable (N)

/-- Select a record for which we can freeze the non-retained sites
appropriately to get simultaneous estimates on conditional expectations. -/
public theorem select {R : Type} [Fintype R]
    {K τ n V : ℝ} {d : R → ℝ} {x : R → (ι → Θ) → Stats}
    (hK : 1 ≤ K) (hτ : 0 < τ) (hn : 0 < n) (hV : 0 < V)
    (hb : ∀ θ, Batch K τ n V d (fun r => x r θ))
    (hr : ∀ r, Regular (x r)) :
    ∃ r, ∀ {κ : Type} [Fintype κ] (e : κ ↪ ι), ∃ η : (κ → Θ) → (ι → Θ),
      (∀ θ i, η θ (e i) = θ i) ∧
      (∀ j ∉ Set.range e, ∀ θ θ', η θ j = η θ' j) ∧
      Wins N K τ n (d r) (fun θ => x r (η θ)) := by
  obtain ⟨r,hp⟩ := select_pos N hn hV hK hτ hb hr
  refine ⟨r, fun e => ?_⟩
  obtain ⟨η,in₁,out,c,h⟩ := freeze_pos (integ N hn hV hb hr r) hp e
  exact ⟨η,in₁,out,wins N hn hV hK hτ (x := fun r θ => x r (η θ))
    (fun θ => hb (η θ)) (fun r => ⟨(hr r).mass.comp c, (hr r).width.comp c,
      (hr r).cost.comp c, (hr r).slip.comp c⟩) h⟩

end OAI.NumberTheory.BSD.C11.Startup
