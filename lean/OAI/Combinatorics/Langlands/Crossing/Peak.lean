module

public import OAI.Combinatorics.Langlands.Crossing.Entropy
import Mathlib.Tactic.LinearCombination

/-!
# Two nearby widths with second-order control
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing

open Filter Real Topology

/-- Radius x, log-volume F(x). -/
def F (x : ℝ) : ℝ := log (volume x)

def err (L t : ℝ) : ℝ := F (t*L^2) / L^2 - t

theorem err_small {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc (T/2) (2*T), |err L t| ≤ r := by
  have hp : 0 < 2*T := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp volume_asymptotic) (r/(2*T)) (by positivity))
  have hlim : Tendsto (fun L : ℝ => (T/2) * L^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [hlim.eventually (eventually_ge_atTop a), eventually_gt_atTop 0] with L hL hL'
  intro t ht
  have tp : 0 < t := (half_pos hT).trans_le ht.1
  have h : |F (t*L^2) / (t*L^2) - 1| < r/(2*T) :=
    ha _ (hL.trans (mul_le_mul_of_nonneg_right ht.1 (by positivity)))
  rw [show err L t = (F (t*L^2) / (t*L^2) - 1) * t by unfold err; field_simp,
    abs_mul, abs_of_pos tp]
  exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans ((lt_div_iff₀ hp).mp h).le

def score (T ε L t : ℝ) := err L t - ε * (t-T)^2

def Optimal (T ε L t : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (T/2) (2*T), score T ε L u ≤ score T ε L t + (1/4)/L^2

/-- Peak selection. -/
theorem peak {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ t : ℝ → ℝ, Tendsto t atTop (𝓝 T) ∧ ∀ᶠ L in atTop, Optimal T ε L (t L) := by
  let I := Set.Icc (T/2) (2*T)
  have hI : T ∈ I := ⟨by linarith,by linarith⟩
  have ex : ∀ᶠ L in atTop, ∃ t ∈ I, Optimal T ε L t := by
    filter_upwards [err_small hT one_pos, eventually_gt_atTop 0] with L hb hL
    let s := score T ε L '' I
    have ne : s.Nonempty := ⟨_,_,hI,rfl⟩
    have bd : BddAbove s := by
      refine ⟨1,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact le_trans (sub_le_self _ (mul_nonneg hε.le (sq_nonneg _))) (le_of_abs_le (hb x hx))
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne
      (sub_lt_self _ (show 0 < (1/4)/L^2 by positivity))
    exact ⟨x,hx,fun y hy => (le_csSup bd ⟨y,hy,rfl⟩).trans (sub_le_iff_le_add.mp h.le)⟩
  let t L := Classical.epsilon (fun t => t ∈ I ∧ Optimal T ε L t)
  have ht : ∀ᶠ L in atTop, t L ∈ I ∧ Optimal T ε L (t L) :=
    ex.mono (fun _ h => Classical.epsilon_spec h)
  refine ⟨t,Metric.tendsto_nhds.mpr ?_,ht.mono (fun _ h => h.2)⟩
  intro r hr
  have hp : 0 < ε*r^2/3 := by positivity
  have hlim : Tendsto (fun L : ℝ => (1/4)/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  filter_upwards [err_small hT hp, hlim.eventually (gt_mem_nhds hp), ht] with L herr hL h
  have hh := h.2 T hI
  unfold score at hh
  have hsq : ε * (t L - T)^2 < ε*r^2 := by
    linear_combination (abs_le.mp (herr T hI)).1 + (abs_le.mp (herr _ h.1)).2 + hh + hL
  rw [Real.dist_eq]
  exact (sq_lt_sq.mp (lt_of_mul_lt_mul_left hsq hε.le)).trans_eq (abs_of_pos hr)

def slope (T ε t : ℝ) := 1 + 2*ε*(t - T)

theorem Optimal.step {T ε L t d : ℝ} (h : Optimal T ε L t)
    (hL : 0 < L) (hd : t + d/L ∈ Set.Icc (T/2) (2*T)) :
    F (t*L^2 + d*L) ≤ F (t*L^2) + slope T ε t * (d*L) + ε*d^2 + 1/4 := by
  have hh := h _ hd
  unfold score err at hh
  rw [show (t + d/L)*L^2 = t*L^2 + d*L by field_simp] at hh
  unfold slope
  field_simp at hh ⊢
  linear_combination hh

def tangent (T ε t L : ℝ) := 2 * (t*L^2) / slope T ε t

theorem Optimal.near {T ε L t b c a : ℝ} (h : Optimal T ε L t)
    (hL : 0 < L) (hs : 0 < slope T ε t)
    {d : ℝ} (he : d = (a + c/L) / slope T ε t)
    (hd : t + d/L ∈ Set.Icc (T/2) (2*T))
    (hε : ε*d^2 ≤ 1/2)
    (hb : b^2 + entropy^2/L^2 ≤ 2*t*(c / slope T ε t) + d^2) :
    ∃ y, F y ≤ F (t*L^2) + a*L + (c + 3/4) ∧
      (t*L^2)^2 + tangent T ε t L*(a*L) + (b*L)^2 + entropy^2 ≤ y^2 := by
  refine ⟨_,(h.step hL hd).trans ?_,?_⟩
  · have : slope T ε t * (d*L) = a*L + c := by rw [he]; field_simp
    linear_combination this + hε
  · have hs' : tangent T ε t L*(a*L) + L^2*(2*t*(c / slope T ε t)) = 2*(t*L^2)*(d*L) := by
      rw [he,tangent]; field_simp
    linear_combination hs' + L^2*hb - mul_div_cancel₀ (entropy^2) (show L^2 ≠ 0 by positivity)

theorem near_eventually {T b α ε c : ℝ} (hT : 0 < T)
    (hε : ε*α^2 < 1/2) (hc : b^2 < 2*T*c + α^2)
    {t : ℝ → ℝ} (ht : Tendsto t atTop (𝓝 T))
    (ho : ∀ᶠ L in atTop, Optimal T ε L (t L))
    {ι : Type*} {l : Filter ι} {A L : ι → ℝ}
    (hA : Tendsto A l (𝓝 α)) (hL : Tendsto L l atTop) :
    ∀ᶠ i in l, ∃ y,
      F y ≤ F (t (L i)*(L i)^2) + A i*L i + (c + 3/4) ∧
      (t (L i)*(L i)^2)^2 + tangent T ε (t (L i)) (L i) * (A i*L i) +
        (b*L i)^2 + entropy^2 ≤ y^2 := by
  have H := ht.comp hL
  let s i := slope T ε (t (L i))
  let d i := (A i + c/L i) / s i
  have S : Tendsto s l (𝓝 1) := by
    simpa [s,slope] using ((H.sub_const T).const_mul (2*ε)).const_add 1
  have D : Tendsto d l (𝓝 α) := by
    simpa only [add_zero,div_one] using! (hA.add ((tendsto_const_nhds (x := c)).div_atTop hL)).div S one_ne_zero
  have lhs := ((tendsto_const_nhds (x := entropy^2)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL)).const_add (b^2)
  have rhs := ((H.const_mul 2).mul
    ((tendsto_const_nhds (x := c)).div S one_ne_zero)).add (D.pow 2)
  have near := H.add (D.div_atTop hL)
  rw [add_zero] at lhs near
  rw [div_one] at rhs
  filter_upwards [hL.eventually ho, hL.eventually (eventually_gt_atTop 0),
    S.eventually (lt_mem_nhds one_pos),
    near.eventually (Icc_mem_nhds (half_lt_self hT) (show T < 2*T by linarith)),
    ((D.pow 2).const_mul ε).eventually (ge_mem_nhds hε),
    lhs.eventually_lt rhs hc] with i hi hL' hs hd hε' hb
  exact hi.near hL' hs rfl hd hε' hb.le

/-- Around the chosen peak we can pick shifted baths for both orders,
with a single integer weight shift D. -/
public theorem shifts {T : ℝ} (hT : 0 < T) (b α : ℝ) :
    ∃ x : ℝ → ℝ, Tendsto (fun L => log (volume (x L))/L^2) atTop (𝓝 T) ∧
      ∀ᶠ i in (atTop : Filter ℝ) ×ˢ 𝓝 α,
        let L := i.1
        let z := i.2 * L
        let cost := 1 + (b^2-α^2)/(2*T)
        ∃ (D : ℤ) (y y' : ℝ),
          (x L)^2 + D*entropy^2 + (b*L)^2 ≤ y^2 ∧
          (x L)^2 - D*entropy^2 + (b*L)^2 ≤ y'^2 ∧
          log (volume y) ≤ log (volume (x L)) - z + cost ∧
          log (volume y') ≤ log (volume (x L)) + z + cost := by
  let c := (b^2-α^2)/(2*T) + 1/4
  have hc : b^2 < 2*T*c + α^2 := by
    rw [show 2*T*c = (b^2-α^2) + T/2 by dsimp [c]; field_simp; ring]
    linarith
  let ε := (1/2)/(1+α^2)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε*α^2 < 1/2 := by
    dsimp [ε]
    field_simp; linarith
  obtain ⟨t,ht,ho⟩ := peak hT hε
  refine ⟨fun L => t L * L^2, ?_, ?_⟩
  · have h := (volume_asymptotic.comp (ht.pos_mul_atTop hT
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))).mul ht
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hT), eventually_gt_atTop 0] with L ht' hL
    dsimp; field_simp
  have hA : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 α) _ := tendsto_snd
  have he' : ε*(-α)^2 < 1/2 := by rwa [neg_sq]
  have hc' : b^2 < 2*T*c + (-α)^2 := by rwa [neg_sq]
  filter_upwards [near_eventually hT he' hc' ht ho hA.neg tendsto_fst,
    near_eventually hT he hc ht ho hA tendsto_fst] with i h h'
  obtain ⟨y,hy,hb⟩ := h
  obtain ⟨y',hy',hb'⟩ := h'
  rw [neg_mul] at hy hb
  have fee : c + 3/4 = 1 + (b^2-α^2)/(2*T) := by dsimp [c]; ring
  rw [fee] at hy hy'
  let r := tangent T ε (t i.1) i.1 * (-(i.2 * i.1))
  have hp : 0 < entropy^2 := pow_pos entropy_pos _
  refine ⟨⌊r/entropy^2⌋,y,y',?_,?_,?_,hy'⟩
  · linear_combination hb + (le_div_iff₀ hp).mp (Int.floor_le (r/entropy^2)) + hp
  · linear_combination hb' + (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (r/entropy^2))
  · rw [sub_eq_add_neg]; exact hy

end OAI.Combinatorics.Langlands.Crossing
