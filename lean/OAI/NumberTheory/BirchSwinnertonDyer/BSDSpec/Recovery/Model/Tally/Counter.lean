module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Fill.Extrapolate

/-!
# Inverting tallies to predict Euler factors

Recover a strip of traces (round an odd part to save one full
order in the noise), extrapolate and convert.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally

/-! ## A small product estimate -/

open Multiset

def plus (s : Multiset ℂ) := (s.map (fun z => 1+z)).prod
def minus (s : Multiset ℂ) := (s.map (fun z => 1-z)).prod
def E (s : Multiset ℂ) := (plus s + minus s)/2
def O (s : Multiset ℂ) := (plus s - minus s)/2

lemma step {a b z : ℂ} {A B r : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hz : ‖z‖ ≤ r) :
    ‖a + z*b‖ ≤ A + r*B :=
  (norm_add_le ..).trans (add_le_add ha ((norm_mul ..).trans_le
    (mul_le_mul hz hb (norm_nonneg _) ((norm_nonneg _).trans hz))))

lemma parity {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ r) :
    ‖E s‖ ≤ 2^s.card ∧
    ‖O s‖ ≤ 2^s.card * r ∧
    ‖E s - 1‖ ≤ 2^s.card * r^2 ∧
    ‖O s - s.sum‖ ≤ 2^s.card * r^3 := by
  induction s using Multiset.induction_on with
  | empty =>
    have he : E 0 = 1 := by norm_num [E, plus, minus]
    have ho : O 0 = 0 := by simp [O, plus, minus]
    rw [he, ho]
    simp [hr, pow_nonneg hr]
  | @cons z s ih =>
    obtain ⟨he,ho,hE,hO⟩ := ih (fun y hy => h y (mem_cons_of_mem hy))
    have hz := h z (mem_cons_self ..)
    have recurrences :
        E (z ::ₘ s) = E s + z * O s ∧ O (z ::ₘ s) = O s + z * E s := by
      simp only [E,O,plus,minus,map_cons,prod_cons]
      constructor <;> ring
    rw [card_cons, pow_succ, recurrences.1, recurrences.2, sum_cons]
    have hoo : ‖O s‖ ≤ 2^s.card :=
      ho.trans (mul_le_of_le_one_right (by positivity) hr')
    refine ⟨(step he hoo (hz.trans hr')).trans_eq (by ring),
      (step ho he hz).trans_eq (by ring), ?_, ?_⟩
    · rw [add_sub_right_comm]
      exact (step hE ho hz).trans_eq (by ring)
    · rw [show O s + z * E s - (z + s.sum) =
        O s - s.sum + z * (E s - 1) by ring]
      exact (step hO hE hz).trans_eq (by ring)

lemma ratio (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) :
    minus (s.map (· ^ 2)) / minus s = plus s := by
  induction s using Multiset.induction_on with
  | empty => simp [minus, plus]
  | @cons z s ih =>
    specialize ih (fun y hy => h y (mem_cons_of_mem hy))
    have hz : z ≠ 1 := ne_of_apply_ne norm (by simpa using (h z (mem_cons_self ..)).ne)
    have hz' : (1-z^2)/(1-z) = 1+z :=
      (div_eq_iff (sub_ne_zero.mpr hz.symm)).mpr (by ring)
    simp only [minus,plus,map_cons,prod_cons] at ih ⊢
    rw [mul_div_mul_comm, hz', ih]

/-! ## The odd part recovers traces -/

def cloud (T : Target) (p k : ℕ) : Multiset ℂ :=
  (eigen (T.P p)).map (fun z : ℂ => (z/p)^k)

def start (g : ℕ) := 4 * (g+1)

variable {T : Target} {p k : ℕ}

lemma sum_cloud (hp : p.Prime) :
    (p:ℂ)^k * (cloud T p k).sum = T.t p k := by
  rw [cloud, T.t_cast, powers, ← Multiset.sum_map_mul_left]
  have : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [div_pow, mul_div_cancel₀ _ (pow_ne_zero k this)]

lemma radius (hp : p.Prime) : ∀ z ∈ cloud T p k, ‖z‖ ≤ ((Real.sqrt p)^k)⁻¹ := by
  intro _ h0
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp h0
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [norm_pow, norm_div, Complex.norm_natCast, ← inv_pow]
  gcongr
  rw [div_le_iff₀ hp', inv_mul_eq_div]
  exact (T.weil _ _ hz).trans
    ((le_div_iff₀ (by positivity)).mpr (Real.mul_self_sqrt hp'.le).le)

lemma sqrt_large (hp : p.Prime) {g : ℕ} (hk : start g ≤ k) :
    2 ^ (2*g)*2 < Real.sqrt p ^ k := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    (2:ℝ)^(2*g)*2 < 2^(2*g+2) := by
      rw [← pow_succ]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ (p:ℝ)^(2*g+2) := by gcongr
    _ = Real.sqrt p ^ (start g) := by
      rw [show start g = 2*(2*g+2) by unfold start; omega, pow_mul,
        Real.sq_sqrt (by positivity)]
    _ ≤ _ := pow_le_pow_right₀ ((Real.one_le_sqrt).mpr (by linarith)) hk

lemma small (hp : p.Prime) (hk : start T.g ≤ k) :
    ‖(p:ℂ)^k * O (cloud T p k) - T.t p k‖ < 1/2 := by
  let s := cloud T p k
  let q := Real.sqrt p ^ k
  have h : (2:ℝ)^s.card * 2 < q := by
    have hs : s.card ≤ 2*T.g := by
      dsimp [s, cloud]
      rw [card_map, card_eigen (T.constant p)]
      exact T.degree p
    apply lt_of_le_of_lt _ (sqrt_large hp hk)
    gcongr
    norm_num
  have hq : 1 < q := by
    have : (1:ℝ) ≤ 2^s.card := one_le_pow₀ (by norm_num)
    linarith
  have hq' := one_pos.trans hq
  have heq : (p:ℝ)^k = q^2 := by
    dsimp [q]
    rw [pow_right_comm, Real.sq_sqrt (by positivity)]
  rw [← sum_cloud hp, ← mul_sub, norm_mul, norm_pow, Complex.norm_natCast, heq]
  calc
    _ ≤ q^2 * (2^s.card * q⁻¹^3) :=
      mul_le_mul_of_nonneg_left
        (parity (by positivity) (inv_le_one_of_one_le₀ hq.le) s (radius hp)).2.2.2 (sq_nonneg _)
    _ = 2^s.card / q := by field_simp
    _ < 1/2 := by rwa [div_lt_div_iff₀ hq' (by norm_num), one_mul]

lemma round_exact {x : ℚ} {n : ℤ} (h : ‖(x:ℂ)-n‖ < 1/2) :
    round x = n := by
  have h' : ‖(x:ℝ)-n‖ < 1/2 := by
    rw [← Complex.norm_real]
    simpa using h
  rw [Real.norm_eq_abs] at h'
  have : |x-n| < 1/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact h'
  rw [abs_lt] at this
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

lemma recover (hp : p.Prime) (hk : start T.g ≤ k)
    (x y : ℚ) (hx : (x:ℂ) = minus (cloud T p k)) (hy : (y:ℂ) = minus (cloud T p (k*2))) :
    round ((p:ℚ)^k * ((y/x-x)/2)) = T.t p k := by
  apply round_exact
  have h : cloud T p (k*2) = (cloud T p k).map (· ^ 2) := by
    simp [cloud, pow_mul]
  push_cast
  rw [hx, hy, h, ratio]
  · exact small hp hk
  intro z hz
  have h1 : 1 < Real.sqrt p ^ k := by
    have := sqrt_large hp hk
    have h2 : (1:ℝ) ≤ 2^(2*T.g) := one_le_pow₀ (by norm_num)
    linarith
  exact (radius hp z hz).trans_lt (inv_lt_one_of_one_lt₀ h1)

/-! ## Prediction -/

open FP

variable (t : Tally)

/-- Predicted normalized extension count. As in Tally, the inputs
include model address and budget. -/
def value (a p b k : ℕ) : ℚ :=
  t.run (a,p,k,b) / (p:ℚ)^(k * (modelAt a).g)

def sample (a p b k : ℕ) : ℤ :=
  let x := t.value a p b k
  let y := t.value a p b (k*2)
  round ((p:ℚ)^k * ((y/x-x)/2))

def predict (a p b : ℕ) : List ℤ :=
  let g := (modelAt a).g
  ofTrace (2*g) (fun j =>
    Box.Fill.trace (2*g) (start g) j (fun i => t.sample a p b (start g+i)))

lemma fast_predict : F (fun v : ℕ × ℕ × ℕ => t.predict v.1 v.2.1 v.2.2) := by
  have := t.fast_run
  unfold predict start sample value
  fun_prop

lemma value_eq {a : ℕ} (hg : (modelAt a).g = T.g)
    (hp : p.Prime) (hc : (modelAt a).Counted T p)
    (hk : 0 < k) (hb : k ≤ 48 * (T.g+1)) :
    (t.value a p (p^t.order a) k : ℂ) = minus (cloud T p k) := by
  obtain ⟨K, _, hK, h⟩ := t.correct a p k hp hk (hg.symm ▸ hb)
  rw [value, h, hg]
  push_cast
  rw [hc k hk K hK, minus, cloud, map_map]
  rfl

lemma predict_eq (a : ℕ) (T : Target) (p : ℕ) (hg : (modelAt a).g = T.g)
    (hp : p.Prime) (hc : (modelAt a).Counted T p) :
    t.predict a p (p^t.order a) = row (T.P p) := by
  simp only [predict, hg]
  apply T.ofTrace_t _ _ _ (T.degree p)
  intro j _ _
  apply Box.Fill.trace_t le_rfl
  intro i hi
  refine recover hp (Nat.le_add_right ..) _ _
    (t.value_eq hg hp hc ?_ ?_) (t.value_eq hg hp hc ?_ ?_)
  all_goals unfold start; omega

public theorem counter (t : Tally) : Nonempty Counter :=
  ⟨{
    order := t.order
    run v := t.predict v.1 v.2.1 v.2.2
    fast_order := t.fast_order
    fast_run := t.fast_predict
    predicts := t.predict_eq
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Tally
