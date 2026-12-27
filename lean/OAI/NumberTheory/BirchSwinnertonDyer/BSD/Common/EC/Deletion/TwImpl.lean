module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors

import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Euler continuation and deletion

The continuation predicates to compare are on the closed half-plane;
we use analyticity at each point and the identity theorem.
Deleting one bounded factor preserves existence in **both**
directions (nonvanishing). So no continuation hypotheses needed for
the deletion rule, which survives the zero fallback.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Deletion

open Nat (Primes)
open Polynomial Modular

theorem twist_an {E T : EC ℚ} {d : ℕ} {χ : DirichletCharacter ℤ d}
    (h : E.Twist T χ) (n : ℕ) : T.an n = χ n * E.an n := by
  have hdet (q : Primes) : T.detCoeff q = χ q.val ^ 2 * E.detCoeff q := by
    unfold detCoeff
    rw [h.2]
    by_cases hx : χ q.val = 0
    · simp [hx]
    rcases Int.isUnit_iff.mp ((MulChar.apply_ne_zero_iff.mp hx).map χ) with h' | h' <;>
      simp [h']
  induction n using Blend.induction with
  | hz => rw [(Factors.law T).zero, (Factors.law E).zero, mul_zero]
  | ho => rw [(Factors.law T).one, (Factors.law E).one, Nat.cast_one, map_one, mul_one]
  | hs q n hn hd =>
    rw [(Factors.law T).recu, (Factors.law E).recu, hn, hd, h.1, hdet, Nat.cast_mul, map_mul]
    split_ifs with hq
    · have hn' : χ n = χ q.val * χ ↑(n / q.val) := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hq]
      rw [hn']
      ring
    · ring

variable (E : EC ℚ) {q : Primes} {S : Finset Primes} {u v : Primes → ℂ}

private theorem factor (q : Primes) (x : ℂ) {l r : ℂ}
    (ha : l + r = E.ap q) (hm : l * r = E.detCoeff q) :
    aeval x (E.eulerPoly q) = (1-l*x)*(1-r*x) := by
  simp [eulerPoly, ← ha, ← hm]
  ring

private theorem ne (q : Primes) {x : ℂ} (hx : ‖x‖ ≤ 1 / q.val) :
    aeval x (E.eulerPoly q) ≠ 0 := by
  have hq : (1:ℝ) < q.val := by exact_mod_cast q.prop.one_lt
  have h {z : ℂ} (hz : ‖z‖ ≤ (q.val : ℝ) ^ (1/2:ℝ)) : 1 - z*x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply lt_irrefl (1:ℝ)
    calc
      1 = ‖z‖ * ‖x‖ := by rw [← norm_mul, ← he, norm_one]
      _ ≤ (q.val : ℝ) ^ (1/2:ℝ) * (1 / q.val) := by gcongr
      _ < 1 := by
        rw [← mul_div_assoc, mul_one, div_lt_one (by linarith)]
        exact Real.rpow_lt_self_of_one_lt hq (by norm_num)
  obtain ⟨l,r,ha,hm,hl,hr⟩ := Factors.pair E q
  rw [factor E q x ha hm]
  exact mul_ne_zero (h hl) (h hr)

theorem aeval_eulerPoly_ne_zero (q : Primes) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    aeval (x / (q.val:ℂ)) (E.eulerPoly q) ≠ 0 := by
  apply ne
  rw [norm_div, Complex.norm_natCast]
  gcongr

theorem twS_eq {F : ℂ → ℂ} (h : E.TwSContinues S u F) : E.twS S u = F 1 := by
  have ex : ∃ G, E.TwSContinues S u G := ⟨F,h⟩
  rw [twS, _root_.dite_eq_left ex]
  refine ex.choose_spec.analytic.eqOn_of_preconnected_of_eventuallyEq h.analytic
    ?_ (z₀ := 2) ?_ ?_ (by simp)
  · exact (convex_halfSpace_ge Complex.reCLM.isLinear 1).isPreconnected
  · norm_num
  · have : ∀ᶠ s : ℂ in nhds 2, 3/2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [this] with s hs
    exact (ex.choose_spec.euler s hs).unique (h.euler s hs)

private theorem congr {F : ℂ → ℂ} (h : ∀ q, q ∉ S → u q = v q)
    (hF : E.TwSContinues S u F) : E.TwSContinues S v F := by
  refine ⟨hF.analytic, fun s hs => ?_⟩
  convert hF.euler s hs using 1
  ext q
  split_ifs with hq
  · rfl
  · rw [h q hq]

theorem twS_congr (h : ∀ q, q ∉ S → u q = v q) : E.twS S u = E.twS S v := by
  by_cases ex : ∃ F, E.TwSContinues S u F
  · rw [twS_eq E ex.choose_spec, twS_eq E (congr E h ex.choose_spec)]
  have ev : ¬ ∃ F, E.TwSContinues S v F := by
    rintro ⟨F,hF⟩
    exact ex ⟨F, congr E (fun q hq => (h q hq).symm) hF⟩
  simp [twS,ex,ev]

theorem twS_insert (hq : q ∉ S) (hu : ‖u q‖ ≤ 1) :
    E.twS (insert q S) u =
      aeval (u q / (q.val:ℂ)) (E.eulerPoly q) * E.twS S u := by
  let g (s : ℂ) := aeval (u q / (q.val:ℂ)^s) (E.eulerPoly q)
  have ag : AnalyticOnNhd ℂ g {s | 1 ≤ s.re} := by
    intro s _
    obtain ⟨l,r,ha,hm,-⟩ := Factors.pair E q
    unfold g
    simp_rw [factor E q _ ha hm]
    have a : AnalyticAt ℂ (fun t => u q / (q.val:ℂ)^t) s := by
      simp_rw [div_eq_mul_inv, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (by exact_mod_cast q.prop.ne_zero : (q.val : ℂ) ≠ 0)]
      exact analyticAt_const.fun_mul
        (analyticAt_const.fun_mul analyticAt_id.neg).cexp
    exact (analyticAt_const.sub (analyticAt_const.mul a)).mul
      (analyticAt_const.sub (analyticAt_const.mul a))
  have ng (s : ℂ) (hs : 1 ≤ s.re) : g s ≠ 0 := by
    apply ne
    rw [norm_div, Complex.norm_natCast_cpow_of_pos q.prop.pos]
    have h : (1:ℝ) < q.val := by exact_mod_cast q.prop.one_lt
    exact div_le_div₀ (by norm_num) hu (by linarith) (Real.self_le_rpow_of_one_le h.le hs)
  by_cases ex : ∃ F, E.TwSContinues S u F
  · obtain ⟨F,hF⟩ := ex
    have hG : E.TwSContinues (insert q S) u (g * F) := by
      refine ⟨ag.mul hF.analytic, fun s hs => ?_⟩
      rw [Pi.mul_apply]
      convert (hasProd_ite_eq q (g s)).mul (hF.euler s hs) using 1
      funext p
      by_cases h : p = q
      · subst p
        rw [_root_.ite_eq_left (Finset.mem_insert_self ..), _root_.ite_eq_left rfl, _root_.ite_eq_right hq]
        exact (mul_inv_cancel₀ (ng s (by linarith))).symm
      · simp [h]
    rw [twS_eq E hG, twS_eq E hF, Pi.mul_apply]
    simp [g]
  have ev : ¬ ∃ G, E.TwSContinues (insert q S) u G := by
    rintro ⟨G,hG⟩
    apply ex
    refine ⟨g⁻¹ * G, (ag.inv ng).mul hG.analytic, fun s hs => ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply]
    convert (hasProd_ite_eq q (g s)⁻¹).mul (hG.euler s hs) using 1
    funext p
    by_cases h : p = q
    · subst p
      rw [_root_.ite_eq_left rfl, _root_.ite_eq_left (Finset.mem_insert_self ..), _root_.ite_eq_right hq, mul_one]
    · simp [h]
  simp [twS,ex,ev]

theorem twS_mono {T : Finset Primes} (h : S ⊆ T)
    (hu : ∀ q ∈ T \ S, ‖u q‖ ≤ 1) :
    E.twS T u =
      (∏ q ∈ T \ S, aeval (u q / (q.val:ℂ)) (E.eulerPoly q)) * E.twS S u := by
  suffices E.twS ((T \ S) ∪ S) u =
      (∏ q ∈ T \ S, aeval (u q / (q.val:ℂ)) (E.eulerPoly q)) * E.twS S u by
    rwa [Finset.sdiff_union_of_subset h] at this
  generalize hd : T \ S = D
  have hD : D ⊆ T \ S := by rw [hd]
  clear hd
  induction D using Finset.induction_on with
  | empty => simp
  | insert q D hq ih =>
    obtain ⟨hq',hD⟩ := Finset.insert_subset_iff.mp hD
    have hnot : q ∉ D ∪ S := by simpa [hq] using (Finset.mem_sdiff.mp hq').2
    rw [Finset.insert_union, Finset.prod_insert hq, twS_insert E hnot (hu q hq'), ih hD, mul_assoc]

section

variable {d : ℕ} (χ : DirichletCharacter ℂ d)

private noncomputable def bend (l : ℕ →*₀ ℂ) : ℕ →*₀ ℂ where
  toFun n := χ n * l n
  map_zero' := by simp
  map_one' := by simp
  map_mul' n m := by rw [Nat.cast_mul, map_mul, map_mul, mul_mul_mul_comm]

private lemma bend_small {l : ℕ →*₀ ℂ} (h : Blend.Small l) :
    Blend.Small (bend χ l) := by
  intro q
  change ‖χ q.val * l q‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h q)

private lemma bend_coeff (l r : ℕ →*₀ ℂ) (n : ℕ) :
    Blend.coeff (bend χ l) (bend χ r) n = χ n * Blend.coeff l r n := by
  unfold Blend.coeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  obtain ⟨rfl,-⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  rw [Nat.cast_mul, map_mul, mul_mul_mul_comm]
  rfl

theorem euler_tw {s : ℂ} (hs : 3/2 < s.re) :
    ∃ x, HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) x ∧
      HasProd (fun q : Primes => (aeval (χ q.val / (q.val:ℂ)^s) (E.eulerPoly q))⁻¹) x := by
  obtain ⟨l,r,h⟩ := Blend.exists_roots (Factors.pair E)
  obtain ⟨x,hx,hp⟩ := Blend.matches_prod _ _
    (bend_small χ h.small_left) (bend_small χ h.small_right) hs
  refine ⟨x, ?_, ?_⟩
  · simpa only [bend_coeff, ← h.law_iff.mp (Factors.law E)] using hx
  · convert hp using 1
    funext q
    rw [factor E q _ (h.add q) (h.mul q), ← mul_inv]
    have eq (z : ℕ →*₀ ℂ) : bend χ z q = χ q.val * z q := rfl
    rw [eq, eq]
    ring_nf

theorem of_dirichlet
    (hm : ∀ q : Primes, χ q.val = if q ∈ S then 0 else u q)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F {s | 1 ≤ s.re})
    (hs : ∀ s : ℂ, 3/2 < s.re →
      HasSum (fun n : ℕ => χ n * E.an n / (n:ℂ)^s) (F s)) :
    E.TwSContinues S u F := by
  refine ⟨hF, fun s h => ?_⟩
  obtain ⟨x,hx,hp⟩ := euler_tw E χ h
  rw [(hs s h).unique hx]
  convert hp using 1
  funext q
  rw [hm]
  split_ifs <;> simp [eulerPoly]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Deletion
