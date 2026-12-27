module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pure
import Mathlib.RingTheory.Polynomial.Vieta


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Sonar.Postcard.Zeta
open Polynomial

/-! ## Newton -/

private lemma newton {s t : Multiset ℂ} (n : ℕ) (hs : s.card = n) (ht : t.card = n)
    (h : ∀ j ∈ Finset.Icc 1 n, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) :
    s = t := by
  have e (k : ℕ) (hk : k ≤ n) : s.esymm k = t.esymm k := by
    induction k using Nat.strong_induction_on with | h k ih =>
    rcases eq_or_ne k 0 with rfl|hp
    · simp [Multiset.esymm]
    apply mul_left_cancel₀ (by exact_mod_cast hp : (k : ℂ) ≠ 0)
    rw [BSDSpec.Trace.newton_mul_esymm, BSDSpec.Trace.newton_mul_esymm]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha => ?_)
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    rw [ih a.1 ha.2 (by omega), h a.2 (Finset.mem_Icc.mpr (by omega))]
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, ← Polynomial.roots_multiset_prod_X_sub_C t,
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hs, ht]
  refine congrArg Polynomial.roots (Finset.sum_congr rfl fun k hk => ?_)
  rw [e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem eq_of_powers {s t : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) (ht : ∀ z ∈ t, z ≠ 0)
    (n : ℕ) (hs' : s.card ≤ n) (ht' : t.card ≤ n)
    (h : ∀ j ∈ Finset.Icc 1 n, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) :
    s = t := by
  have e : s + Multiset.replicate (n - s.card) 0 = t + Multiset.replicate (n - t.card) 0 := by
    apply newton n (by simp [hs']) (by simp [ht'])
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    simpa [zero_pow (by omega : j ≠ 0)] using h j hj
  have f (m : ℕ) : (Multiset.replicate m (0:ℂ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx hne => hne (Multiset.mem_replicate.mp hx).2
  simpa only [Multiset.filter_add, f, add_zero,
    Multiset.filter_eq_self.mpr hs, Multiset.filter_eq_self.mpr ht] using
    congrArg (Multiset.filter (· ≠ 0)) e

/-! ## Wedge products -/

def wedge (p : ℕ → Prop) [DecidablePred p] (s : Multiset ℂ) : Multiset ℂ :=
  (s.powerset.filter fun t => p t.card).map Multiset.prod

lemma card_wedge (p : ℕ → Prop) [DecidablePred p] (s : Multiset ℂ) :
    (wedge p s).card ≤ 2 ^ s.card := by
  rw [wedge, Multiset.card_map, ← Multiset.card_powerset]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma wedge_cons (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (flip : ∀ n, p (n+1) ↔ q n) (s : Multiset ℂ) (a : ℂ) :
    wedge p (a ::ₘ s) = wedge p s + (wedge q s).map (a * ·) := by
  unfold wedge
  simp [Multiset.powerset_cons, Multiset.filter_map, flip]

lemma wedge_nil (s : Multiset ℂ) : wedge (· = 0) s = {1} := by
  induction s using Multiset.induction_on with
  | empty => simp [wedge, Multiset.filter_singleton]
  | cons a s ih =>
    rw [wedge_cons _ (fun _ => False) (by simp), ih]
    simp [wedge]

lemma wedge_single (s : Multiset ℂ) : wedge (· = 1) s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [wedge, Multiset.filter_singleton]
  | cons a s ih =>
    rw [wedge_cons _ (· = 0) (by simp), ih, wedge_nil, add_comm]
    simp

lemma powers (s : Multiset ℂ) (j : ℕ) :
    (s.map (1 - · ^ j)).prod =
      ((wedge Even s).map (· ^ j)).sum - ((wedge Odd s).map (· ^ j)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [wedge, Multiset.filter_singleton]
  | cons a s ih =>
    rw [wedge_cons Even Odd (by simp [Nat.even_add_one]), wedge_cons Odd Even (by simp [Nat.odd_add_one]),
      Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
    ring

variable {r : ℝ} {s t : Multiset ℂ}

lemma product_norm (hs : ∀ z ∈ s, ‖z‖ = r) {u} (hu : u ∈ s.powerset) :
    ‖u.prod‖ = r ^ u.card := by
  change normHom u.prod = _
  rw [map_multiset_prod,
    Multiset.map_congr (s := u) (f := ⇑normHom) (g := fun _ => r) rfl (fun x hx => hs x
      (Multiset.subset_of_le (Multiset.mem_powerset.mp hu) hx))]
  simp

lemma wedge_ne (hr : 0 < r) (hs : ∀ z ∈ s, ‖z‖ = r) (p : ℕ → Prop) [DecidablePred p] :
    ∀ z ∈ wedge p s, z ≠ 0 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  rw [← norm_pos_iff, product_norm hs (Multiset.mem_filter.mp hu).1]
  positivity

lemma singleton_layer (hr : 0 < r) (hr' : r ≠ 1) (hs : ∀ z ∈ s, ‖z‖ = r) :
    (wedge Odd s).filter (‖·‖ = r) = s ∧ (wedge Even s).filter (‖·‖ = r) = 0 := by
  have e (u) (hu : u ∈ s.powerset) : ‖u.prod‖ = r ↔ u.card = 1 := by
    rw [product_norm hs hu]
    simpa using (pow_right_injective₀ hr hr').eq_iff (a := u.card) (b := 1)
  constructor
  · refine Eq.trans ?_ (wedge_single s)
    unfold wedge
    rw [Multiset.filter_map, Multiset.filter_filter]
    apply congrArg _
    refine Multiset.filter_congr fun u hu => ?_
    rw [Function.comp_apply, e u hu, and_iff_left_of_imp]
    exact fun h => by rw [h]; decide
  · rw [Multiset.filter_eq_nil]
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨hu,h⟩ := Multiset.mem_filter.mp hu
    rw [e u hu]
    exact fun he => (by decide : ¬ Even (1 : ℕ)) (he ▸ h)

/-- The initial counts determine the pure roots. -/
theorem recover (hr : 0 < r) (hr' : r ≠ 1)
    (hs : ∀ z ∈ s, ‖z‖ = r) (ht : ∀ z ∈ t, ‖z‖ = r)
    (n : ℕ) (hn : 2 ^ s.card + 2 ^ t.card ≤ n)
    (h : ∀ j ∈ Finset.Icc 1 n, (s.map (1 - · ^ j)).prod = (t.map (1 - · ^ j)).prod) :
    s = t := by
  have cross : wedge Odd s + wedge Even t = wedge Even s + wedge Odd t := by
    apply eq_of_powers _ _ n
    · rw [Multiset.card_add]
      exact (Nat.add_le_add (card_wedge ..) (card_wedge ..)).trans hn
    · rw [Multiset.card_add]
      exact (Nat.add_le_add (card_wedge ..) (card_wedge ..)).trans hn
    · intro j hj
      have hj' := h j hj
      rw [powers, powers] at hj'
      simp only [Multiset.map_add, Multiset.sum_add]
      linear_combination -hj'
    · exact fun z hz => (Multiset.mem_add.mp hz).elim (wedge_ne hr hs _ z) (wedge_ne hr ht _ z)
    · exact fun z hz => (Multiset.mem_add.mp hz).elim (wedge_ne hr hs _ z) (wedge_ne hr ht _ z)
  simpa only [Multiset.filter_add, singleton_layer hr hr' hs, singleton_layer hr hr' ht,
    add_zero, zero_add] using congrArg (Multiset.filter (‖·‖ = r)) cross

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Sonar.Postcard.Zeta
