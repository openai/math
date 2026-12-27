module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ

/-!
# Uniform reductions

In a normalized sum we can tolerate bounded changes at higher-degree
places, fixed exceptions, and even places over the moving omitted primes.
Also record the normalized consequence of the uniform matrix estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open BSD Abelian Sums Real Filter
open scoped Classical ContDiff

lemma eventually_union (S : Finset Nat.Primes) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z in regions, cost (S ∪ z.2) ≤ z.1 ^ b := by
  filter_upwards [eventually_pos, eventually_cost (half_pos hb),
    eventually_base ((tendsto_rpow_atTop (half_pos hb)).eventually
      (eventually_ge_atTop (max 2 (cost S))))] with z hz hc h
  calc
    _ ≤ cost S + cost z.2 := by
      refine (le_add_of_nonneg_right (b := cost (S ∩ z.2)) ?_).trans
        (Finset.sum_union_inter ..).le
      exact Finset.sum_nonneg fun p _ => log_nonneg (by exact_mod_cast p.prop.one_le)
    _ ≤ z.1 ^ (b/2) * z.1 ^ (b/2) := by
      obtain ⟨h₂, hS⟩ := max_le_iff.mp h
      nlinarith
    _ = _ := by rw [← rpow_add hz, add_halves]

variable (K : Type) [Field K] [NumberField K] [Places K]

section Sparse

private lemma card_cost (S : Finset Nat.Primes) : (S.card : ℝ) ≤ cost S / log 2 := by
  rw [le_div_iff₀ (log_pos (by norm_num)), ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => log_le_log (by norm_num)
    (by exact_mod_cast p.prop.two_le)

private lemma exceptional (Y : ℝ) (S : Finset Nat.Primes) :
    ∃ I : Finset (FPlace K), (I.card : ℝ) ≤
      (cost S / log 2 + √Y) * Module.finrank ℚ K ∧
      ∀ v, (v.q : ℝ) ≤ Y → (v.q = v.p.val → v.p ∈ S) → v ∈ I := by
  let small : Finset Nat.Primes := (Finset.Ioc 0 ⌊√Y⌋₊).subtype Nat.Prime
  let F (p : Nat.Primes) := {v : FPlace K // v.below ℚ = ratPlace p}
  let I (p : Nat.Primes) := Finset.univ.image (fun v : F p => v.val)
  refine ⟨(S ∪ small).biUnion I, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (Finset.card_biUnion_le_card_mul _ _ (Module.finrank ℚ K)
      (fun p _ => Finset.card_image_le.trans (FPlace.card_fiber_le ..)))).trans ?_
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_union_le ..)).trans ?_) (by positivity)
    rw [Nat.cast_add]
    refine add_le_add (card_cost _) ((Nat.cast_le.mpr ?_).trans
      (Nat.floor_le (sqrt_nonneg Y)))
    refine (Finset.card_subtype Nat.Prime (Finset.Ioc 0 ⌊√Y⌋₊)).trans_le ?_
    exact (Finset.card_filter_le ..).trans (by simp)
  · intro v hv h
    refine Finset.mem_biUnion.mpr ⟨v.p, Finset.mem_union.mpr ?_,
      Finset.mem_image.mpr ⟨⟨_, v.below_rat⟩, Finset.mem_univ _, rfl⟩⟩
    by_cases he : v.inertiaDeg ℚ = 1
    · left
      exact h (by rw [v.q_eq_p_pow, he, pow_one])
    · right
      have h2 : v.p.val ^ 2 ≤ v.q := by
        rw [v.q_eq_p_pow]
        exact Nat.pow_le_pow_right v.p.prop.pos (by have := v.inertiaDeg_pos ℚ; omega)
      exact Finset.mem_subtype.mpr (Finset.mem_Ioc.mpr ⟨v.p.prop.pos,
        Nat.le_floor (le_sqrt_of_sq_le ((show (v.p.val : ℝ)^2 ≤ v.q by
          exact_mod_cast h2).trans hv))⟩)

variable {ψ : ℝ → ℂ}

private lemma atom_bound (C : ℝ) (hp : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∃ B > 0, ∀ X : ℝ, 2 ≤ X → ∀ n ≥ 2, ∀ a : ℂ, ‖a‖ ≤ C →
      ‖atom X ψ n * a‖ ≤ B * log X / X := by
  obtain ⟨D, hD⟩ := hp.bounded_above_of_compact_support hs
  have d0 := (norm_nonneg _).trans (hD 0)
  obtain ⟨B, b0, hb⟩ := atom_local 0 (D*C) hs
  refine ⟨B, b0, fun X hx n hn a ha => ?_⟩
  simp only [rpow_zero, mul_one] at hb
  unfold atom
  by_cases he : ψ (logAt X n) = 0
  · rw [he, mul_zero, zero_mul, norm_zero]
    have : 0 ≤ log X := log_nonneg (by linarith)
    positivity
  · rw [norm_mul, norm_mul, Complex.norm_real, norm_of_nonneg (weight_nonneg hn), mul_assoc]
    exact hb X hx n ⟨hn, subset_tsupport ψ he⟩ _
      (mul_le_mul (hD _) ha (norm_nonneg _) d0)

lemma sparse_error (S : Finset Nat.Primes) (C : ℝ)
    (hp : Continuous ψ) (hs : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions, ∀ a b : FPlace K → ℂ, (∀ v, ‖a v - b v‖ ≤ C) →
      (∀ v, v.q = v.p.val → v.p ∉ S ∪ z.2 → a v = b v) →
      ‖smooth FPlace.q z.1 ψ a - smooth FPlace.q z.1 ψ b‖ ≤ z.1 ^ (-1/2 + ε) := by
  obtain ⟨B, b0, hb⟩ := atom_bound C hp hs
  obtain ⟨D, d1, hd⟩ := points_size hs
  have l2 : 0 < log 2 := log_pos (by norm_num)
  let N := (1/log 2 + √D) * Module.finrank ℚ K
  have n0 : 0 ≤ N := by unfold N; positivity
  filter_upwards [eventually_union S (show (0:ℝ) < 1/2 by norm_num),
    eventually_base (eventually_ge_atTop 2), absorb (N*B/(ε/2)) hε]
    with z hc hx h a b hab he
  have x0 : 0 < z.1 := by linarith
  have hl : 0 ≤ log z.1 := log_nonneg (by linarith)
  obtain ⟨I, hI, hmem⟩ := exceptional K (D*z.1) (S ∪ z.2)
  have hN : (I.card : ℝ) ≤ N * z.1 ^ (1/2 : ℝ) := by
    rw [sqrt_mul (by positivity), sqrt_eq_rpow z.1] at hI
    refine hI.trans ((mul_le_mul_of_nonneg_right (add_le_add_left
      (div_le_div_of_nonneg_right hc l2.le) _) (by positivity)).trans_eq ?_)
    unfold N
    ring
  have hq : GoodQ (FPlace.q (K := K)) := standard_goodQ K
  have eq : smooth FPlace.q z.1 ψ a - smooth FPlace.q z.1 ψ b =
      smooth FPlace.q z.1 ψ (a-b) := (map_sub (smoothLM hq x0 hs) a b).symm
  rw [eq, smooth_eq_sum hq x0 hs _ I]
  · calc
      _ ≤ I.card * (B * log z.1 / z.1) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact norm_sum_le_of_le I fun v _ => hb _ hx _ (hq.ge v) _ (hab v)
      _ ≤ (N * z.1 ^ (1/2 : ℝ)) * (B * log z.1 / z.1) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N*B * z.1 ^ (-1/2 : ℝ) * log z.1 := by
        rw [show (-1/2 : ℝ) = 1/2-1 by ring, rpow_sub_one x0.ne']
        ring
      _ ≤ _ := (absorb_log x0 (by positivity) (half_pos hε)).trans h
  · intro v hv hne
    exact hmem v (hd _ x0 _ ⟨hq.ge v, subset_tsupport ψ hv⟩) fun hv' =>
      by_contra fun hh => hne (sub_eq_zero.mpr (he v hv' hh))

end Sparse

variable {ψ : ℝ → ℂ}

lemma sup_deriv (h : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (k : ℕ) :
    ∃ R, 0 ≤ R ∧ ∀ j ≤ k, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R := by
  have hi (j : ℕ) : HasCompactSupport (iteratedDeriv j ψ) := by
    induction j with
    | zero => simpa
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  choose C hc using fun j =>
    (h.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support
      (hi j)
  obtain ⟨R, hR⟩ := ((Set.finite_Iic k).image C).bddAbove
  exact ⟨max R 0, le_max_right .., fun j hj t =>
    (hc j t).trans ((hR ⟨j, hj, rfl⟩).trans (le_max_left ..))⟩

private def modify (α : ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  Real.exp (-(α*t)) * ψ t

private lemma norm_test_modify {d e : ℕ → ℂ} {α X : ℝ} (hx : 0 < X)
    (hd : ∀ n, d n = (((n : ℝ)^α : ℝ) : ℂ) * e n) :
    ‖test d X (modify α ψ)‖ = X^α * ‖test e X ψ‖ := by
  have he : test d X (modify α ψ) = ((X^α : ℝ) : ℂ) * test e X ψ := by
    rw [test, test, mul_finsum_mem]
    refine finsum_mem_congr rfl fun n hn => ?_
    rw [hd, modify, logAt_rpow hx hn α, exp_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp
  rw [he, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E]

lemma uniform_normalized (T : Template ℓ Γ E) (S : Finset Nat.Primes)
    (h : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions, ∀ r : Run (standard ℚ) T, r.cost ≤ cost (S ∪ z.2) →
      ∀ e, (∀ n, r.d n = (((n : ℝ)^T.weight : ℝ) : ℂ) * e n) →
        ‖test e z.1 ψ‖ ≤ z.1 ^ (-1/2 + ε) := by
  have hm : ContDiff ℝ ∞ (modify T.weight ψ) :=
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).neg.exp))).mul h
  have hs' : HasCompactSupport (modify T.weight ψ) := hs.mul_left
  obtain ⟨k, δ, hδ, hk⟩ := T.uniform _ hs' _ (half_pos hε)
  obtain ⟨R, hR, hb⟩ := sup_deriv hm hs' k
  filter_upwards [eventually_base hk, eventually_pos, eventually_union S hδ, absorb R hε]
    with z hz hx hc hr r hcost e he
  have hle := hz r (hcost.trans hc) _ hm (subset_tsupport _) R hR hb
  rw [norm_test_modify hx he,
    show T.weight - 1/2 + ε/2 = T.weight + (-1/2 + ε/2) by ring,
    rpow_add hx, mul_assoc, mul_comm _ R,
    mul_le_mul_iff_right₀ (rpow_pos_of_pos hx _)] at hle
  exact hle.trans hr

lemma uniform_compare (T : Template ℓ Γ E) (S : Finset Nat.Primes) (C : ℝ)
    (h : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in regions, ∀ r : Run (standard ℚ) T, r.bad = (S ∪ z.2 : Finset Nat.Primes) →
      ∀ a : FPlace K → ℂ, (∀ v, ‖a v‖ ≤ C) →
      (∀ v : FPlace ℚ, v ∉ r.bad →
        r.atPlace v = (((v.q : ℝ)^T.weight : ℝ) : ℂ) * aggregate FPlace.q a v.q) →
        ‖smooth FPlace.q z.1 ψ a‖ ≤ z.1 ^ (-1/2 + ε) := by
  filter_upwards [uniform_normalized T S h hs (half_pos hε),
    sparse_error K S C h.continuous hs (half_pos hε), absorb 2 hε]
    with z hu hs' ha r hr a hc he
  let keep (n : ℕ) := ∃ v : FPlace ℚ, v.q = n ∧ v ∉ r.bad
  let m (n) : ℂ := if keep n then 1 else 0
  let b (v : FPlace K) := m v.q * a v
  have bd (v) : ‖a v - b v‖ ≤ C := by
    unfold b m
    split
    · rw [one_mul, sub_self, norm_zero]
      exact (norm_nonneg _).trans (hc v)
    · rw [zero_mul, sub_zero]
      exact hc v
  have be (v : FPlace K) (hv : v.q = v.p.val) (hok : v.p ∉ S ∪ z.2) :
      a v = b v := by
    rw [← hr] at hok
    simp [b, m, show keep v.q from ⟨ratPlace v.p, hv.symm, hok⟩]
  rw [two_mul] at ha
  refine ((norm_le_norm_sub_add _ (smooth FPlace.q z.1 ψ b)).trans
    (add_le_add (hs' a b bd be) ?_)).trans ha
  refine hu r (by rw [← hr]; exact le_rfl) _ fun n => ?_
  change aggregate FPlace.q r.atPlace n = _ * aggregate FPlace.q b n
  rw [show aggregate FPlace.q b n = _ from aggregate_twist a m n, aggregate]
  by_cases hk : keep n
  · rw [show m n = 1 from _root_.ite_eq_left hk, one_mul]
    obtain ⟨v, rfl, hv⟩ := hk
    have e : {w : FPlace ℚ | w.q = v.q} = {v} := Set.ext fun w =>
      ⟨fun hq => Subtype.ext hq, fun hw => congrArg FPlace.q (Set.mem_singleton_iff.mp hw)⟩
    rw [e, finsum_mem_singleton, he v hv]
  · rw [show m n = 0 from _root_.ite_eq_right hk, zero_mul, mul_zero]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun v hv => ?_
    have : v ∈ r.bad := by_contra fun hn => hk ⟨v, hv, hn⟩
    simp [Run.atPlace, r.zero v this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
