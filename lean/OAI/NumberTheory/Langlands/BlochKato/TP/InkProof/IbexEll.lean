module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ArityAPI.Arity
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.BellInto

/-!
# The elliptic gauge: high arity, reduction, division

Pulse estimates for Ibex (TP §§Y4,6).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.InkProof

set_option autoImplicit false

open Budget ED Cap

variable {R : Type} [CommRing R] [Algebra K0 R] [Quartic] [Package]
variable {m n : ℕ}

private theorem tor_red [NeZero m] [NeZero n]
    (ℓ : Label R (J (n * m))) :
    J.tor m R (ℓ.map (bellPair (dvd_mul_left m n))) =
      n • J.tor (n * m) R ℓ := by
  change torLabel R _ = n • torLabel R _
  rw [← map_nsmul]
  refine congrArg _ (LocallyConstant.ext fun p => ?_)
  change J.into m (bellPair _ (ℓ p)) = n • J.into (n * m) (ℓ p)
  rw [into_bellPair, Nat.mul_div_cancel _ (NeZero.pos m)]

private theorem under_fin_sum [ArityAPI] {F : ℝ → AddSubgroup R}
    (C : Cost F) {a : ℝ} (ha : 0 ≤ a) {k : ℕ} {x : Fin k → Line R}
    (h : ∀ i, Under (F a) (x i)) :
    Under (F (6 * (k : ℝ) ^ 2 * a)) (∑ i, x i) := by
  choose p hp hlow using h
  obtain ⟨f, hcap, hdeg⟩ := ArityAPI.total (Fin k)
  refine ⟨_, hcap _ p x hp, fun i j => ?_⟩
  simpa using C.built ha (Set.iUnion_subset (fun i => (hlow i).entries))
    (hdeg _ p i j)

variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} [B.Scalar] {a : U} {r : ℝ}

theorem gauge_sum [ArityAPI] (hc : B.Closed) (hr : 0 ≤ r) {k : ℕ}
    {x : Fin k → Pulse B (J m)} (h : ∀ i, B.Gauge a r (x i)) :
    B.Gauge a (8 * (k * r)) (∑ i, x i) := by
  choose ℓ hℓ hlow using fun i => (h i).2.2
  refine ⟨by positivity, sum_mem (fun i _ => (h i).mem), ∑ i, ℓ i, by simp [hℓ], ?_⟩
  have C := cost_low hc a
  rw [map_sum]
  refine (under_fin_sum C (sq_nonneg _) hlow).mono (C.mono (by positivity) ?_)
  rw [← mul_assoc (8 : ℝ), mul_div_assoc, mul_pow, mul_pow]
  gcongr
  norm_num

variable [NeZero m] [NeZero n]

theorem gauge_red (hc : B.Closed) (hd : m ∣ n)
    {x : Pulse B (J n)} (h : B.Gauge a r x) :
    B.Gauge a (2 * r) (Color.map B.quiet (bellPair hd) x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k * m := ⟨_, (Nat.div_mul_cancel hd).symm⟩
  have hk := Nat.pos_of_mul_pos_right (NeZero.pos (k * m))
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨hr, hx, ℓ, rfl, hlow⟩ := h
  refine ⟨by positivity, Color.map_mem_part _ hx, _, (Color.map_of ..).symm, ?_⟩
  rw [tor_red]
  have C := cost_low hc a
  refine (hlow.nsmul C (sq_nonneg _) k).mono (C.mono (by positivity) ?_)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (4 * (k : ℝ) ^ 2) * _ :=
      mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n := 2) hk']) (sq_nonneg _)
    _ = _ := by
      have := NeZero.pos m
      rw [Nat.cast_mul]
      field_simp
      ring

theorem gauge_div (hc : B.Closed) (hr : 0 < r) {x : Pulse B (J (n * m))}
    (hx : x ∈ B.pulse (J (n * m)) a)
    (h : B.Gauge a (n * r) (n • x)) :
    B.Gauge a (8 * r) (Color.map B.quiet (bellPair (dvd_mul_left m n)) x) := by
  obtain ⟨ℓ, rfl⟩ := Color.of_surjective _ x
  refine ⟨by positivity, Color.map_mem_part _ hx, _, (Color.map_of ..).symm, ?_⟩
  rw [tor_red, ← map_nsmul]
  -- The quiet-change estimate applies to n • ℓ itself.
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine (h.under hc (by positivity) _ (map_nsmul ..)).mono
    ((cost_low hc a).mono (by positivity) ?_)
  rw [Nat.cast_mul, mul_div_mul_left _ _ hn.ne', mul_div_assoc, mul_pow]
  gcongr
  norm_num

end OAI.NumberTheory.Langlands.BlochKato.TP.InkProof
