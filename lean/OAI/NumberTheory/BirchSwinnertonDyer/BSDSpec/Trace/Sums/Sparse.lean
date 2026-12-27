module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Higher

/-!
# Rate tools for the number-field sums

Convenient rate operations for sequences arising by norm
aggregation. See Higher for the sparse-support tools (including the
count of higher prime powers).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Filter

variable {α : ℝ} {r Z : ℝ} {M N : ℂ}
variable {ι : Type*} {q : ι → ℕ} {a b c : ι → ℂ}

lemma Rate.congr_aggregate (ha : Rate (aggregate q a) α r M Z)
    (h : ∀ᶠ v in cofinite, b v = a v) : Rate (aggregate q b) α r M Z :=
  ha.congr_eventually ((aggregate_eventually h).mono fun _ hn => hn.symm)

lemma GoodQ.rate_add (g : GoodQ q)
    (ha : Rate (aggregate q a) α r M Z) (hb : Rate (aggregate q b) α r N Z)
    (h : ∀ᶠ v in cofinite, c v = a v + b v) :
    Rate (aggregate q c) α r (M+N) Z := by
  apply Rate.congr_aggregate _ h
  exact (ha.add hb).congr fun n _ => (g.aggregate_add a b n).symm

lemma Rate.smul_aggregate (ha : Rate (aggregate q a) α r M Z)
    (z : ℂ) (h : ∀ᶠ v in cofinite, b v = z * a v) :
    Rate (aggregate q b) α r (z*M) Z := by
  apply Rate.congr_aggregate _ h
  exact (ha.smul z).congr fun n _ => (aggregate_smul a z n).symm

lemma Rate.zero_aggregate (hr : 0 ≤ r) (ha : r ≤ α) (hz : 0 ≤ Z)
    (h : ∀ᶠ v in cofinite, a v = 0) :
    Rate (aggregate q a) α r 0 Z := by
  apply Rate.congr_aggregate _ h
  exact (Rate.zero hr ha hz).congr fun n _ => by simp [aggregate]

lemma Rate.pow_aggregate (ha : Rate (aggregate q a) α r M Z)
    (k : ℕ) (h : ∀ᶠ v in cofinite, b v = (q v : ℂ) ^ k * a v) :
    Rate (aggregate q b) (α + k) (r + k) M Z := by
  apply Rate.congr_aggregate _ h
  refine (ha.rpow k (add_nonneg ha.r_nonneg (by positivity))).congr fun n _ => ?_
  simpa using (aggregate_twist (q := q) a (fun n => (n : ℂ) ^ k) n).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
