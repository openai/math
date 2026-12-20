module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Card

/-!
# Matrix charge certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open Real Matrix Filter
open scoped Topology

/-- Slice fixing the auxiliary recorded value. -/
abbrev slab {K J I X : Type} (A : Matrix J (I × X) K) (x : X) : Matrix J I K :=
  Matrix.of fun j i => A j (i, x)

namespace Card

variable {K : Type} [Field K] (C : Card K)

/-- Archimedean normalization, single temperature. -/
structure Normal (σ : K →+* ℂ) (t : ℕ+) [DecidableEq C.X] [DecidableEq (C.col t)]
    (b e : ℝ) where
  Z : C.Mat ℂ t
  V : Matrix (C.col t × C.X) (C.row t) ℂ
  R : Matrix (C.col t) (C.col t) ℂ
  T : Matrix (C.col t) (C.col t) ℂ
  w : C.col t → ℝ
  normZ (j i) : ‖Z j i‖ ≤ exp e
  normV (i j) : ‖V i j‖ ≤ exp e
  normR (i j) : ‖R i j‖ ≤ exp e
  normT (i j) : ‖T i j‖ ≤ exp e
  bound (i) : |w i| ≤ b
  triR (i j) : R i j ≠ 0 → C.a t j ≤ C.a t i
  triT (i j) : T i j ≠ 0 → C.a t j ≤ C.a t i
  rt : R * T = 1
  vz : V * Z = 1
  eqn (x) : slab ((C.Y t).map σ) x =
    slab Z x * diagonal (fun i => (exp (t * w i) : ℂ)) * R
  lower {s d} (hs : 0 ≤ s) (hd : 0 < d) :
    lse d (fun i => s * C.a t i) ≤ lse d (fun i => s * C.a t i + w i)
  upper : (∀ i, w i = 0) ∨ ∃ u : ℝ, 1 ≤ u ∧
    lse C.H (fun i => C.a t i + u * w i) - lse C.H (C.a t) + C.Δ ≤ u * C.budget

/-- Data sufficient to certify a matrix card, not involving ledgers. -/
structure Cert : Prop where
  pos : 0 < C.H
  nonneg : 0 ≤ C.budget
  col_poly : (fun t => log (Fintype.card (C.col t))) =O[atTop] (fun t => log (t : ℝ))
  row_poly : (fun t => log (Fintype.card (C.row t))) =O[atTop] (fun t => log (t : ℝ))
  bounded : ∃ M : ℝ, ∀ t i, |C.a t i| ≤ M
  range (t j) : C.m t j ∈ Set.Icc 0 C.Δ
  integral (t j i) : IsIntegral ℤ (C.Y t j i)
  clears : ∃ d : ℕ+, ∀ (t : ℕ+) [DecidableEq C.X] [DecidableEq (C.col t)],
    ∃ V : Matrix (C.col t × C.X) (C.row t) K,
      V * C.Y t = 1 ∧ ∀ i j, IsIntegral ℤ (d.val * V i j)
  norm (σ : K →+* ℂ) : ∃ (b : ℝ) (e : ℕ+ → ℝ), (∀ t, 0 ≤ e t) ∧
    Tendsto (fun t => e t / t) atTop (𝓝 0) ∧
    ∀ (t : ℕ+) [DecidableEq C.X] [DecidableEq (C.col t)], Nonempty (C.Normal σ t b (e t))

variable {C}

lemma Normal.normY {σ : K →+* ℂ} {t : ℕ+} [DecidableEq C.X] [DecidableEq (C.col t)]
    {b e : ℝ} (N : C.Normal σ t b e) (j i) :
    ‖σ (C.Y t j i)‖ ≤ exp (t * b + 2 * e + log (Fintype.card (C.col t))) := by
  change ‖slab ((C.Y t).map σ) i.2 j i.1‖ ≤ _
  rw [N.eqn, mul_apply, exp_add, exp_log (by positivity), mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_diagonal, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
    show t * b + 2 * e = e + t * b + e by ring, exp_add, exp_add]
  have : w N k ≤ b := (le_abs_self _).trans (N.bound k)
  gcongr
  · exact N.normZ ..
  · exact N.normR ..

lemma pnat_upper {f : ℕ+ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    ∃ M, ∀ t, f t ≤ M := by
  have hs : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b.val).mono fun n hn => hn.trans (Nat.le_succ n)
  obtain ⟨M, hM⟩ := (h.comp hs).bddAbove_range
  refine ⟨M, ?_⟩
  rintro ⟨_|n, hn⟩
  · simp at hn
  exact hM ⟨n, rfl⟩

lemma pnat_top : Tendsto (fun t : ℕ+ => (t : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b.succPNat).mono fun _ h => (Nat.le_succ b).trans h)

lemma Cert.col_lim (c : C.Cert) :
    Tendsto (fun t => log (Fintype.card (C.col t)) / t) atTop (𝓝 0) :=
  (c.col_poly.trans_isLittleO
    (isLittleO_log_id_atTop.comp_tendsto pnat_top)).tendsto_div_nhds_zero

lemma Cert.row_lim (c : C.Cert) :
    Tendsto (fun t => log (Fintype.card (C.row t)) / t) atTop (𝓝 0) :=
  (c.row_poly.trans_isLittleO
    (isLittleO_log_id_atTop.comp_tendsto pnat_top)).tendsto_div_nhds_zero

lemma Cert.growth (c : C.Cert) (σ : K →+* ℂ) :
    ∃ M : ℝ, ∀ t j i, ‖σ (C.Y t j i)‖ ≤ exp (t * M) := by
  classical
  obtain ⟨b, e, _, ht, N⟩ := c.norm σ
  obtain ⟨a, ha⟩ := pnat_upper ((ht.const_mul 2).add c.col_lim)
  refine ⟨b + a, fun t j i => ((N t).some.normY j i).trans (exp_le_exp.mpr ?_)⟩
  specialize ha t
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)] at ha
  linarith

end Card
end OAI.NumberTheory.BSD.RADCOM.Charge
