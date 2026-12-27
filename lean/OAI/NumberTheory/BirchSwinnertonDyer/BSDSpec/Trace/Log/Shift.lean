module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Log

/-!
# Passage to shifted logarithms
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open BSD BSD.Common Filter Sums
open scoped Topology ComplexOrder

variable {ι : Type} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}

namespace IsLog

variable {α : ℝ}

lemma tends (h : IsLog F α f) :
    Tendsto (fun x : ℝ ↦ f x) atTop (𝓝 0) :=
  h.tendsto.comp (tendsto_comap_iff.mpr tendsto_id)

private lemma growth' (h : IsLog F α f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ s : ℂ, α + 1/2 + δ ≤ s.re → ‖f s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨k,C,hC,g⟩ := h.growth _ hδ
  refine ⟨k, C*2^k, by positivity, fun s hs ↦ (g s hs).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  linarith [abs_nonneg s.im]

lemma growth_norm (h : IsLog F α f) (a : ℝ) (ha : α + 1/2 < a) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ s : ℂ, a ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ k := by
  obtain ⟨k,C,hC,g⟩ := h.growth' _ (sub_pos.mpr ha)
  refine ⟨k,C,hC, fun s hs ↦ (g s (by linarith)).trans ?_⟩
  gcongr
  exact Complex.abs_im_le_norm _

lemma shift (h : IsLog F (1/2) f) :
    P7.IsLog (fun z ↦ ∏' v, F v (z+1)) (fun z ↦ f (z+1)) where
  analytic z (hz : 0 < z.re) :=
    AnalyticAt.comp (f := fun z : ℂ ↦ z+1)
      (h.analytic _ (by simp; linarith)) (analyticAt_id.add analyticAt_const)
  exp_eq {_} hz := (h.hasProd _ (by simp; linarith)).tprod_eq.symm
  tendsto := by simpa [Function.comp_def] using h.tends.comp (tendsto_atTop_add_const_right
    atTop (1 : ℝ) tendsto_id)
  growth δ hδ := by
    obtain ⟨k,C,hC,g⟩ := h.growth' δ hδ
    refine ⟨k,C,hC, fun z hz ↦ (g (z+1) (by simp; linarith)).trans ?_⟩
    gcongr
    simpa using Complex.abs_im_le_norm z

lemma pos {q : ι → ℕ} {Λ : ι → Multiset ℂ} (h : IsLog (factors q Λ) (1/2) f)
    (g : GoodQ q) (hv : Valid q Λ (1/2)) (hr : (euler Λ).IsReal)
    (x : ℝ) (hx : 1 < x) :
    0 < Complex.exp (f x) := by
  let := g.base
  have he : ∀ y : ℝ, 1/2 < y → 0 < ∏' v, factors Euler.q Λ v (y+1) := by
    intro y hy
    simp only [factors, factor_eq]
    rw [← Euler.L]
    simpa using hv.good.L_pos hr (x := y+1) (by linarith)
  simpa using h.shift.exp_pos_of_pos he (sub_pos.mpr hx)

lemma factor_ne (h : IsLog F α f) {s : ℂ} (hs : α + 1 < s.re) (v : ι) :
    F v s ≠ 0 := by
  intro he
  exact Complex.exp_ne_zero _ ((h.hasProd _ hs).tprod_eq.symm.trans (tprod_of_exists_eq_zero ⟨v, he⟩))

end IsLog

variable [Euler.Base ι] {E : Euler ι}

/-- Increase weight by one. -/
@[expose] def raise (E : Euler ι) (v : ι) :=
  (E v).roots.map ((Euler.q v : ℂ) * ·)

lemma valid_raise (h : E.Good (-1/2)) :
    Valid Euler.q (raise E) (1/2) where
  card_le := by
    obtain ⟨N,hN⟩ := h.degree_bdd
    exact ⟨N, fun v ↦ by
      rw [raise, Multiset.card_map]
      exact (E v).card_roots'.trans (hN v)⟩
  bound v x hx := by
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_mul, Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (h.root_le v y hy) (Nat.cast_nonneg _)).trans
    rw [show (1/2 : ℝ) = 1 + -1/2 by norm_num, Real.rpow_add (Euler.q_pos v), Real.rpow_one]

lemma shift_raise (h : E.Good (-1/2)) (hf : IsLog (factors Euler.q (raise E)) (1/2) f) :
    P7.IsLog E.L (fun z ↦ f (z+1)) := by
  refine hf.shift.congr fun z _ ↦ tprod_congr fun v ↦ ?_
  rw [factors, factor, raise, Multiset.map_map, Euler.D_eq_prod (h.monic v)]
  have hm (x : ℂ) :
      Euler.q v * x * (Euler.q v : ℂ)^(-(z+1)) = x * (Euler.q v : ℂ)^(-z) := by
    rw [mul_comm _ x, mul_assoc, show -z = 1 + -(z+1) by ring,
      Complex.cpow_add _ _ (by exact_mod_cast (Euler.q_pos v).ne'), Complex.cpow_one]
  simp only [Function.comp_def, hm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log
