module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Width estimates for fixed-cloud ice

Simple growth, limit and reflection facts entering the melt argument.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands

theorem melt_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem melt_rate {k : HR} (hk : 0 < k) (h : k.log ≺ₙ N)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n in uf.f, k.rep n ≤ b ^ (n+1) := by
  have l := Real.log_pos hb
  have m : k.log ≤ (N+1) * uf.std (Real.log b) := by
    have ll : 0 < uf.std (Real.log b) := by ultra; exact Eventually.of_forall fun _ => l
    growth [huge_N, h, ll]
  unfold N at m
  ultra at m
  ultra at hk
  filter_upwards [m, hk] with n i j
  have bp : 0 < b := by linarith
  rwa [← Real.log_le_log_iff j (pow_pos bp _), Real.log_pow, Nat.cast_add, Nat.cast_one]

theorem qp_melt_rate {k : HR} (hk : 1 ≤ k) (h : QP k) : k.log ≺ₙ N := by
  unfold QP at h
  rw [abs_of_nonneg (zero_le_one.trans hk), max_eq_left hk] at h
  growth [huge_N, h]

theorem melt_rate_inv {k : HR} (h : k.log ≺ₙ N) : k⁻¹.log ≺ₙ N := by
  have e : k⁻¹.log = -k.log := by ultra; simp
  rw [e]
  growth [h]

theorem melt_weight (n : ℕ) :
    weight n = ENNReal.ofReal ((Real.log 2)⁻¹) * (n+1 : ℝ≥0∞)⁻¹ := by
  unfold weight
  rw [unit_eq, mul_inv_rev, ENNReal.ofReal_mul (inv_nonneg.mpr melt_log_two_pos.le),
    ENNReal.ofReal_inv_of_pos (show (0:ℝ)<n+1 by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp

theorem melt_vanish {x C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ b : ℝ, 1 < b → x ≤ C * ENNReal.ofReal (Real.log b)) : x = 0 := by
  apply le_zero_iff.mp
  have t : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.log b)) (𝓝[>] 1) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 1)
      tendsto_id).log (one_ne_zero' ℝ))
  conv_rhs => rw [← mul_zero C]
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul t (Or.inr hC))
    (Eventually.mono self_mem_nhdsWithin fun _ h' => h _ h')

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
open scoped _root_.OAI.Analysis.Langlands

variable {E : Point} (T : Zoom E)
  {X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]

theorem full_stone_zoom (h : ∀ᶠ n in uf.f, E.Stone (X n)) : T.Full X := by
  apply T.full
  refine h.mono fun n hn => ?_
  obtain ⟨x, hx⟩ := hn.compact.resolve_left univ_nonempty.ne_empty
  apply Cardinal.mk_le_of_surjective (f := fun p : ℚ × E.M => p.2 • x)
  intro y
  obtain ⟨m, rfl⟩ := hx.symm.subset (mem_univ y)
  exact ⟨(0, m), rfl⟩

/-- To land in a transferred predicate, it suffices to land in other transferred
tests that approximate it (with arbitrarily small error in the h cost). -/
theorem reflect_melt (full : T.Full X) {B : ∀ n, Set (X n)}
    (hb : ∀ᶠ n in uf.f, E.Stable (B n)) {x : T.Obj X}
    (h : ∀ c : ℝ, 0 < c → ∃ A : ∀ n, Set (X n),
      (∀ᶠ n in uf.f, E.Stable (A n)) ∧ x ∈ T.set A ∧
        ∀ᶠ n in uf.f, E.h (A n) (B n) ≤ ENNReal.ofReal c * (n+1 : ℝ≥0∞)) :
    x ∈ T.set B := by
  apply singleton_subset_iff.mp
  apply full.stone.reflect (full.compact hb)
  refine melt_vanish (C := ENNReal.ofReal ((Real.log 2)⁻¹)) ENNReal.ofReal_ne_top fun b p => ?_
  obtain ⟨A, ha, hx, fee⟩ := h _ (Real.log_pos p)
  apply (T.target.h_mono (singleton_subset_iff.mpr hx) Subset.rfl).trans
  apply le_of_tendsto (T.tendsto_h ha hb)
  refine fee.mono fun n hn => (mul_le_mul_right hn _).trans ?_
  rw [melt_weight, mul_mul_mul_comm, ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
