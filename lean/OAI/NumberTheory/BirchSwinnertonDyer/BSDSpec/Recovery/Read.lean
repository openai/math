module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Median
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation

/-! Reading despite sparse and bounded-Lipschitz error. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

variable {L : Type} [MetricSpace L] {S : Set L} {f : L → ℝ} {r : ℝ}

theorem Test.mono (h : Test S r f) {s : ℝ} (hrs : r ≤ s) : Test S s f where
  zero := h.zero
  bound x := (h.bound x).trans hrs
  lip x y := (h.lip x y).trans (mul_le_mul_of_nonneg_right hrs dist_nonneg)

theorem Test.widen (h : Test S r f) {T : Set L} (hs : S ⊆ T) : Test T r f where
  zero x hx := h.zero x (mt (@hs x) hx)
  bound := h.bound
  lip := h.lip

theorem Test.unit (h : Test S r f) (hr : 0 < r) : Test S 1 (fun x => f x / r) where
  zero x hx := by rw [h.zero x hx, zero_div]
  bound x := by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact h.bound x
  lip x y := by
    rw [← sub_div, abs_div, abs_of_pos hr, one_mul, div_le_iff₀ hr, mul_comm]
    exact h.lip x y

variable {m : L → ℝ} {k β : ℝ} {obs : List (L × ℝ)}

theorem Fits.mono (h : Fits m S k β obs) {k' β'} (hk : k ≤ k') (hb : β ≤ β') :
    Fits m S k' β' obs := by
  obtain ⟨K,hK,t⟩ := h
  exact ⟨K,hK.trans hk, fun r hr f hf hfK => (t r hr f hf hfK).trans (by gcongr)⟩

theorem Fits.narrow (h : Fits m S k β obs) {T : Set L} (hs : T ⊆ S) :
    Fits m T k β obs := by
  obtain ⟨K,hK,t⟩ := h
  exact ⟨K,hK, fun r hr f hf => t r hr f (hf.widen hs)⟩

theorem Fits.forget (h : Fits m S k β obs) :
    Fits m S (k + obs.length) β [] := by
  classical
  let pts := (obs.map Prod.fst).toFinset
  obtain ⟨K,hK,t⟩ := h
  refine ⟨K ∪ pts, ?_, fun r hr f hf h0 => ?_⟩
  · have hc : pts.card ≤ obs.length := (List.toFinset_card_le _).trans (by simp)
    exact (Nat.cast_le.mpr (Finset.card_union_le K pts)).trans
      (by push_cast; exact add_le_add hK (by exact_mod_cast hc))
  · have hz : (obs.map fun p => p.2 * f p.1).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      rw [h0 p.1 (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem hp))), mul_zero]
    simpa only [hz, List.map_nil, List.sum_nil] using t r hr f hf
      (fun x hx => h0 x (Finset.mem_union_left _ hx))

namespace Kernel

variable {ι : Type}

def measure (obs : List (L × ℝ)) (G : L → Mat ι) : Mat ι :=
  (obs.map fun p => (p.2 : ℂ) • G p.1).sum

omit [MetricSpace L] in
theorem measure_apply (obs : List (L × ℝ)) (G : L → Mat ι) (i j : ι) :
    measure obs G i j = (obs.map fun p => (p.2 : ℂ) * G p.1 i j).sum := by
  induction obs with
  | nil => rfl
  | cons p obs ih =>
    simpa [measure] using congrArg (((p.2 : ℂ) * G p.1 i j)+·) ih

omit [MetricSpace L] in
theorem peek_measure [Fintype ι] [DecidableEq ι] (P : Mask ι) (obs : List (L × ℝ))
    (G : L → Mat ι) :
    (P.peek (measure obs G)).re = (obs.map fun p => p.2 * (P.peek (G p.1)).re).sum := by
  unfold measure
  induction obs with
  | nil => simp
  | cons p obs ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, ih]

theorem median_read {d : ℕ} {q E : ℝ} (h : Fits m S k β obs)
    (hd : 0 < d) (hk : k ≤ d / 4)
    (G : L → Mat (Fin d)) (add : Mat (Fin d))
    (rank : ∀ z, ∃ v, ∀ P : Mask (Fin d), P.kills v → P.peek (G z) = 0)
    (hr : 0 ≤ r)
    (test : ∀ P : Mask (Fin d), Test S (d * r) (fun z => (P.peek (G z)).re))
    (truth : ∀ P : Mask (Fin d),
      Summable (fun z => (m z : ℂ) * P.peek (G z)) ∧
      ‖(∑' z, (m z : ℂ) * P.peek (G z)) + P.peek (add - (q : ℂ) • 1)‖ ≤ d * E) :
    |median (measure obs G + add) - q| ≤ 4 * (E + β * r) := by
  obtain ⟨K,hK,t⟩ := h
  choose col hc using rank
  refine median_control hd K col (hK.trans hk) _ _ _ (fun P hp => ?_)
  have ht := t _ (by positivity : 0 ≤ d * r) _ (test P)
    (fun z hz => by rw [hc z P (hp z hz)]; rfl)
  rw [add_sub_assoc, map_add, Complex.add_re, peek_measure]
  have hb := (Complex.abs_re_le_norm _).trans (truth P).2
  rw [Complex.add_re, Complex.re_tsum (truth P).1] at hb
  simp_rw [Complex.re_ofReal_mul] at hb
  rw [abs_le] at hb ht ⊢
  constructor <;> linarith

end Kernel
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
