module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Discrepancy

/-! # Counting from test certificates -/

set_option autoImplicit false
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

variable {k h r : ℝ}

private lemma count {X : Type} (p : X → Prop)
    (hx : ∀ K : Finset X, K.card ≤ k → ∃ x ∉ K, p x) :
    ∃ K : Finset X, k < K.card ∧ ∀ x ∈ K, p x := by
  classical
  by_contra! h
  have ex (n : ℕ) : ∃ K : Finset X, K.card = n ∧ ∀ x ∈ K, p x := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨K,e,hK⟩ := ih
      have hk : K.card ≤ k := by
        by_contra! hg
        obtain ⟨x,hx,hn⟩ := h K hg
        exact hn (hK x hx)
      obtain ⟨x,hn,hp⟩ := hx K hk
      exact ⟨insert x K, by simpa [hn,e,hp] using hK⟩
  obtain ⟨n,hn⟩ := exists_nat_gt k
  obtain ⟨K,rfl,hK⟩ := ex n
  obtain ⟨x,hx,hp⟩ := h K hn
  exact hp (hK x hx)

private lemma point {X : Type} [MetricSpace X] {m f : X → ℝ} {S : Set X}
    (hf : Test S r f) (K : Finset X) (hz : ∀ x ∈ K, f x = 0)
    (hp : 0 < ∑' x, m x * f x) :
    ∃ x ∉ K, x ∈ S ∧ 0 < m x * f x := by
  by_contra! h
  refine (not_le.mpr hp) (tsum_nonpos ?_)
  intro x
  by_cases hK : x ∈ K
  · simp [hz x hK]
  by_cases hS : x ∈ S
  · exact h x hK hS
  · simp [hf.zero x hS]

private lemma normalize {X : Type} [MetricSpace X] {m f : X → ℝ} {S : Set X} {K : Finset X}
    (hr : 0 < r) (hf : Test S r f) (hz : ∀ x ∈ K, f x = 0) (hp : h*r < ∑' x, m x * f x) :
    Test S 1 (fun x => f x / r) ∧ (∀ x ∈ K, f x / r = 0) ∧
      h < ∑' x, m x * (f x / r) := by
  refine ⟨⟨fun x hx => by simp [hf.zero x hx], ?_, ?_⟩, fun x hx => by simp [hz x hx], ?_⟩
  · simpa only [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using hf.bound
  · simpa only [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀' hr, one_mul] using hf.lip
  · simpa only [← mul_div_assoc, tsum_div_const, lt_div_iff₀ hr]

lemma signal {m : ℂ → ℝ} {S : Set ℂ} (hh : 0 ≤ h) (hr : 0 < r)
    (ht : ∀ K : Finset ℂ, K.card ≤ k →
      ∃ f, Test S r f ∧ (∀ z ∈ K, f z = 0) ∧ h*r < ∑' z, m z * f z) :
    Signal m S k h := by
  constructor
  · apply count
    intro K hK
    obtain ⟨f,hf,hz,hp⟩ := ht K hK
    obtain ⟨z,hn,hs,hv⟩ := point hf K hz ((mul_nonneg hh hr.le).trans_lt hp)
    exact ⟨z,hn,hs,left_ne_zero_of_mul hv.ne'⟩
  · intro K hK
    obtain ⟨f,hf,hz,hp⟩ := ht K hK
    exact ⟨_,normalize hr hf hz hp⟩

lemma flare {m : ℝ → ℝ} {S : Set ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    (ht : ∀ K : Finset ℝ, K.card ≤ k →
      ∃ f, (∀ z, 0 ≤ f z) ∧ Test S r f ∧ (∀ z ∈ K, f z = 0) ∧ h*r < ∑' z, m z * f z) :
    Flare m S k h := by
  constructor
  · apply count
    intro K hK
    obtain ⟨f,nn,hf,hz,hp⟩ := ht K hK
    obtain ⟨z,hn,hs,hv⟩ := point hf K hz ((mul_nonneg hh hr.le).trans_lt hp)
    exact ⟨z,hn,hs,pos_of_mul_pos_left hv (nn z)⟩
  · intro K hK
    obtain ⟨f,nn,hf,hz,hp⟩ := ht K hK
    exact ⟨fun z => f z / r, fun z => div_nonneg (nn z) hr.le, normalize hr hf hz hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
