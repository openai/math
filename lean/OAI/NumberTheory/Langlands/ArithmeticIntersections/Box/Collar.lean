module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! Narrow profiles fit a box collar approximating a fixed pair of depths -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open Topology Filter

variable {L : ℝ}

theorem collar (hL : 0 < L) (p : Nat.Primes) {m ε : ℝ} (e : 0 < ε) :
    ∃ B : Box L, 0 ∈ B.band.interior ∧ ∀ s ≤ m,
      s - ε ≤ B.lowerDepth p s ∧ B.upperDepth p s ≤ s + ε := by
  let f (x) := (m - x * logPrime p) * Real.exp (-x)
  let g (x) := (m + x * logPrime p) * Real.exp x
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have a : ∀ᶠ x in 𝓝[>] 0, m - ε < f x :=
    cf.continuousWithinAt.eventually (lt_mem_nhds (by simp [f]; linarith))
  have b : ∀ᶠ x in 𝓝[>] 0, g x < m + ε :=
    cg.continuousWithinAt.eventually (gt_mem_nhds (by simp [g, e]))
  obtain ⟨x, ⟨xp,xl⟩, lo, hi⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (half_pos hL))).and (a.and b)).exists
  refine ⟨⟨⟨-x, x, by linarith, by linarith⟩, x, xp⟩, ⟨neg_neg_of_pos xp,xp⟩, fun s sm => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Real.exp_pos (-x)).le)
    change _ ≤ (s - x * logPrime p) * Real.exp (-x)
    have e' := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr xp.le)) (sub_nonneg.mpr sm)
    unfold f at lo
    linarith only [lo,e']
  · change (s + x * logPrime p) * Real.exp x ≤ _
    have e' := mul_le_mul_of_nonneg_left (Real.one_le_exp xp.le) (sub_nonneg.mpr sm)
    unfold g at hi
    linarith only [hi,e']

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [CompactSpace G]

theorem fits_eventually {B : Box L} (h : 0 ∈ B.band.interior)
    {f : ℕ → Profile G}
    (near : ∀ U ∈ 𝓝 (1 : TimeGroup G), ∀ᶠ n in atTop, Function.support (f n) ⊆ U)
    (thin : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ z, f n z < ε) :
    ∀ᶠ n in atTop, f n ≤ B.profile := by
  let g : TimeGroup G → ℝ := fun z => z.1.toAdd
  have c : Continuous g := continuous_fst
  have u := near (g ⁻¹' B.band.region)
    (c.continuousAt.preimage_mem_nhds (Ioc_mem_nhds h.1 h.2))
  filter_upwards [u, thin B.age B.pos] with i ui ti z
  rw [B.profile_apply]
  split
  · exact (ti z).le
  · rename_i hz
    exact (not_ne_iff.mp fun a => hz (ui a)).le
