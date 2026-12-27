module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tail smallness condition for slope families
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
open Filter Topology

variable {I : Type*}

/-- Tail smallness: inf over a parameter of limsup is ≤ 0.
Used with nonnegative functions monotone or antitone in the parameter. -/
def Tail (u : Filter I) (f : I → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ a, ∀ᶠ i in u, f i a < ε

namespace Tail

variable {u : Filter I} {f g h : I → ℝ → ℝ}

lemma of_le (hf : Tail u f) (h : ∀ a, ∀ᶠ i in u, g i a ≤ f i a) : Tail u g := by
  intro ε hε
  obtain ⟨a, ha⟩ := hf ε hε
  exact ⟨a, ((h a).and ha).mono fun _ hi => hi.1.trans_lt hi.2⟩

lemma of_zero (a : ℝ) (hf : Tendsto (fun i => f i a) u (𝓝 0)) : Tail u f :=
  fun _ hε => ⟨a, hf.eventually (gt_mem_nhds hε)⟩

lemma add (hf : Tail u f) (hg : Tail u g)
    (H : ∀ a b, ∃ c, ∀ᶠ i in u, h i c ≤ f i a + g i b) : Tail u h := by
  intro ε hε
  obtain ⟨a, ha⟩ := hf _ (half_pos hε)
  obtain ⟨b, hb⟩ := hg _ (half_pos hε)
  obtain ⟨c, hc⟩ := H a b
  refine ⟨c, ?_⟩
  filter_upwards [hc, ha, hb] with i hi hia hib
  exact hi.trans_lt ((add_lt_add hia hib).trans_eq (add_halves _))

lemma mul (hf : Tail u f) {m : I → ℝ} (nn : ∀ i, 0 ≤ m i)
    (bound : ∃ M, ∀ᶠ i in u, m i ≤ M) : Tail u (fun i a => f i a * m i) := by
  intro ε hε
  obtain ⟨M, hm⟩ := bound
  have hp : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hd := div_pos hε hp
  obtain ⟨a, ha⟩ := hf _ (half_pos hd)
  refine ⟨a, ?_⟩
  filter_upwards [hm, ha] with i hi hia
  exact (mul_le_mul hia.le (hi.trans (le_max_left ..)) (nn i) (half_pos hd).le).trans_lt
    ((lt_div_iff₀ hp).mp (half_lt_self hd))

end Tail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
