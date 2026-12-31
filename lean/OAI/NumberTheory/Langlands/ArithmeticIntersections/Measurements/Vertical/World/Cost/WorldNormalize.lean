module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
Normalizations for extension price intervals can be chosen
simultaneously at every precision. As in the narrow version.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v : World D} {a : ℝ}

theorem World.Cost.normalized (h : u.Cost v a) :
    ∃ c : Ω → ℝ, ∀ z : ℝ, a < z → ∀ᶠ n in D.U,
      Bounded (D.c n) (D.bg n) (u.k n) (v.k n) (c n) (c n + z) := by
  obtain ⟨b, _, hb, t⟩ := exists_seq_strictAnti_tendsto a
  have tg : ∀ᶠ g in D.diagonal, Tendsto g D.U atTop := tendsto_slow
  obtain ⟨g, tg, hg⟩ := (tg.and (eventually_slow (.of_forall fun j => h _ (hb j)))).exists
  let Q n c := Bounded (D.c n) (D.bg n) (u.k n) (v.k n) c (c + b (g n))
  refine ⟨fun n => Classical.epsilon (Q n), fun z hz => ?_⟩
  filter_upwards [hg, (t.comp tg).eventually (gt_mem_nhds hz)] with n hn hz
  exact (Classical.epsilon_spec (show ∃ c, Q n c from hn)).mono le_rfl
    (add_le_add le_rfl (le_of_lt hz))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
