module

public import OAI.NumberTheory.BSD.Prob.Law.Defs
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
import OAI.NumberTheory.BSD.Prob.Law.Basic

public section

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace OAI.NumberTheory.BSD.C08

variable {I : Type*} (u : Ultrafilter I) [UL.Free u] {T : Type*} [Countable T]

theorem exists_boost (b : I → ℝ) (laws : T → I → Law) :
    ∃ m : I → ℝ, (∀ i, 0 < m i) ∧ (∀ i, 0 ≤ b i + m i) ∧
      Tendsto (b + m) u atTop ∧
      ∀ (t : T) (c : ℝ),
        Tendsto (fun i => (laws t i).put (-(b i + m i) + c)) u (𝓝 0) := by
  obtain ⟨n, hn⟩ := UL.Free.exists_tendsto (U := u)
  obtain ⟨f, hf⟩ := exists_injective_nat T
  have h (i : I) : ∃ x, 0 < x ∧ n i ≤ b i + x ∧
      ∀ t, f t ≤ n i → (laws t i).put (-(b i + x) + n i) ≤ 1 / (n i + 1 : ℝ) := by
    have fin : Set.Finite {t | f t ≤ n i} := (Set.finite_Iic _).preimage hf.injOn
    have hn₁ : Tendsto (fun x => b i + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have hn₂ : Tendsto (fun x => -(b i + x) + (n i : ℝ)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp hn₁)
    refine Eventually.exists ((eventually_gt_atTop 0).and
      ((hn₁.eventually (eventually_ge_atTop _)).and ?_))
    refine (eventually_all_finite fin).mpr fun t ht => ?_
    exact ((laws t i).put_tendsto.comp hn₂).eventually_le_const (by positivity)
  choose m hm hb put using h
  have hn' : Tendsto (fun i => (n i : ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨m, hm, fun i => le_trans (by positivity) (hb i), tendsto_atTop_mono hb hn', ?_⟩
  intro t c
  refine squeeze_zero' (.of_forall fun _ => Law.put_nonneg ..) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
  filter_upwards [hn.eventually (eventually_ge_atTop (f t)), hn'.eventually (eventually_ge_atTop c)]
    with i hi hi'
  exact ((laws t i).put_mono (by gcongr)).trans (put i t hi)

end OAI.NumberTheory.BSD.C08
