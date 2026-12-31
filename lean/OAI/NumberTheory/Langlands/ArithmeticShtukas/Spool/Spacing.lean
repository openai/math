module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Arbitrarily late translates consuming a whole tape. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

variable {I : Type} {z : I → TimeGroup G} {l : Filter I}
variable {P : I → Prop}

private lemma spread (hz : Tendsto (fun i => (z i).1.toAdd) l atTop)
    (f g : Profile G) :
    ∀ᶠ i in l, (f.right (z i) ⊔ g).mass = f.mass + g.mass := by
  have hc : Continuous (fun x : TimeGroup G => x.1.toAdd) := by fun_prop
  obtain ⟨a, ha⟩ := f.hasCompactSupport.bddBelow_image hc.continuousOn
  obtain ⟨b, hb⟩ := g.hasCompactSupport.bddAbove_image hc.continuousOn
  filter_upwards [hz.eventually (eventually_gt_atTop (b-a))] with i hi
  have e : f.right (z i) ⊓ g = 0 := by
    ext x
    simp
    by_cases h : f (x * (z i)⁻¹) = 0
    · simp [h]
    by_cases j : g x = 0
    · simp [j]
    have t := ha ⟨_, subset_closure (Function.mem_support.mpr h), rfl⟩
    have s := hb ⟨_, subset_closure (Function.mem_support.mpr j), rfl⟩
    simp at t
    linarith
  simpa [e] using Profile.mass_sup_add_mass_inf (f.right (z i)) g

variable {R : Arith} {k : KernelSource R G} {w : ℝ}

private theorem gather (hk : k.RankLaws) (hw : 0 ≤ w)
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop) (hp : ∃ᶠ i in l, P i)
    (f : Profile G) (n : ℕ) :
    ∃ (ι : Fin n → I) (g : Profile G), (∀ i, P (ι i)) ∧ g.mass = n * f.mass ∧
      Finset.univ.inf (fun i => k.ker w (f.right (z (ι i)))) ≤ k.ker w g := by
  induction n with
  | zero => exact ⟨Fin.elim0, 0, fun i => Fin.elim0 i, by simp, by rw [hk.ker_zero hw]; exact le_top⟩
  | succ n ih =>
    obtain ⟨ι,g,h,m,H⟩ := ih
    obtain ⟨i,hi,hm⟩ := (hp.and_eventually (spread hz f g)).exists
    refine ⟨Fin.cons i ι, _, ?_, hm.trans (by rw [m, Nat.cast_succ]; ring), ?_⟩
    · intro j
      cases j using Fin.cases <;> simp [hi,h]
    · rw [hk.ker_sup hw]
      refine le_inf ?_ (le_trans (Finset.le_inf fun j _ => ?_) H)
      · refine le_trans (Finset.inf_le (Finset.mem_univ 0)) ?_
        simp
      · refine le_trans (Finset.inf_le (Finset.mem_univ j.succ)) ?_
        simp

theorem gather_all (hk : k.RankLaws) (hw : 0 ≤ w)
    (hz : Tendsto (fun i => (z i).1.toAdd) l atTop) (hp : ∃ᶠ i in l, P i)
    {f : Profile G} (hf : 0 < f.mass) :
    ∃ (n : ℕ) (ι : Fin n → I), (∀ i, P (ι i)) ∧ n * f.mass ≤ w + f.mass ∧
      Finset.univ.inf (fun i => k.ker w (f.right (z (ι i)))) = ⊥ := by
  let n := ⌈w / f.mass⌉₊
  obtain ⟨ι,g,h,m,H⟩ := gather hk hw hz hp f n
  refine ⟨n,ι,h,?_, bot_unique (H.trans ?_)⟩
  · rw [← le_div_iff₀ hf, add_div, div_self hf.ne']
    exact (Nat.ceil_lt_add_one (div_nonneg hw hf.le)).le
  · rw [le_bot_iff, hk.ker_eq_bot hw, m]
    exact (div_le_iff₀ hf).mp (Nat.le_ceil _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
