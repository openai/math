module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Reg
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Agreement of regularized gap via localized rank convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Gap

open Filter Topology
open scoped ENNReal

universe u
variable {A : Type u} [CompleteLattice A] [MeetCont A]
  {ι : Type*} {f : Filter ι} [f.NeBot] {g : ι → Gap A} {t o : A}
  {r : A → ℝ≥0∞}

/-- To identify the rank above o on the interval below t, it suffices that
these ranks converge to a finite, continuous-from-below limit. Use the limit
as a potential. -/
theorem reg_rank
    (lim : ∀ x, Tendsto (fun i => g i (x ⊓ t) o) f (𝓝 (r x)))
    (fin : ∀ x, r x ≠ ⊤)
    (low : ∀ {κ : Type u} [Nonempty κ] {x : κ → A}, Directed (· ≤ ·) x →
      r (⨆ k, x k) ≤ ⨆ k, r (x k))
    {x : A} (hx : x ≤ t) :
    reg f g x o = r x := by
  have m : Minor (cost f g) (fun x y => r x - r y) := {
    le x y := by
      rw [← (ENNReal.Tendsto.sub (lim x) (lim y) (.inl (fin x))).liminf_eq, cost]
      refine liminf_le_liminf (Eventually.of_forall fun i => tsub_le_iff_right.mpr ?_)
      exact ((g i).triangle ..).trans (add_le_add ((g i).inf_diag_le ..) le_rfl)
    zero h := tsub_eq_zero_of_le (le_of_tendsto_of_tendsto' (lim _) (lim _)
      (fun _ => Gap.mono_left _ (inf_le_inf h le_rfl)))
    tri _ _ _ := tsub_le_tsub_add_tsub
    lower dx _ := tsub_le_iff_right.mpr <| (low dx).trans <|
      iSup_le (fun i => tsub_le_iff_right.mp (le_iSup_of_le i le_rfl))
  }
  apply le_antisymm
  · refine ((minor_reg _ _).le ..).trans_eq ?_
    simpa only [inf_eq_left.mpr hx] using! (lim x).liminf_eq
  · have hz : r o = 0 := tendsto_nhds_unique (lim o)
      (tendsto_const_nhds.congr fun _ => (Gap.zero _ inf_le_left).symm)
    simpa [hz] using! m.le_sup x o

section
omit [MeetCont A] [f.NeBot]

/-- Finite limiting gap with convergence. -/
structure HasLimit (f : Filter ι) (g : ι → Gap A) (l : Gap A) (x y : A) : Prop where
  fin : l x y ≠ ⊤
  lim : Tendsto (fun i => g i x y) f (𝓝 (l x y))

theorem HasLimit.gap {l : Gap A} {x y : A} (hy : o ≤ y)
    (hx : HasLimit f g l x o) (hi : HasLimit f g l (x ⊓ y) o) :
    HasLimit f g l x y := by
  refine ⟨ne_top_of_le_ne_top hx.fin (l.anti_right hy), ?_⟩
  rw [← ENNReal.sub_eq_of_eq_add hi.fin (l.split x hy)]
  refine (ENNReal.Tendsto.sub hx.lim hi.lim (.inl hx.fin)).congr' ?_
  filter_upwards [hi.lim.eventually_ne hi.fin] with i h
  exact ENNReal.sub_eq_of_eq_add h ((g i).split x hy)

end

end Gap

end OAI.NumberTheory.Langlands.BlochKato.Section
