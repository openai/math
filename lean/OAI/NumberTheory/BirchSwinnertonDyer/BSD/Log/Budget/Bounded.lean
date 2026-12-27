module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type}

/-- Bounded size plot. -/
def Bounded (b : Budget ι) : Prop :=
  ∃ C, ∀ i, b.u i ≤ C

theorem bounded_finite [Finite ι] (b : Budget ι) : b.Bounded :=
  ((Set.finite_range b.u).bddAbove).imp fun _ h i => h (Set.mem_range_self i)

theorem bounded_basic_const (c : ℝ) : (basic (fun _ : ι => c)).Bounded :=
  ⟨1+|c|,fun _ => (basic_u ..).le⟩

variable {b c : Budget ι}

namespace Bounded

variable (h : b.Bounded)
include h

theorem comp (r : κ → ι) : (b.comp r).Bounded :=
  h.imp fun _ h i => h (r i)

theorem lin (t : ι → ℝ) : Lin t b.u := by
  obtain ⟨C,hC⟩ := h
  apply (Lin.const t C).of_le
  intro i
  rw [abs_of_nonneg (b.u_pos _).le]
  exact (hC i).trans (le_abs_self _)

theorem light : b.Light :=
  light_iff.mpr (h.lin _).poly

theorem linLe (hc : c.Light) : b.LinLe c :=
  hc.linLe_iff.mpr (h.lin _)


variable {f : ι → ℝ}

theorem poly_bound (hf : Poly b.u f) : ∃ C, ∀ i, |f i| ≤ C := by
  obtain ⟨P,H⟩ := hf.mono (h.lin (fun _ => 0)).poly
  exact ⟨_,H⟩

theorem lin_bound (hf : Lin b.u f) : ∃ C, ∀ i, |f i| ≤ C :=
  h.poly_bound hf.poly

theorem moderate_bound (hf : Moderate b.u f) : ∃ C, ∀ i, |f i| ≤ C := by
  obtain ⟨C,H⟩ := h.poly_bound hf.ell
  refine ⟨Real.exp C, fun i => ?_⟩
  have := Real.exp_le_exp.mpr ((le_abs_self _).trans (H i))
  rw [ell,Real.exp_log (by positivity)] at this
  exact (le_add_of_nonneg_left zero_le_one).trans this

theorem expLin_bound (hf : ExpLin b.u f) : ∃ C, ∀ i, |f i| ≤ C :=
  h.moderate_bound hf.moderate

theorem scaledModerate_bound (hf : ScaledModerate b.v b.T f) : ∃ C, ∀ i, |f i| ≤ C :=
  h.moderate_bound (h.light.scaledModerate_iff.mp hf)

theorem mono (hc : c.Le b) : c.Bounded :=
  (h.poly_bound hc.size).imp fun _ H i => (le_abs_self _).trans (H i)

theorem le_iff : c.Le b ↔ c.Bounded :=
  ⟨h.mono,fun k => (k.linLe h.light).le⟩

theorem linLe_iff : c.LinLe b ↔ c.Bounded :=
  ⟨fun k => h.mono k.le, fun k => k.linLe h.light⟩

end Bounded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget
