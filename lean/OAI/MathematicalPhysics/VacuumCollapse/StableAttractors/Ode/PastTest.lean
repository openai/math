module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Safety with inner tests of past regularity

Past regularity corresponds to ordinary unit-cost symbols on
sequences testing the past at nearby parameters (see `Ret`).
Even in the setting of `UPastReg`, we can test each fixed instance
with fresh ordinary sequences (inner tests). Safety propagates
to those tests by uniform continuity on the past.

Also, germs on the whole past (a parameter neighborhood, through
slightly later time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section

open Filter Topology Set Function Gauge

variable {P ι E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : P → ℝ → E} {p : P} {T : ℝ}

/-- Safety for inner tests (like `PastReg.test`). -/
def InnerSafe (f : P → ℝ → E) (p : P) (T : ℝ) (S : Set E) : Prop :=
  ∀ {q : ℋ P} {t : ℋ ℝ}, Cv q p → Ev (t ≤ T) → ordinary.Safe S (f q t)

variable {S : Set E}

lemma UPastReg.inner [FiniteDimensional ℝ E] [Fintype ι]
    {f : ℋ (P → ℝ → E)} {p : ℋ P} {T : ℋ ℝ} (hp : UPastReg ⊤ f p T)
    (hs : ∀ t : ℋ ℝ, Ev (t ≤ T) → ordinary.Safe S (f p t))
    (ho : IsOpen S) : Ev (InnerSafe f p T S) := /-impl-/ by
  -- Past range closure respects S: approximate any point by range point at tiny distance.
  have cl : Ev (closure (f p '' Iic T) ⊆ S) := by
    refine Ev.forall_imp.mpr fun y hy ↦ ?_
    obtain ⟨ε, he, hpos⟩ := exists_pos_cv_zero
    have h : Ev (∃ t ≤ T, dist y (f p t) < ε) := by
      evt [hy, hpos]
      simpa [mem_image] using Metric.mem_closure_iff.mp hy ε hpos
    obtain ⟨t, ht, d⟩ := Ev.exists_and.mp h
    simp only [dist_eq_norm] at d
    refine ((hs t ht).perturb ho ?_).mem
    simp only [dist_eq_norm]
    exact cv_zero_iff.mp (squeeze_zero_norm' (d.mono (·.le)) he)
  -- Past range bounded, variation continuous uniformly there.
  evt [hp 1 le_top, cl] with hp hc
  intro q t hq ht
  have base := (hp.test cv_const ht).val.safe_univ_ord
  norm_num at hp
  have gap := cv_zero_iff.mp (hp.cv_sub hq cv_const ht)
  refine Safe.perturb ?_ ho (by simp only [dist_eq_norm]; exact gap)
  refine (base.closed isClosed_closure ?_).mono (inter_subset_right.trans hc)
  exact ht.mono fun h ↦ subset_closure ⟨_, h, rfl⟩

lemma InnerSafe.germ (hi : InnerSafe f p T S) (hp : PastReg 1 f p T) (ho : IsOpen S) :
    ∀ᶠ q in 𝓝 (p, T), ∀ t ≤ q.2, f q.1 t ∈ S := /-impl-/ by
  refine eventually_of_follows fun q hq ↦ Ev.forall_imp.mpr fun t ht ↦ ?_
  rw [nhds_prod_eq] at hq
  by_cases h : Ev (t ≤ T)
  · exact (hi hq.fst h).mem
  have hc : Cv t T := tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const hq.snd
    ((Ev.not_iff.mpr h).mono fun hn ↦ (not_le.mp hn).le) ht
  have he : f p T ∈ S := Ev.const_iff.mp (hi cv_const (Ev.all (le_refl T))).mem
  exact (hp.cat.continuousAt.tendsto.comp (hq.fst.prodMk_nhds hc)).eventually (ho.eventually_mem he)

omit [NormedSpace ℝ P] in
/-- A past-germ holds locally at every past time. -/
lemma local_past {A : P → ℝ → Prop}
    (h : ∀ᶠ q in 𝓝 (p, T), ∀ t ≤ q.2, A q.1 t)
    {t} (ht : t ≤ T) : ∀ᶠ q in 𝓝 (p, t), A q.1 q.2 := /-impl-/ by
  have co : Tendsto (fun q : P × ℝ ↦ (q.1, q.2-t+T)) (𝓝 (p, t)) (𝓝 (p, T)) := by
    simpa using (show ContinuousAt (fun q : P × ℝ ↦ (q.1, q.2-t+T)) (p, t) by fun_prop).tendsto
  filter_upwards [co.eventually h] with q h
  exact h _ (by linarith)

lemma PastReg.congr {g : P → ℝ → E} {n : ℕ∞} (hp : PastReg n f p T)
    (h : ∀ᶠ q in 𝓝 (p, T), ∀ t ≤ q.2, g q.1 t = f q.1 t) : PastReg n g p T := /-impl-/ by
  intro k hk
  obtain ⟨C, hC⟩ := hp k hk
  have co : Tendsto (fun q : P ↦ (q, T)) (𝓝 p) (𝓝 (p, T)) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  refine ⟨C, ?_⟩
  filter_upwards [hC, co.eventually h.eventually_nhds] with q h e t ht
  have eq : uncurry g =ᶠ[𝓝 (q, t)] uncurry f := local_past (A := fun q t ↦ g q t = f q t) e ht
  refine ⟨(h t ht).1.congr_of_eventuallyEq eq, fun w hw ↦ ?_⟩
  rw [pds_congr w eq]
  exact (h t ht).2 w hw

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
