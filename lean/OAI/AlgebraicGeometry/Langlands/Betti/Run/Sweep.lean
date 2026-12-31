module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Average over a translation segment. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Run

open Filter Topology Set MeasureTheory
open scoped ContDiff

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def sweep (v : E) (f : E → F) (x : E) : F :=
  ∫ t in (0:ℝ)..1, f (x + t • v)

def OnTrack (v : E) (f : E → F) (x : E) : Prop :=
  ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → ∀ᶠ y in 𝓝 (x + t • v), ContDiffAt ℝ ∞ f y

namespace OnTrack

variable {v x : E} {f : E → F}

lemma cd (h : OnTrack v f x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ f (x + t • v) :=
  (h t ht).self_of_nhds

lemma deriv (h : OnTrack v f x) : OnTrack v (fderiv ℝ f) x :=
  fun t ht => (h t ht).mono fun _ hy => hy.fderiv_right (by simp)

lemma map (h : OnTrack v f x) (L : F →L[ℝ] G) : OnTrack v (L ∘ f) x :=
  fun t ht => (h t ht).mono fun _ hy => L.contDiff.contDiffAt.comp _ hy

lemma ii (h : OnTrack v f x) :
    IntervalIntegrable (fun t : ℝ => f (x + t • v)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => ((h.cd ht).continuousAt.comp
    (f := fun t : ℝ => x + t • v) (by fun_prop)).continuousWithinAt

lemma natural [CompleteSpace F] [CompleteSpace G]
    (h : OnTrack v f x) (L : F →L[ℝ] G) :
    sweep v (L ∘ f) x = L (sweep v f x) :=
  L.intervalIntegral_comp_comm h.ii

lemma eventually (h : OnTrack v f x) : ∀ᶠ z in 𝓝 x, OnTrack v f z := by
  let U := interior {y | ContDiffAt ℝ ∞ f y}
  let f' (p : E × ℝ) := p.1 + p.2 • v
  have m : ({x} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ f' ⁻¹' U := by
    rintro ⟨y,t⟩ ⟨e,ht⟩
    obtain rfl : y = x := e
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  have o := isOpen_interior (s := {y | ContDiffAt ℝ ∞ f y})
  obtain ⟨s,t,u,_,a,b,w⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (o.preimage (by unfold f'; fun_prop)) m
  filter_upwards [u.mem_nhds (a rfl)] with y hy
  exact fun r hr => mem_interior_iff_mem_nhds.mp (w (a := (y,r)) ⟨hy,b hr⟩)

variable [ProperSpace E]

lemma hasFDerivAt (h : OnTrack v f x) :
    HasFDerivAt (sweep v f) (sweep v (fderiv ℝ f) x) x := by
  obtain ⟨r,rpos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.eventually
  have c : ContinuousOn (fun p : E × ℝ => fderiv ℝ f (p.1 + p.2 • v))
      (Metric.closedBall x r ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact (((show OnTrack v f y from sub hy).deriv.cd ht).continuousAt.comp
      (f := fun p : E × ℝ => p.1 + p.2 • v) (by fun_prop)).continuousWithinAt
  obtain ⟨C,b⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn c
  have w : uIoc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ f (y + t • v)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds _ rpos) _ h.ii
    ((intervalIntegrable_iff.mp h.deriv.ii).aestronglyMeasurable)
    (Eventually.of_forall fun t ht y hy => b ⟨y,t⟩ ⟨hy,w ht⟩)
    intervalIntegrable_const
  · refine Eventually.of_forall fun t ht y hy => ?_
    have e := (show OnTrack v f y from sub hy).cd (w ht)
    exact (e.differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (t • v))
  · exact h.eventually.mono fun _ hy => (intervalIntegrable_iff.mp hy.ii).aestronglyMeasurable

lemma smooth (h : OnTrack v f x) : ContDiffAt ℝ ∞ (sweep v f) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, h.eventually, fun _ hy => (hasFDerivAt hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_, ⟨_, h.eventually, fun _ hy => hasFDerivAt hy⟩, ih h.deriv⟩

lemma along [CompleteSpace F] (h : OnTrack v f x) :
    fderiv ℝ (sweep v f) x v = f (x + v) - f x := by
  let L := ContinuousLinearMap.apply ℝ F v
  rw [h.hasFDerivAt.fderiv]
  change L (sweep v (fderiv ℝ f) x) = _
  rw [← h.deriv.natural, sweep,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => f (x + t • v))
      _ (h.deriv.map L).ii]
  · simp
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    have e : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((h.cd ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t e

end OnTrack

lemma sweep_congr {v x : E} {w y : F} {f : E → G} {g : F → G}
    (h : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → f (x + t • v) = g (y + t • w)) :
    sweep v f x = sweep w g y := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact h

lemma sweep_zero {v x : E} {f : E → F}
    (h : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → f (x + t • v) = 0) :
    sweep v f x = 0 := by
  rw [sweep_congr (g := fun _ : E => 0) (w := v) (y := x) h, sweep,
    intervalIntegral.integral_zero]

end OAI.AlgebraicGeometry.Langlands.Betti.Run
