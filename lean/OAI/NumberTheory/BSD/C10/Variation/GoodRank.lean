module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Regularity at zero for the interval rank function. -/
structure GoodRank (m : X → ℝ) : Prop where
  cd : ContDiffAt ℝ 1 m 0
  lip (x : X) : ∃ C, ∃ s ∈ 𝓝 (0 : X), LipschitzOnWith C (fun z => fderiv ℝ m z x) s

/-- A continuous mixed derivative near zero, with prescribed value at zero. -/
@[expose]
def Mixed (m : X → ℝ) (x y : X) (c : ℝ) : Prop :=
  ∃ g : X → ℝ, (∀ᶠ z in 𝓝 0,
    HasLineDerivAt ℝ (fun w => fderiv ℝ m w x) (g z) z y ∧ ContinuousAt g z) ∧
    g 0 = c

variable {m n : X → ℝ} {x y : X} {a b : ℝ}

namespace GoodRank

theorem eventually_cd (h : GoodRank m) : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 1 m z :=
  h.cd.eventually (by decide)

theorem eventually_diff (h : GoodRank m) : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ m z :=
  h.eventually_cd.mono fun _ hz => hz.differentiableAt one_ne_zero

theorem eventually_cont (h : GoodRank m) : ∀ᶠ z in 𝓝 0, ContinuousAt m z :=
  h.eventually_cd.mono fun _ hz => hz.continuousAt

theorem eventually_cont_fderiv (h : GoodRank m) :
    ∀ᶠ z in 𝓝 0, ContinuousAt (fderiv ℝ m) z :=
  h.eventually_cd.mono fun _ hz => hz.continuousAt_fderiv one_ne_zero

theorem eventually_cont_apply (h : GoodRank m) (x : X) :
    ∀ᶠ z in 𝓝 0, ContinuousAt (fun w => fderiv ℝ m w x) z :=
  h.eventually_cont_fderiv.mono fun _ hz => hz.clm_apply continuousAt_const

omit [NormedSpace ℝ X] in
private theorem lip_congr {f g : X → ℝ} (he : f =ᶠ[𝓝 0] g) {C} {s : Set X}
    (hs : s ∈ 𝓝 0) (hg : LipschitzOnWith C g s) :
    ∃ C', ∃ s' ∈ 𝓝 (0 : X), LipschitzOnWith C' f s' := by
  refine ⟨C, s ∩ {z | f z = g z}, inter_mem hs he,
    LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  rw [show f z = g z from hz.2, show f w = g w from hw.2]
  exact hg.dist_le_mul z hz.1 w hw.1

theorem fderiv_apply_congr (he : m =ᶠ[𝓝 0] n) (x : X) :
    (fun z => fderiv ℝ m z x) =ᶠ[𝓝 0] (fun z => fderiv ℝ n z x) :=
  (he.fderiv (𝕜 := ℝ)).mono fun _ hz => DFunLike.congr_fun hz x

theorem congr (h : GoodRank m) (he : m =ᶠ[𝓝 0] n) :
    GoodRank n where
  cd := h.cd.congr_of_eventuallyEq he.symm
  lip x := by
    obtain ⟨C, s, hs, hm⟩ := h.lip x
    exact lip_congr (fderiv_apply_congr he.symm x) hs hm

theorem const (c : ℝ) : GoodRank (fun _ : X => c) where
  cd := contDiffAt_const
  lip x :=
    ⟨0, univ, univ_mem, LipschitzOnWith.of_dist_le_mul fun z _ w _ => by simp⟩

theorem fderiv_apply_add (h : GoodRank m) (k : GoodRank n) (x : X) :
    (fun z => fderiv ℝ (fun w => m w + n w) z x) =ᶠ[𝓝 0]
      (fun z => fderiv ℝ m z x + fderiv ℝ n z x) := by
  filter_upwards [h.eventually_diff, k.eventually_diff] with z hm hn
  rw [fderiv_fun_add hm hn]
  rfl

theorem add (h : GoodRank m) (k : GoodRank n) : GoodRank (fun z => m z + n z) where
  cd := h.cd.add k.cd
  lip x := by
    obtain ⟨C, s, hs, hm⟩ := h.lip x
    obtain ⟨D, t, ht, hn⟩ := k.lip x
    exact lip_congr (h.fderiv_apply_add k x) (inter_mem hs ht)
      ((hm.mono inter_subset_left).add (hn.mono inter_subset_right))

theorem sum {ι : Type*} {s : Finset ι} {m : ι → X → ℝ} (h : ∀ i ∈ s, GoodRank (m i)) :
    GoodRank (fun z => ∑ i ∈ s, m i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem fderiv_apply_const_mul (h : GoodRank m) (c : ℝ) (x : X) :
    (fun z => fderiv ℝ (fun w => c * m w) z x) =ᶠ[𝓝 0]
      (fun z => c * fderiv ℝ m z x) := by
  filter_upwards [h.eventually_diff] with z hm
  rw [fderiv_const_mul hm]
  rfl

theorem const_mul (h : GoodRank m) (c : ℝ) : GoodRank (fun z => c * m z) where
  cd := contDiffAt_const.mul h.cd
  lip x := by
    obtain ⟨C, s, hs, hm⟩ := h.lip x
    exact lip_congr (h.fderiv_apply_const_mul c x) hs
      ((c • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp_lipschitzOnWith hm)

theorem fderiv_apply_compCLM (h : GoodRank m) (L : Y →L[ℝ] X) (u : Y) :
    (fun z => fderiv ℝ (fun w => m (L w)) z u) =ᶠ[𝓝 0]
      (fun z => fderiv ℝ m (L z) (L u)) := by
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [hl.eventually h.eventually_diff] with z hm
  change fderiv ℝ (m ∘ L) z u = _
  rw [fderiv_comp z hm L.differentiableAt, L.fderiv]
  rfl

theorem compCLM (h : GoodRank m) (L : Y →L[ℝ] X) :
    GoodRank (fun z => m (L z)) where
  cd := (show ContDiffAt ℝ 1 m (L 0) by simpa using h.cd).comp 0 L.contDiff.contDiffAt
  lip u := by
    obtain ⟨C, s, hs, hm⟩ := h.lip (L u)
    have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    exact lip_congr (h.fderiv_apply_compCLM L u) (hl hs)
      (hm.comp L.lipschitzWith.lipschitzOnWith (fun _ hz => hz))

end GoodRank

namespace Mixed

theorem congr (h : Mixed m x y a) (he : m =ᶠ[𝓝 0] n) :
    Mixed n x y a := by
  obtain ⟨g,hg,h0⟩ := h
  refine ⟨g, ?_, h0⟩
  filter_upwards [hg, (GoodRank.fderiv_apply_congr he.symm x).eventuallyEq_nhds] with z hz he
  exact ⟨hz.1.congr_of_eventuallyEq he, hz.2⟩

theorem const (c : ℝ) (x y : X) : Mixed (fun _ => c) x y 0 := by
  refine ⟨fun _ => 0, Eventually.of_forall fun z => ⟨?_, continuousAt_const⟩, rfl⟩
  simpa [HasLineDerivAt] using hasDerivAt_const (0:ℝ) (0:ℝ)

theorem add (h : Mixed m x y a) (k : Mixed n x y b) (hm : GoodRank m) (hn : GoodRank n) :
    Mixed (fun z => m z + n z) x y (a + b) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  refine ⟨fun z => f z + g z, ?_, rfl⟩
  filter_upwards [hf, hg, (hm.fderiv_apply_add hn x).eventuallyEq_nhds] with z h k he
  refine ⟨HasLineDerivAt.congr_of_eventuallyEq ?_ he, h.2.add k.2⟩
  exact HasDerivAt.add h.1 k.1

theorem const_mul (h : Mixed m x y a) (hm : GoodRank m) (c : ℝ) :
    Mixed (fun z => c * m z) x y (c * a) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun z => c * f z, ?_, rfl⟩
  filter_upwards [hf, (hm.fderiv_apply_const_mul c x).eventuallyEq_nhds] with z h he
  refine ⟨HasLineDerivAt.congr_of_eventuallyEq ?_ he, continuousAt_const.mul h.2⟩
  exact HasDerivAt.const_mul c h.1

theorem sum {ι : Type*} {s : Finset ι} {m : ι → X → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, Mixed (m i) x y (c i)) (hm : ∀ i ∈ s, GoodRank (m i)) :
    Mixed (fun z => ∑ i ∈ s, m i z) x y (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0 x y
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hm' := fun j (hj : j ∈ s) => hm j (by simp [hj])
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])) hm')
      (hm i (by simp)) (GoodRank.sum hm')

theorem compCLM (L : Y →L[ℝ] X) {u v : Y}
    (h : Mixed m (L u) (L v) a) (hm : GoodRank m) :
    Mixed (fun z => m (L z)) u v a := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun z => f (L z), ?_, by simp⟩
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [hl.eventually hf, (hm.fderiv_apply_compCLM L u).eventuallyEq_nhds] with z h he
  refine ⟨HasLineDerivAt.congr_of_eventuallyEq ?_ he, h.2.comp L.continuous.continuousAt⟩
  simpa only [HasLineDerivAt, map_add, map_smul] using h.1

end Mixed
end OAI.NumberTheory.BSD.C10
