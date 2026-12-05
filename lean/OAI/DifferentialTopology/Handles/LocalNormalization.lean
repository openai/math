module

public import OAI.DifferentialTopology.Handles.AdjustGerms

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}

abbrev pole (n : ℕ) := (splitLastAxis n).pole
abbrev centerPair (p q : ℕ) := unitEuclideanSphere (q+1) × unitEuclideanSphere (p+1)
abbrev lowerCoordinates {n m} (z : (euclidean m × euclidean n) × centerPair m n) :
    attachingChartDomain (n+1) m := (z.2.1, z.1.1)
abbrev upperCoordinates {n m} (z : (euclidean m × euclidean n) × centerPair m n) :
    attachingChartDomain (m+1) n := (z.2.2, z.1.2)

abbrev entryMap {p q} := Prod.map id (splitLastAxis p).stereographic (α₁ := unitEuclideanSphere (q+1))
def exitMap {p q} (z : attachingChartDomain (p+1) q) := ((splitLastAxis q).stereographic z.2, z.1)

variable {c : I → centerPair p q → M}

omit [CompactSpace M] [Finite I] in
lemma local_normal_form
    (g₀ : ∀ i y, ContinuousAt (g i) (y, 0))
    (f₀ : ∀ i x, ContinuousAt (f i) (x, 0))
    (core : ∀ i j y x, coreSphere f i y = coreSphere g j x →
      i = j ∧ y = pole q ∧ x = pole p)
    (t : ∀ i, LocalDiffeoAt (c i) (pole q, pole p))
    (b : ∀ i, f i =ᶠ[𝓝 (pole q,0)] c i ∘ entryMap)
    (d : ∀ i, g i =ᶠ[𝓝 (pole p,0)] c i ∘ exitMap)
    (i j : I) (z : centerPair p q) :
    ∀ᶠ u in 𝓝 ((0 : euclidean p × euclidean q),z),
      f i (lowerCoordinates u) = g j (upperCoordinates u) ↔ i = j ∧ entryMap (lowerCoordinates u) = exitMap (upperCoordinates u) := by
  have a : ContinuousAt lowerCoordinates ((0 : euclidean p × euclidean q), z) := by fun_prop
  have a' : ContinuousAt upperCoordinates ((0 : euclidean p × euclidean q), z) := by fun_prop
  have e : ContinuousAt (entryMap ∘ lowerCoordinates) ((0 : euclidean p × euclidean q), z) := by
    unfold entryMap
    exact ContinuousAt.comp (continuousAt_fst.prodMk
      (((splitLastAxis p).smoothAt_stereographic _).continuousAt.comp continuousAt_snd)) a
  have e' : ContinuousAt (exitMap ∘ upperCoordinates) ((0 : euclidean p × euclidean q), z) :=
    ContinuousAt.comp ((((splitLastAxis q).smoothAt_stereographic _).continuousAt.comp continuousAt_snd).prodMk continuousAt_fst) a'
  rcases z with ⟨m, n⟩
  by_cases h : i = j ∧ m = pole q ∧ n = pole p
  · obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, w⟩ := (t i).inverseGerms
    unfold ContinuousAt at e e'
    rw [show (entryMap ∘ lowerCoordinates) ((0 : euclidean p × euclidean q), pole q, pole p) = (pole q, pole p) by
      simp [lowerCoordinates, entryMap]] at e
    rw [show (exitMap ∘ upperCoordinates) ((0 : euclidean p × euclidean q), pole q, pole p) = (pole q, pole p) by
      simp [exitMap]] at e'
    filter_upwards [a.eventually (b i), a'.eventually (d i), e.eventually w.leftInverseNear,
      e'.eventually w.leftInverseNear] with _ x y u v
    rw [x, y]
    exact ⟨fun h => ⟨rfl, u.symm.trans ((congr_arg _ h).trans v)⟩,
      fun h => congr_arg _ h.2⟩
  have n0 : coreSphere f i m ≠ coreSphere g j n := fun p => h (core i j m n p)
  have y := ((f₀ i m).comp (f := lowerCoordinates) a).prodMk ((g₀ j n).comp (f := upperCoordinates) a')
  have ne := y.eventually
    ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds n0)
  rcases eq_or_ne i j with rfl|r
  · have u : (m, pole p) ≠ (pole q, n) :=
      fun p => h ⟨rfl, (Prod.mk.inj p).1, (Prod.mk.inj p).2.symm⟩
    have z := (e.prodMk e').eventually
      ((isClosed_diagonal (X := centerPair p q)).isOpen_compl.mem_nhds (by
        change _ ≠ _
        simpa [entryMap, exitMap, lowerCoordinates, upperCoordinates] using u))
    filter_upwards [ne, z] with _ v w using iff_of_false v (fun p => w p.2)
  filter_upwards [ne] with _ v using iff_of_false v (fun p => r p.1)

omit [CompactSpace M] in
lemma eventually_framedNormalForm
    (g₀ : ∀ i y, ContinuousAt (g i) (y, 0))
    (f₀ : ∀ i x, ContinuousAt (f i) (x, 0))
    (core : ∀ i j y x, coreSphere f i y = coreSphere g j x →
      i = j ∧ y = pole q ∧ x = pole p)
    (t : ∀ i, LocalDiffeoAt (c i) (pole q, pole p))
    (b : ∀ i, f i =ᶠ[𝓝 (pole q,0)] c i ∘ entryMap)
    (d : ∀ i, g i =ᶠ[𝓝 (pole p,0)] c i ∘ exitMap)

    : ∀ᶠ s in 𝓝 0, FramedNormalForm f g s := by
  have v : ∀ᶠ u : euclidean p × euclidean q in 𝓝 0, ∀ i j, ∀ z ∈ @univ (centerPair p q),
      f i (lowerCoordinates (u, z)) = g j (upperCoordinates (u, z)) ↔ i = j ∧ entryMap (lowerCoordinates (u, z)) = exitMap (upperCoordinates (u, z)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      isCompact_univ.eventually_uniform_on_compact (fun _ _ => local_normal_form g₀ f₀ core t b d i j _)
  obtain ⟨r, hr, e⟩ := Metric.mem_nhds_iff.mp v
  filter_upwards [gt_mem_nhds hr] with s m
  intro i j x y z w a u
  have k := e (show (z, w) ∈ ball 0 r from mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (max_le a u) m)) i j (y, x) (mem_univ _)
  refine k.trans (and_congr Iff.rfl ?_)
  simp [entryMap, exitMap, lowerCoordinates]
  tauto

end DifferentialTopology.Handles

end

end

end OAI
