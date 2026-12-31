module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Covariant
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-!
# Rigidity for compatible operators

Compact relative support forces vanishing, provided the range of
compact-place points escapes all compact subsets of the nongeneric locus.
This derives the vanishing used in `fc:topos:regular` without invoking
the horizon theorem. We also give the last step of the scalar-functions
argument: compatible pointwise-clear families are constant.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology Function

variable {G : Ground}

/-- Richness assumptions about compact-place points. -/
class Arena.Rich (A : Arena G) : Prop where
  escape (C : Set A.Pt) : IsCompact C → ∃ χ, A.inc χ ∉ C
  unbounded (χ : G.Pt) (C : Set G.Z) : IsCompact C → ∃ z ∉ C, z • χ = χ
  dense : Dense {z : G.Z | ∃ x y, (∃ χ : G.Pt, x • χ = χ) ∧ (∃ χ : G.Pt, y • χ = χ) ∧ z = x * y}

namespace Scores

variable {A : Arena G} [A.Rich] {M : Type} [AddCommGroup M] {s : Scores A M} [s.Laws]

theorem Strict.zero_of_tan [s.Compactifies] {m} (h : s.Strict m) (k : ∀ χ, s.tan (A.inc χ) m = 0) : m = 0 := by
  by_contra hn
  have e := (s.tendsto_q0 h).eventually (lt_mem_nhds (s.rank_pos.mpr hn))
  obtain ⟨C, c, a⟩ := mem_cocompact.mp e
  obtain ⟨χ, b⟩ := Arena.Rich.escape C c
  have p : 0 < s.q (A.inc χ) 0 m := a b
  rw [← s.rank_tan (h.strictAt _), k, s.rank_zero] at p
  exact lt_irrefl _ p

private theorem outside (A : Arena G) [A.Rich] {C : Set G.Z} (hc : IsCompact C)
    (χ : G.Pt) (x y : G.Z) : ∃ z : G.Z, z • χ = χ ∧ x * z / y ∉ C := by
  obtain ⟨z, b, e⟩ := Arena.Rich.unbounded A χ _
    (hc.image (show Continuous (fun u => x⁻¹ * (u * y)) by fun_prop))
  exact ⟨z, e, fun a => b ⟨_, a, by simp⟩⟩

theorem Eligible.zero_of_compact [s.Compactifies] {f} (h : s.Eligible f) {C} (hc : IsCompact C)
    (k : ∀ x y, x / y ∉ C → f x y = 0) (x y) : f x y = 0 := by
  refine (h.strict x y).zero_of_tan (fun χ => ?_)
  obtain ⟨z, e, b⟩ := outside A hc χ x y
  have a : x • χ = (x * z) • χ := by rw [mul_smul, e]
  rw [h.residue χ a rfl, k _ _ b, s.tan_zero]

variable {ι : Type*} {f : (ι → G.Z) → M}

namespace Covariant

theorem zero_of_compact [s.Compactifies] (h : s.Covariant f) {C} (hc : IsCompact C)
    (u v : G.Z) {i j : ι} (ne : i ≠ j)
    (k : ∀ x, u * x i / (v * x j) ∉ C → f x = 0) (x) : f x = 0 := by
  classical
  refine (h.strict x).zero_of_tan (fun χ => ?_)
  obtain ⟨z, e, b⟩ := outside A hc χ (u * x i) (v * x j)
  let y := update x i (x i * z)
  have a l : x l • χ = y l • χ := by
    by_cases t : l = i <;> simp [y, t, mul_smul, e]
  have fy : f y = 0 := k y (by simpa [y, Ne.symm ne, ← mul_assoc])
  rw [h.residue χ a, fy, s.tan_zero]

end Covariant

omit [A.Rich] in
theorem RightUC.continuous {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {g} (h : s.RightUC g) :
    letI : MetricSpace M := s.rankMetric
    Continuous (g : X → M) := by
  let : MetricSpace M := s.rankMetric
  refine continuous_iff_continuousAt.mpr (fun x => Metric.tendsto_nhds.mpr (fun ε he => ?_))
  have t : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_id.div_const x).tendsto x
  filter_upwards [t.eventually (h ε he)] with y hy
  change s.rank _ < ε
  simpa using hy x

namespace Covariant

theorem constant_update [DecidableEq ι] (h : s.Covariant f) (c : ∀ x, s.Clear (f x))
    (x i z) : f x = f (update x i z) := by
  let : MetricSpace M := s.rankMetric
  let g (a : G.Z) := update x i (x i * a)
  have fix (a b : G.Z) (χ : G.Pt) (e : b • χ = χ) : f (g a) = f (g (a * b)) := by
    have l j : g a j • χ = g (a * b) j • χ := by
      by_cases t : j = i <;> simp [g, t, mul_smul, e]
    simpa only [s.tan_clear _ (c _)] using h.residue χ l
  have cg : Continuous g := by unfold g; fun_prop
  have all a : f (g 1) = f (g a) := by
    have closed : IsClosed {b | f (g 1) = f (g b)} :=
      isClosed_eq continuous_const (h.uc.continuous.comp cg)
    refine closure_minimal ?_ closed (Arena.Rich.dense A a)
    intro b hb
    change f (g 1) = f (g b)
    revert b
    rintro _ ⟨u, v, ⟨_, eu⟩, ⟨_, ev⟩, rfl⟩
    rw [fix 1 u _ eu, one_mul, fix u v _ ev]
  simpa [g] using all ((x i)⁻¹ * z)

theorem constant [Fintype ι] (h : s.Covariant f) (c : ∀ x, s.Clear (f x))
    (x y) : f x = f y := by
  classical
  suffices k : ∀ I : Finset ι, ∀ x, (∀ i ∉ I, x i = y i) → f x = f y from
    k Finset.univ x (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro x e
    rw [funext (fun i => e i (by simp))]
  | @insert i I _ ih =>
    intro x e
    rw [h.constant_update c x i (y i)]
    apply ih
    intro j jI
    by_cases t : j = i
    · simp [t]
    · simpa [t] using e j (by simp [t, jI])

end Covariant
end Scores
end OAI.NumberTheory.Langlands.FundamentalCurve
