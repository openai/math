module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuity of induction
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

open Filter Topology

variable {k : Type} [Field k] [TopologicalSpace k]
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable {X : FRep k H} {f : H →* G} [f.range.FiniteIndex]

theorem IsContinuous.of_ind (hX : (X.ind f).IsContinuous)
    (hc : Continuous f) (hf : Function.Injective f) : X.IsContinuous := by
  intro x m
  obtain ⟨y, rfl⟩ := X.indEval_surjective hf 1 x
  refine ((hX y (m ∘ₗ X.indEval f 1)).comp hc).congr fun h => ?_
  rw [Function.comp_apply, LinearMap.comp_apply, indEval_ρ, one_mul, indEval_apply]

variable [SeparatelyContinuousMul G]

theorem IsContinuous.indEval (hX : X.IsContinuous) (hf : IsOpenMap f)
    (x : X.ind f) (m : X →ₗ[k] k) :
    Continuous (fun g => m (X.indEval f g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h : 𝓝 z ≤ Filter.map (fun a => f a * z) (𝓝 1) := by
    simpa only [Function.comp_def, map_one, one_mul] using ((isOpenMap_mul_right z).comp hf).nhds_le 1
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) h
  simpa only [Function.comp_def, indEval_mul, map_one, Module.End.one_apply] using
    (hX (X.indEval f z x) m).tendsto 1

variable [ContinuousAdd k]

theorem IsContinuous.ind_of_open (hX : X.IsContinuous) (hf : IsOpenMap f) :
    (X.ind f).IsContinuous := by
  classical
  intro x m
  let := Fintype.ofFinite (G ⧸ f.range)
  let s : CosetSection f := default
  obtain ⟨l, hl⟩ := (X.indCoords f s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (X.indCoords_injective f s))
  let n := m ∘ₗ l
  have h (i : G ⧸ f.range) : Continuous (fun g =>
      n (Pi.single i (X.indCoords f s ((X.ind f).ρ g x) i))) := by
    simp only [indCoords_apply, indEval_ρ]
    exact (hX.indEval hf x (n ∘ₗ LinearMap.single k (fun _ => X) i)).comp
      (continuous_const_mul (s i)⁻¹)
  refine (continuous_finsetSum Finset.univ (fun i _ => h i)).congr fun g => ?_
  rw [← map_sum, Finset.univ_sum_single]
  exact congrArg m (LinearMap.congr_fun hl _)

theorem IsContinuous.ind (hX : X.IsContinuous) (hf : IsOpenEmbedding f) :
    (X.ind f).IsContinuous :=
  hX.ind_of_open hf.isOpenMap

theorem isContinuous_ind_iff (hf : IsOpenEmbedding f) :
    (X.ind f).IsContinuous ↔ X.IsContinuous :=
  ⟨fun h => h.of_ind hf.continuous hf.injective, fun h => h.ind hf⟩

end OAI.NumberTheory.Langlands.FRep
