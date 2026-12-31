module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.Tools

-- internal

/-!
# Strong-star convergence

The `StrongStarAt` API. Key facts (`tendsto_comp_compact` and `tendsto_compact_comp`):
composing a strong-star convergent factor with a norm convergent factor with compact
limit (in either order) gives norm convergence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {ι : Type*} {l : Filter ι}
  {A C : ι → E →L[𝕜] F} {a c : E →L[𝕜] F}
  {B : ι → F →L[𝕜] G} {b : F →L[𝕜] G}

open Spectral ContinuousLinearMap -- internal

theorem of_tendsto (h : Tendsto A l (𝓝 a)) : StrongStarAt A l a := /-impl-/ by
  refine ⟨bound_lim h, fun x => ?_, fun f => ?_⟩
  · exact ((apply 𝕜 F x).continuous.tendsto a).comp h
  · exact ((compL 𝕜 E F 𝕜 f).continuous.tendsto a).comp h

theorem const (a : E →L[𝕜] F) : StrongStarAt (fun _ => a) l a := /-impl-/ by
  exact of_tendsto tendsto_const_nhds

theorem filter_mono {m : Filter ι} (h : StrongStarAt A l a) (hm : m ≤ l) :
    StrongStarAt A m a := /-impl-/ by
  exact ⟨Bound.mono h.bound hm, fun x => (h.strong x).mono_left hm,
    fun f => (h.dual f).mono_left hm⟩

theorem tendsto_comp {κ : Type*} {m : Filter κ} {φ : κ → ι} (h : StrongStarAt A l a)
    (hφ : Tendsto φ m l) : StrongStarAt (fun i => A (φ i)) m a := /-impl-/ by
  exact ⟨h.bound.imp fun _ => hφ.eventually, fun x => (h.strong x).comp hφ,
    fun f => (h.dual f).comp hφ⟩

theorem clm_apply {x : ι → E} {x₀ : E} (h : StrongStarAt A l a) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => A i (x i)) l (𝓝 (a x₀)) := /-impl-/ by
  exact Bound.joint h.bound hx (h.strong x₀)

-- begin internal
-- Dual map. Use it for both the joint convergence and density arguments;
-- (term :) occasionally to avoid costly unification against the goal
-- before the dual maps are inferred.

private def adj (a : E →L[𝕜] F) : (F →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜 := a.precomp 𝕜

private lemma adj_bound (hb : Bound A l) : Bound (fun i => adj (A i)) l := by
  refine hb.imp fun C h => h.mono fun i hi => le_trans ?_ hi
  refine opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  exact (opNorm_comp_le _ _).trans_eq (mul_comm _ _)

-- end internal

theorem dual_comp {x : ι → F →L[𝕜] 𝕜} {x₀} (h : StrongStarAt A l a) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => (x i).comp (A i)) l (𝓝 (x₀.comp a)) := /-impl-/ by
  exact ((adj_bound h.bound).joint hx (h.dual x₀) :)

theorem add (hA : StrongStarAt A l a) (hC : StrongStarAt C l c) :
    StrongStarAt (fun i => A i + C i) l (a + c) := /-impl-/ by
  refine ⟨Bound.add hA.bound hC.bound, fun x => (hA.strong x).add (hC.strong x), fun f => ?_⟩
  simp only [comp_add]
  exact (hA.dual f).add (hC.dual f)

theorem neg (hA : StrongStarAt A l a) : StrongStarAt (fun i => -A i) l (-a) := /-impl-/ by
  refine ⟨Bound.neg hA.bound, fun x => (hA.strong x).neg, fun f => ?_⟩
  simp only [comp_neg]
  exact (hA.dual f).neg

theorem sub (hA : StrongStarAt A l a) (hC : StrongStarAt C l c) :
    StrongStarAt (fun i => A i - C i) l (a - c) := /-impl-/ by
  simp only [sub_eq_add_neg]; exact hA.add hC.neg

theorem comp (hB : StrongStarAt B l b) (hA : StrongStarAt A l a) :
    StrongStarAt (fun i => (B i).comp (A i)) l (b.comp a) := /-impl-/ by
  exact ⟨Bound.comp hB.bound hA.bound, fun x => hB.clm_apply (hA.strong x),
    fun f => (hA.dual_comp (hB.dual f) :)⟩

theorem pow {T : ι → E →L[𝕜] E} {t} (h : StrongStarAt T l t) (n : ℕ) :
    StrongStarAt (fun i => T i ^ n) l (t ^ n) := /-impl-/ by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.comp h

theorem tendsto_comp_compact (hB : StrongStarAt B l b) (hA : Tendsto A l (𝓝 a))
    (hc : IsCompactOperator a) :
    Tendsto (fun i => (B i).comp (A i)) l (𝓝 (b.comp a)) := /-impl-/ by
  exact Bound.tendsto_comp_compact hB.bound hB.strong hA hc

theorem tendsto_compact_comp (hA : StrongStarAt A l a) (hB : Tendsto B l (𝓝 b))
    (hc : IsCompactOperator b) :
    Tendsto (fun i => (B i).comp (A i)) l (𝓝 (b.comp a)) := /-impl-/ by
  refine norm_lim fun u hu x hx => ?_
  have h := hA.filter_mono hu
  have hw : Tendsto (fun i => b (A i (x i) - a (x i))) u (𝓝 0) := by
    apply ((Bound.clm h.bound hx).sub (hx.map a)).compact_weak hc
    intro f
    simp only [map_sub]
    exact (hx.diff_clm (h.dual f) :)
  have hn := (Bound.clm h.bound hx).diff_clm (hB.mono_left hu)
  simpa only [comp_apply, map_sub, sub_add_sub_cancel, add_zero] using hn.add hw

theorem of_dense (hb : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (h : Dense {x | Tendsto (fun i => A i x) l (𝓝 (a x))})
    (hd : Dense {f : F →L[𝕜] 𝕜 | Tendsto (fun i => f.comp (A i)) l (𝓝 (f.comp a))}) :
    StrongStarAt A l a := /-impl-/ by
  refine ⟨hb, Bound.dense hb h, ?_⟩
  exact (adj_bound hb).dense (a := adj a) hd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt
