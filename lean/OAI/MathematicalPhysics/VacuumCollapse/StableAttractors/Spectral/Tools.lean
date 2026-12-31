module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Convergence lemmas

Helpers for strong-star and quasi-compact convergence. We often test
convergence against finer ultrafilters (`norm_lim`); in particular,
along any ultrafilter a compact operator takes a bounded weakly null
family to a strongly null one (`compact_weak`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

variable {𝕜 E F G ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {l : Filter ι} {u : Ultrafilter ι}

/-- Eventually bounded in norm. -/
def Bound (x : ι → E) (l : Filter ι) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ‖x i‖ ≤ C

variable {x y : ι → E} {x₀ : E}

lemma Bound.mono (h : Bound x l) {m : Filter ι} (hm : m ≤ l) : Bound x m :=
  h.imp fun _ hb => hb.filter_mono hm

lemma bound_lim (h : Tendsto x l (𝓝 x₀)) : Bound x l :=
  h.norm.isBoundedUnder_le

lemma bound_const (a : E) : Bound (fun _ => a) l := bound_lim tendsto_const_nhds

lemma Bound.add (hx : Bound x l) (hy : Bound y l) : Bound (fun i => x i + y i) l := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, (hC.and hD).mono fun i hi =>
    (norm_add_le _ _).trans (add_le_add hi.1 hi.2)⟩

lemma Bound.neg (hx : Bound x l) : Bound (fun i => -x i) l := by simpa only [Bound, norm_neg]

lemma Bound.sub (hx : Bound x l) (hy : Bound y l) : Bound (fun i => x i - y i) l := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  {A : ι → E →L[𝕜] F} {a : E →L[𝕜] F} {B : ι → F →L[𝕜] G}

lemma Bound.clm (hA : Bound A l) (hx : Bound x l) : Bound (fun i => A i (x i)) l := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hx
  exact ⟨C * D, (hC.and hD).mono fun i hi => (A i).le_of_opNorm_le_of_le hi.1 hi.2⟩

lemma Bound.map (hx : Bound x l) (f : E →L[𝕜] F) : Bound (fun i => f (x i)) l :=
  (bound_const f).clm hx

lemma Bound.comp (hB : Bound B l) (hA : Bound A l) :
    Bound (fun i => (B i).comp (A i)) l := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨D, hD⟩ := hA
  exact ⟨C * D, (hC.and hD).mono fun i hi => (opNorm_comp_le _ _).trans <|
    mul_le_mul hi.1 hi.2 (norm_nonneg _) ((norm_nonneg _).trans hi.1)⟩

lemma Bound.clm_zero (hA : Bound A l) (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => A i (x i)) l (𝓝 0) :=
  hx.op_zero_isBoundedUnder_le (g := A) hA (fun v f => f v) fun v f =>
    (f.le_opNorm v).trans_eq (mul_comm _ _)

lemma Bound.zero_clm (hx : Bound x l) (hA : Tendsto A l (𝓝 0)) :
    Tendsto (fun i => A i (x i)) l (𝓝 0) :=
  hA.op_zero_isBoundedUnder_le (g := x) hx (fun f v => f v) le_opNorm

lemma Bound.diff_clm (hx : Bound x l) (hA : Tendsto A l (𝓝 a)) :
    Tendsto (fun i => A i (x i) - a (x i)) l (𝓝 0) := by
  have h := tendsto_sub_nhds_zero_iff.mpr hA
  exact hx.zero_clm h

lemma Bound.joint (hA : Bound A l) (hx : Tendsto x l (𝓝 x₀))
    {z : F} (hz : Tendsto (fun i => A i x₀) l (𝓝 z)) :
    Tendsto (fun i => A i (x i)) l (𝓝 z) := by
  simpa only [map_sub, sub_add_cancel, zero_add] using
    (hA.clm_zero (tendsto_sub_nhds_zero_iff.mpr hx)).add hz

/-- Density test for strong convergence. -/
lemma Bound.dense (hA : Bound A l)
    (hd : Dense {z | Tendsto (fun i => A i z) l (𝓝 (a z))}) (z : E) :
    Tendsto (fun i => A i z) l (𝓝 (a z)) := by
  obtain ⟨C, hC⟩ := hA.sub (bound_const a)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let s := {w : E | C * ‖z - w‖ < ε / 2}
  have hs : s ∈ 𝓝 z :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show C * ‖z - z‖ < ε / 2 from by simpa using half_pos hε)
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp (hd z) s hs
  change Tendsto (fun i => A i w) l (𝓝 (a w)) at hw'
  filter_upwards [hC, Metric.tendsto_nhds.mp hw' (ε / 2) (half_pos hε)] with i hi hi'
  rw [dist_eq_norm] at hi' ⊢
  have hh := ((A i - a).le_of_opNorm_le hi (z - w)).trans_lt hw
  rw [map_sub] at hh
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add hh hi').trans_eq (add_halves ε))

lemma compact_lim {X : Type*} [TopologicalSpace X] {s : Set X} {z : ι → X}
    (hc : IsCompact s) (hm : ∀ᶠ i in (u : Filter ι), z i ∈ s) :
    ∃ y ∈ s, Tendsto z u (𝓝 y) :=
  hc.ultrafilter_le_nhds' (u.map z) hm

lemma Bound.compact (hx : Bound x u) (hc : IsCompactOperator a) :
    ∃ y, Tendsto (fun i => a (x i)) u (𝓝 y) := by
  obtain ⟨C, hC⟩ := hx
  have hc' := hc.isCompact_closure_image_closedBall (f := a.toLinearMap) C
  exact (compact_lim hc' (hC.mono fun i hi =>
    subset_closure ⟨x i, mem_closedBall_zero_iff.mpr hi, rfl⟩)).imp fun _ => And.right

lemma Bound.compact_weak (hx : Bound x u) (hc : IsCompactOperator a)
    (hw : ∀ f : E →L[𝕜] 𝕜, Tendsto (fun i => f (x i)) u (𝓝 0)) :
    Tendsto (fun i => a (x i)) u (𝓝 0) := by
  obtain ⟨z, hz⟩ := hx.compact hc
  have hz0 : z = 0 :=
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f =>
      tendsto_nhds_unique ((f.continuous.tendsto z).comp hz) (hw (f.comp a))
  rwa [← hz0]

lemma choose_ev {X : Type*} [Nonempty X] {P : ι → X → Prop} (h : ∀ᶠ i in l, ∃ z, P i z) :
    ∃ z : ι → X, ∀ᶠ i in l, P i (z i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma ultra_all {X : Type*} [Nonempty X] {P Q : ι → X → Prop}
    (h : ∀ z : ι → X, (∀ᶠ i in (u : Filter ι), P i (z i)) → ∀ᶠ i in (u : Filter ι), Q i (z i)) :
    ∀ᶠ i in (u : Filter ι), ∀ x, P i x → Q i x := by
  by_contra hn
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
  push Not at hn
  obtain ⟨z, hz⟩ := choose_ev hn
  obtain ⟨i, hi, hi'⟩ := ((h z (hz.mono fun _ => And.left)).and hz).exists
  exact hi'.2 hi

lemma norm_test {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ι → E, (∀ᶠ i in (u : Filter ι), ‖x i‖ = 1) →
      ∀ᶠ i in (u : Filter ι), ‖A i (x i)‖ ≤ C) :
    ∀ᶠ i in (u : Filter ι), ‖A i‖ ≤ C :=
  (ultra_all h).mono fun _ => opNorm_le_of_unit_norm hC

lemma norm_lim
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ x : ι → E, Bound x u →
      Tendsto (fun i => A i (x i) - a (x i)) u (𝓝 0)) :
    Tendsto A l (𝓝 a) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  suffices ∀ᶠ i in (u : Filter ι), ‖A i - a‖ ≤ ε / 2 by
    exact this.mono fun i hi => (dist_eq_norm _ _).trans_lt (hi.trans_lt (half_lt_self hε))
  apply norm_test (half_pos hε).le
  intro x hx
  exact ((h u hu x ⟨1, hx.mono fun _ => le_of_eq⟩).norm.eventually
    (ge_mem_nhds (by simpa using half_pos hε)))

/-- Norm convergence on a norm-convergent compact right factor only needs
strong convergence and a bound on the left factor. -/
lemma Bound.tendsto_comp_compact {b : F →L[𝕜] G}
    (hb : Bound B l) (hB : ∀ y, Tendsto (fun i => B i y) l (𝓝 (b y)))
    (hA : Tendsto A l (𝓝 a)) (hc : IsCompactOperator a) :
    Tendsto (fun i => (B i).comp (A i)) l (𝓝 (b.comp a)) := by
  refine norm_lim fun u hu x hx => ?_
  obtain ⟨y, hy⟩ := hx.compact hc
  have hy' : Tendsto (fun i => A i (x i)) u (𝓝 y) := by
    simpa only [sub_add_cancel, zero_add] using (hx.diff_clm (hA.mono_left hu)).add hy
  have h := (hb.mono hu).joint hy' ((hB y).mono_left hu)
  simpa only [sub_self, comp_apply, Function.comp_apply] using
    h.sub ((b.continuous.tendsto y).comp hy)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral
