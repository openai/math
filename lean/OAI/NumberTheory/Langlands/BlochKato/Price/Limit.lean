module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Outline
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Sketch
import OAI.NumberTheory.Langlands.BlochKato.Price.Bounds
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Criterion

/-!
# Ultralimits along bounded pairwise widths

Uniform bounds (on each finite set of positions) reducing addition to max.
This allows us to use bounded-price sequences with controlled support;
the pre-room part is in `Ultra/Outline` et al. For prices apply the
bound criterion in the limit.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology
open scoped Classical

namespace Ultra

variable {k I J : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  {U : Ultrafilter J} {C : J → Room k s}

private def Control (U : Ultrafilter J) (C : J → Room k s) : Prop :=
  ∀ p, Active s p → ∃ B, 0 ≤ B ∧
    ∀ᶠ j in U, ∀ x y, (C j).Lives p x → (C j).Lives p y →
      (C j).h (x + y) ≤ B * max ((C j).h x) ((C j).h y)

private lemma control
    (bound : ∀ a ∈ s, ∀ b ∈ s, ∃ B, ∀ᶠ j in U, (C j).width {a, b} ≤ B) :
    Control U C := by
  intro p hp
  have width : ∃ B, ∀ᶠ j in U, (C j).width p ≤ B := by
    obtain ⟨ne, sub⟩ := hp
    induction ne using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact ⟨0, Eventually.of_forall fun j =>
        ((C j).width_singleton (sub (by simp))).le⟩
    | cons a p h ne ih =>
      rw [Finset.cons_eq_insert] at *
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      obtain ⟨b, hb⟩ := ne
      obtain ⟨B, hB⟩ := bound a sub.1 b (sub.2 hb)
      obtain ⟨D, hD⟩ := ih sub.2
      refine ⟨B + D, ?_⟩
      filter_upwards [hB, hD] with j x y
      have pair : Active s {a, b} := ⟨by simp, by simp [Set.insert_subset_iff, sub.1, sub.2 hb]⟩
      rw [show insert a p = {a, b} ∪ p by simp [hb]]
      exact ((C j).width_union pair ⟨⟨b, hb⟩, sub.2⟩ ⟨b, by simp [hb]⟩).trans (add_le_add x y)
  obtain ⟨B, hB⟩ := width
  refine ⟨2 ^ B, by positivity, ?_⟩
  filter_upwards [hB] with j hj x y hx hy
  exact ((C j).add_le_max hp hx hy).trans <| mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hj)
    (le_max_of_le_left ((C j).nn _))

private lemma uniform_patch (hs : s.Nonempty) {x : ∀ j, (C j).V} (hx : Small U C x) :
    ∃ p, Active s p ∧ ∀ᶠ j in U, (C j).Lives p (x j) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨p, hp⟩ := hx.support
  refine ⟨insert a (p.filter (· ∈ s)),
    ⟨by simp, by simp [Set.insert_subset_iff, ha]; exact fun _ h => h.2⟩, ?_⟩
  filter_upwards [hp] with j hj
  exact Base.On.mono hj fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, i.property⟩)

private lemma sustainable (hs : s.Nonempty) (ctrl : Control U C) :
    Sustainable U C := by
  intro x y hx hy
  obtain ⟨p, hp, l⟩ := uniform_patch hs hx
  obtain ⟨q, hq, r⟩ := uniform_patch hs hy
  let t := p ∪ q
  have go : ∀ᶠ j in U, (C j).Lives t (x j) ∧ (C j).Lives t (y j) := by
    filter_upwards [l, r] with j h g
    exact ⟨h.mono (by simp [t]), g.mono (by simp [t])⟩
  refine ⟨⟨t, go.mono fun _ ⟨h, g⟩ => h.add g⟩, ?_⟩
  obtain ⟨B, nn, hB⟩ := ctrl t ⟨by simp [t, hp.1], by simp [t, hp.2, hq.2]⟩
  obtain ⟨D, hD⟩ := hx.bound
  obtain ⟨E, hE⟩ := hy.bound
  refine ⟨B * max D E, ?_⟩
  filter_upwards [go, hB, hD, hE] with j a b d e
  exact (b _ _ a.1 a.2).trans (mul_le_mul_of_nonneg_left (max_le_max d e) nn)

variable {D : Pre (o k) k s} (L : Outline U C D)

private lemma price_limit (bounded : L.Bounded) (v : D.V) :
    ∃ r, ∀ ⦃x⦄, L.rep x v → Tendsto (fun j => (C j).h (x j)) U (𝓝 r) := by
  obtain ⟨x, hx⟩ := L.repr v
  obtain ⟨B, hB⟩ := bounded hx
  let f j := (C j).h (x j)
  have mem : Set.Icc 0 B ∈ U.map f :=
    show ∀ᶠ j in U, f j ∈ Set.Icc 0 B from hB.mono fun j e => ⟨(C j).nn _, e⟩
  obtain ⟨r, -, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
  refine ⟨r, fun y hy => Tendsto.congr' (f₁ := f) ?_ hr⟩
  filter_upwards [(L.eq hx hy).mp rfl] with j hj using congrArg _ hj

private lemma charge (bounded : L.Bounded) (ctrl : Control U C) :
    ∃ P : Charge D, ∀ ⦃x v⦄, L.rep x v →
      Tendsto (fun j => (C j).h (x j)) U (𝓝 (P.h v)) := by
  choose h lim using price_limit L bounded
  refine ⟨Charge.make D h ?_ ?_ ?_ ?_ ?_ ?_, fun _ _ e => lim _ e⟩
  · intro v
    obtain ⟨x, hx⟩ := L.repr v
    exact ge_of_tendsto' (lim v hx) fun j => (C j).nn _
  · exact tendsto_nhds_unique_of_eventuallyEq (lim _ L.zero) tendsto_const_nhds
      (Eventually.of_forall fun j => (C j).h_zero)
  · exact tendsto_nhds_unique_of_eventuallyEq (lim _ L.unit) tendsto_const_nhds
      (Eventually.of_forall fun j => (C j).h_u)
  · intro v w
    obtain ⟨x, hx⟩ := L.repr v
    obtain ⟨y, hy⟩ := L.repr w
    exact tendsto_nhds_unique_of_eventuallyEq (lim _ (L.tensor hx hy))
      ((lim _ hx).mul (lim _ hy))
      (Eventually.of_forall fun j => (C j).h_t _ _)
  · intro i b v
    obtain ⟨x, hx⟩ := L.repr v
    obtain ⟨a, rfl⟩ := L.site_surj i b
    exact le_of_tendsto_of_tendsto' (lim _ (L.act hx i a)) (lim _ hx)
      fun j => (C j).h_act _ _ _
  · intro p hp
    obtain ⟨B, -, hB⟩ := ctrl p hp
    refine ⟨B, fun v w hv hw => ?_⟩
    obtain ⟨x, hx⟩ := L.repr v
    obtain ⟨y, hy⟩ := L.repr w
    refine le_of_tendsto_of_tendsto (lim _ (L.add hx hy))
      (((lim _ hx).max (lim _ hy)).const_mul B) ?_
    filter_upwards [hB, (L.lives hx _).mp hv, (L.lives hy _).mp hw] with _ b l r using b _ _ l r

end Ultra

open Ultra in
/-- Construction of room ultralimits. -/
theorem ultraAPI : UltraAPI where
  limit {k I} _ _ s _ hs U C bound := by
    have ctrl := control bound
    obtain ⟨D, L, hL⟩ := (sustainable hs ctrl).outline
    obtain ⟨P, lim⟩ := charge L hL ctrl
    have smul (a : k) (v) : P.h (a • v) = ‖a‖ * P.h v := by
      obtain ⟨x, hx⟩ := L.repr v
      exact tendsto_nhds_unique_of_eventuallyEq (lim (L.smul hx a))
        ((lim hx).const_mul ‖a‖)
        (Eventually.of_forall fun j => (C j).ground _ _)
    let E : Room k s := ⟨D, P, smul⟩
    refine ⟨E, ⟨⟨L, @lim, ?_⟩⟩⟩
    intro p hp
    have ne : P.h (D.pair p D.u D.u) ≠ 0 := by
      rw [← P.bill_eq (D.bill_wire_two p), P.wire_two hp]
      positivity
    exact ((lim (L.pair p L.unit L.unit)).log ne).div_const _

end OAI.NumberTheory.Langlands.BlochKato.Price
