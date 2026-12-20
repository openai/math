module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Path
import OAI.NumberTheory.HeckeWeil.Prism.PL.Perturb

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T MeasureTheory

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K}
variable (P : Price Site T)
variable {D : Type} [CommRing D] [Algebra K D]
variable {J : Type} [Fintype J]

open Filter Topology

variable {P} in
/-- Bare readability from available taps. -/
inductive Bare (q : Bell P D) : D → PL Site → Prop
| tap {z a} : q.Has z a → Bare q z a.pl
| add {y z f g} : Bare q y f → Bare q z g → Bare q (y + z) (f ⊓ g)
| sup {z f g} : Bare q z f → Bare q z g → Bare q z (f ⊔ g)
| mono {z f g} : Bare q z f → g ≤ f → Bare q z g

private lemma pool {q : Bell P D} {z : D} {g : PL Site} (h : Bare q z g) :
    ∃ (Y : Type) (_ : Fintype Y) (x : Y → D) (r : Y → PairS),
      (∀ y, q.Has (x y) (r y)) ∧
      ∀ p, ∃ s : Finset Y, s.Nonempty ∧ (∑ y ∈ s, x y) = z ∧ ∀ y ∈ s, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, inferInstance, fun _ => z, fun _ => a, fun _ => ha,
      fun _ => ⟨{()}, Finset.singleton_nonempty _, Finset.sum_singleton _ _, fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
    obtain ⟨s', _, hz', hg'⟩ := h' p
    refine ⟨s.disjSum s', ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩,
      by simp [Finset.sum_disjSum, hz, hz'], ?_⟩
    rintro (u | u) hu
    · exact (min_le_left ..).trans (hg u (Finset.inl_mem_disjSum.mp hu))
    · exact (min_le_right ..).trans (hg' u (Finset.inr_mem_disjSum.mp hu))
  | @sup z g g' _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    rcases le_total (g' p) (g p) with le | le
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
      refine ⟨s.disjSum ∅, ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
        exact hz
      · simpa [Sum.forall, max_eq_left le] using hg
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h' p
      refine ⟨Finset.disjSum ∅ s, ⟨.inr y, Finset.inr_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, zero_add]
        exact hz
      · simpa [Sum.forall, max_eq_right le] using hg
  | mono _ hle ih =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    refine ⟨Y, inferInstance, x, r, hx, fun p => ?_⟩
    obtain ⟨s, hs, hz, hg⟩ := h p
    exact ⟨s, hs, hz, fun y hy => (hle p).trans (hg y hy)⟩

lemma tendsto_excess [KernelAPI] (a : EReal) {f g : PL Site} (h : f 0 < g 0) (t : ℕ) :
    Tendsto (fun ε => a + (↑(∫ p, (f p - ((g - PL.const (V := Site) ε) p))⁺ ∂bose t) : EReal))
      (𝓝[>] (0 : ℝ))
      (𝓝 (a + (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal))) := by
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr h)
  have hi (ε : ℝ) (hε : ε ≤ δ) :
      Integrable (fun p => (f p - ((g - PL.const (V := Site) ε) p))⁺) (bose t) :=
    PL.integrable_excess (f := f) (g := g - PL.const ε)
      (show f 0 < g 0 - ε from lt_sub_comm.mp (hε.trans_lt hd)) t
  have ht : Tendsto (fun ε => ∫ p, (f p - ((g - PL.const (V := Site) ε) p))⁺ ∂bose t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, (f p - g p)⁺ ∂bose t)) := by
    have he0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ :=
      he0.eventually (ge_mem_nhds hδ)
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun ε hε => (hi ε hε).aestronglyMeasurable) ?_ (hi δ le_rfl) ?_
    · refine he.mono fun ε hε => .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact show (f p - (g p - ε))⁺ ≤ (f p - (g p - δ))⁺ from
        max_le_max (sub_le_sub le_rfl (sub_le_sub le_rfl hε)) le_rfl
    · refine .of_forall fun p => ?_
      have hx : Tendsto (fun ε => g p - ε) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
        simpa using (he0.const_sub (g p))
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
  exact (EReal.continuousAt_add (p := (a, (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal)))
    (by simp) (by simp)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr ht))

variable [Quiet T] [SaleAPI] [WidthRules] [Price.ScoreRules] [KernelAPI]

/-- Cost of adding a batch of taps in an arbitrary system. -/
lemma taps [Nonempty J] (q : Bell P D)
    (w : Feat (D →ₗ[K] K)) (b : J → PairS) {z : D} {g : PL Site}
    (h : Bare q z g) (h0 : env b 0 < g 0) :
    (q * pipe P b (fun _ => z)).eval w ≤ q.eval w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose 0) : EReal) := by
  obtain ⟨Y, _, x, r, hx, hg⟩ := pool P h
  let I := {s : Finset Y // s.Nonempty ∧ (∑ y ∈ s, x y) = z}
  -- It suffices to get the bound using g - ε.
  apply ge_of_tendsto (tendsto_excess (q.eval w) h0 0)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < g 0 - env b 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h0))
  filter_upwards [self_mem_nhdsWithin, hd] with ε (hε : 0 < ε) hsmall
  -- Available even after making intercepts distinct.
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine path_bound P q w b (g := g - PL.const ε)
    (show env b 0 < g 0 - ε from lt_sub_comm.mp hsmall)
    x r' hinj ?_ (fun s : I => s.val) (fun s => s.prop.1) (fun s => s.prop.2) ?_
  · exact fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)
  · intro p
    obtain ⟨s, hs, hz, hlo⟩ := hg p
    exact ⟨⟨s, hs, hz⟩, fun y hy => (sub_le_sub (hlo y hy) le_rfl).trans (hr y p).1.le⟩

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
