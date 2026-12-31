module

public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ends of curves

Convenience API, e.g. for arrival/escape along geodesics or causal
curves parametrized on arbitrary intervals. The filter `topOf I` is
the future end of the parameter interval I: tend to a right endpoint
if it has one, or to infinity if unbounded above. If there is a
maximum then it is concentrated there (the curve arrives).

We use abbreviations for easy interoperability (these are just limits
at `atTop` / `atBot` on I).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology

/-- Future end filter. -/
abbrev topOf (I : Set ℝ) : Filter ℝ := map (Subtype.val : I → ℝ) atTop

/-- Past end filter. -/
abbrev botOf (I : Set ℝ) : Filter ℝ := map (Subtype.val : I → ℝ) atBot

variable {I J : Set ℝ} {P : ℝ → Prop} {a b : ℝ}

lemma topOf_neBot (h : I.Nonempty) : (topOf I).NeBot :=
  letI := h.to_subtype
  inferInstance

lemma eventually_topOf (h : I.Nonempty) :
    (∀ᶠ t in topOf I, P t) ↔ ∃ a ∈ I, ∀ t ∈ I, a ≤ t → P t := by
  let := h.to_subtype
  rw [topOf, eventually_map, eventually_atTop]
  simp only [Subtype.exists, Subtype.forall, Subtype.mk_le_mk, exists_prop]

lemma self_mem_topOf : I ∈ topOf I :=
  Eventually.of_forall (f := (atTop : Filter I)) fun x => x.property

lemma eventually_ge_topOf (ha : a ∈ I) : ∀ᶠ t in topOf I, a ≤ t :=
  eventually_ge_atTop (⟨a, ha⟩ : I)

lemma frequently_topOf (h : I.Nonempty) :
    (∃ᶠ t in topOf I, P t) ↔ ∀ a ∈ I, ∃ t ∈ I, a ≤ t ∧ P t := by
  rw [Filter.Frequently, eventually_topOf h]
  push Not
  rfl

/-- Passing to a final segment. -/
lemma topOf_eq_of_mem (sub : J ⊆ I) (mem : J ∈ topOf I) : topOf J = topOf I := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · rw [subset_empty_iff.mp sub]
  have := topOf_neBot h
  have h' := Filter.nonempty_of_mem mem
  refine Filter.ext fun s => ?_
  rw [← eventually_mem_set, ← eventually_mem_set, eventually_topOf h']
  constructor
  · rintro ⟨a, ha, h⟩
    filter_upwards [mem, eventually_ge_topOf (sub ha)] with t using h t
  · intro h₁
    obtain ⟨a, ha, h₂⟩ := (eventually_topOf h).mp (h₁.and mem)
    exact ⟨a, (h₂ a ha le_rfl).2, fun t ht ht' => (h₂ t (sub ht) ht').1⟩

lemma topOf_inter_Ici (ha : a ∈ I) : topOf (I ∩ Ici a) = topOf I :=
  topOf_eq_of_mem inter_subset_left (inter_mem self_mem_topOf (eventually_ge_topOf ha))

lemma topOf_pure (h : IsGreatest I a) : topOf I = pure a := by
  have top : IsTop (⟨a, h.1⟩ : I) := fun x => h.2 x.property
  rw [topOf, atTop_eq_pure_of_isTop top, map_pure]

lemma topOf_nhdsLT (oc : I.OrdConnected) (ne : I.Nonempty) (bd : BddAbove I)
    (openRight : sSup I ∉ I) : topOf I = 𝓝[<] (sSup I) := by
  have sub : I ⊆ Iio (sSup I) := fun a ha =>
    lt_of_le_of_ne (le_csSup bd ha) (fun eq => openRight (eq ▸ ha))
  refine map_coe_atTop_of_Ioo_subset sub fun _ _ => ?_
  obtain ⟨a, ha⟩ := ne
  refine ⟨a, sub ha, fun t ht => ?_⟩
  obtain ⟨_, hb, hb'⟩ := exists_lt_of_lt_csSup ⟨_, ha⟩ ht.2
  exact oc.out ha hb ⟨ht.1.le, hb'.le⟩

lemma topOf_atTop (oc : I.OrdConnected) (unbd : ¬BddAbove I) : topOf I = atTop := by
  have h := not_bddAbove_iff.mp unbd
  obtain ⟨a, ha, _⟩ := h 0
  refine map_val_atTop_of_Ici_subset (a := a) fun t ht => ?_
  obtain ⟨_, hb, hb'⟩ := h t
  exact oc.out ha hb ⟨ht, hb'.le⟩

lemma topOf_Icc (h : a ≤ b) : topOf (Icc a b) = pure b := topOf_pure (isGreatest_Icc h)

lemma topOf_Ioc (h : a < b) : topOf (Ioc a b) = pure b := topOf_pure (isGreatest_Ioc h)

lemma topOf_Ioo (h : a < b) : topOf (Ioo a b) = 𝓝[<] b := map_coe_Ioo_atTop h

lemma topOf_Ico (h : a < b) : topOf (Ico a b) = 𝓝[<] b :=
  map_coe_atTop_of_Ioo_subset Ico_subset_Iio_self (fun _ _ => ⟨_, h, Ioo_subset_Ico_self⟩)

lemma topOf_Iic (a : ℝ) : topOf (Iic a) = pure a := topOf_pure isGreatest_Iic

lemma topOf_Iio (a : ℝ) : topOf (Iio a) = 𝓝[<] a := map_coe_Iio_atTop a

lemma topOf_Ici (a : ℝ) : topOf (Ici a) = atTop := map_val_Ici_atTop a

lemma topOf_Ioi (a : ℝ) : topOf (Ioi a) = atTop := map_val_Ioi_atTop a

lemma topOf_univ : topOf univ = atTop :=
  map_val_atTop_of_Ici_subset (a := 0) (subset_univ _)

lemma botOf_neBot (h : I.Nonempty) : (botOf I).NeBot :=
  letI := h.to_subtype
  inferInstance

lemma eventually_botOf (h : I.Nonempty) :
    (∀ᶠ t in botOf I, P t) ↔ ∃ a ∈ I, ∀ t ∈ I, t ≤ a → P t := by
  let := h.to_subtype
  rw [botOf, eventually_map, eventually_atBot]
  simp only [Subtype.exists, Subtype.forall, Subtype.mk_le_mk, exists_prop]

lemma self_mem_botOf : I ∈ botOf I :=
  Eventually.of_forall (f := (atBot : Filter I)) fun x => x.property

lemma eventually_le_botOf (ha : a ∈ I) : ∀ᶠ t in botOf I, t ≤ a :=
  eventually_le_atBot (⟨a, ha⟩ : I)

lemma frequently_botOf (h : I.Nonempty) :
    (∃ᶠ t in botOf I, P t) ↔ ∀ a ∈ I, ∃ t ∈ I, t ≤ a ∧ P t := by
  rw [Filter.Frequently, eventually_botOf h]
  push Not
  rfl

/-- Passing to an initial segment. -/
lemma botOf_eq_of_mem (sub : J ⊆ I) (mem : J ∈ botOf I) : botOf J = botOf I := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · rw [subset_empty_iff.mp sub]
  have := botOf_neBot h
  have h' := Filter.nonempty_of_mem mem
  refine Filter.ext fun s => ?_
  rw [← eventually_mem_set, ← eventually_mem_set, eventually_botOf h']
  constructor
  · rintro ⟨a, ha, h⟩
    filter_upwards [mem, eventually_le_botOf (sub ha)] with t using h t
  · intro h₁
    obtain ⟨a, ha, h₂⟩ := (eventually_botOf h).mp (h₁.and mem)
    exact ⟨a, (h₂ a ha le_rfl).2, fun t ht ht' => (h₂ t (sub ht) ht').1⟩

lemma botOf_inter_Iic (ha : a ∈ I) : botOf (I ∩ Iic a) = botOf I :=
  botOf_eq_of_mem inter_subset_left (inter_mem self_mem_botOf (eventually_le_botOf ha))

lemma botOf_pure (h : IsLeast I a) : botOf I = pure a := by
  have bot : IsBot (⟨a, h.1⟩ : I) := fun x => h.2 x.property
  rw [botOf, atBot_eq_pure_of_isBot bot, map_pure]

lemma botOf_nhdsGT (oc : I.OrdConnected) (ne : I.Nonempty) (bd : BddBelow I)
    (openLeft : sInf I ∉ I) : botOf I = 𝓝[>] (sInf I) := by
  have sub : I ⊆ Ioi (sInf I) := fun a ha =>
    lt_of_le_of_ne (csInf_le bd ha) (fun eq => openLeft (eq.symm ▸ ha))
  refine map_coe_atBot_of_Ioo_subset sub fun _ _ => ?_
  obtain ⟨a, ha⟩ := ne
  refine ⟨a, sub ha, fun t ht => ?_⟩
  obtain ⟨_, hb, hb'⟩ := exists_lt_of_csInf_lt ⟨_, ha⟩ ht.1
  exact oc.out hb ha ⟨hb'.le, ht.2.le⟩

lemma botOf_atBot (oc : I.OrdConnected) (unbd : ¬BddBelow I) : botOf I = atBot := by
  have h := not_bddBelow_iff.mp unbd
  obtain ⟨a, ha, _⟩ := h 0
  refine map_val_atBot_of_Iic_subset (a := a) fun t ht => ?_
  obtain ⟨_, hb, hb'⟩ := h t
  exact oc.out hb ha ⟨hb'.le, ht⟩

lemma botOf_Icc (h : a ≤ b) : botOf (Icc a b) = pure a := botOf_pure (isLeast_Icc h)

lemma botOf_Ico (h : a < b) : botOf (Ico a b) = pure a := botOf_pure (isLeast_Ico h)

lemma botOf_Ioo (h : a < b) : botOf (Ioo a b) = 𝓝[>] a := map_coe_Ioo_atBot h

lemma botOf_Ioc (h : a < b) : botOf (Ioc a b) = 𝓝[>] a :=
  map_coe_atBot_of_Ioo_subset Ioc_subset_Ioi_self (fun _ _ => ⟨_, h, Ioo_subset_Ioc_self⟩)

lemma botOf_Ici (a : ℝ) : botOf (Ici a) = pure a := botOf_pure isLeast_Ici

lemma botOf_Ioi (a : ℝ) : botOf (Ioi a) = 𝓝[>] a := map_coe_Ioi_atBot a

lemma botOf_Iic (a : ℝ) : botOf (Iic a) = atBot := map_val_Iic_atBot a

lemma botOf_Iio (a : ℝ) : botOf (Iio a) = atBot := map_val_Iio_atBot a

lemma botOf_univ : botOf univ = atBot :=
  map_val_atBot_of_Iic_subset (a := 0) (subset_univ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
