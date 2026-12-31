module

public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# End filters of sets

`upperEnd s` (dually, `lowerEnd`) packages the filter tending to the upper end
of s from within s, e.g. `atTop` if s is a final unbounded interval, or
`𝓝[<] b` for a real interval ending at b and excluding b. Used to
discuss endpoints of curves without case splits.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set
open scoped Topology

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
variable {s t : Set α} {a b : α}

@[to_dual]
def upperEnd (s : Set α) : Filter α := map ((↑) : s → α) atTop

@[to_dual]
lemma upperEnd_neBot (hs : s.Nonempty) : (upperEnd s).NeBot := by
  have := hs.to_subtype
  unfold upperEnd
  infer_instance

@[to_dual]
lemma eventually_upperEnd (hs : s.Nonempty) {P : α → Prop} :
    (∀ᶠ x in upperEnd s, P x) ↔ ∃ x ∈ s, ∀ y ∈ s, x ≤ y → P y := by
  have := hs.to_subtype
  simp [upperEnd, Subtype.forall, Subtype.exists]

@[to_dual]
lemma upperEnd_mem (s : Set α) : ∀ᶠ x in upperEnd s, x ∈ s :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

@[to_dual]
lemma upperEnd_ge (ha : a ∈ s) : ∀ᶠ x in upperEnd s, a ≤ x :=
  eventually_map.mpr (eventually_ge_atTop (⟨a, ha⟩ : s))

@[to_dual]
lemma upperEnd_eq_pure (ha : IsGreatest s a) : upperEnd s = pure a := by
  have := upperEnd_neBot ⟨a, ha.1⟩
  rw [← this.le_pure_iff]
  rw [le_pure_iff]
  filter_upwards [upperEnd_mem s, upperEnd_ge ha.1] with x hx hxa
  exact (ha.2 hx).antisymm hxa

@[to_dual]
lemma upperEnd_image {f : α → β} (hf : MonotoneOn f s) :
    upperEnd (f '' s) = map f (upperEnd s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [image_empty]
    simp [upperEnd, filter_eq_bot_of_isEmpty]
  ext t
  change (∀ᶠ y in _, y ∈ t) ↔ (∀ᶠ x in upperEnd s, f x ∈ t)
  rw [eventually_upperEnd (hs.image f), eventually_upperEnd hs]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, fun z hz hxz => h _ ⟨z, hz, rfl⟩ (hf hx hz hxz)⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hle
    rcases le_total x z with hxz | hzx
    · exact h z hz hxz
    · rw [(hf hz hx hzx).antisymm hle]
      exact h x hx le_rfl

lemma lowerEnd_image_anti {f : α → β} (hf : AntitoneOn f s) :
    lowerEnd (f '' s) = map f (upperEnd s) :=
  upperEnd_image (β := βᵒᵈ) hf

lemma upperEnd_image_anti {f : α → β} (hf : AntitoneOn f s) :
    upperEnd (f '' s) = map f (lowerEnd s) :=
  lowerEnd_image (β := βᵒᵈ) hf

@[to_dual]
lemma upperEnd_eq_of_mem (hs : s.Nonempty) (hts : t ⊆ s) (ht : t ∈ upperEnd s) :
    upperEnd t = upperEnd s := by
  have := upperEnd_neBot hs
  ext V
  change (∀ᶠ x in upperEnd t, x ∈ V) ↔ (∀ᶠ x in upperEnd s, x ∈ V)
  constructor
  · rw [eventually_upperEnd (Filter.nonempty_of_mem ht)]
    rintro ⟨a, ha, h⟩
    filter_upwards [ht, upperEnd_ge (hts ha)] using h
  · rw [eventually_upperEnd hs, eventually_upperEnd (Filter.nonempty_of_mem ht)]
    rintro ⟨a, ha, h⟩
    obtain ⟨b, hab, hb⟩ := ((upperEnd_ge ha).and ht).exists
    exact ⟨b, hb, fun x hx hbx => h x (hts hx) (hab.trans hbx)⟩

@[to_dual]
lemma upperEnd_inter_Ici (ha : a ∈ s) : upperEnd (s ∩ Ici a) = upperEnd s :=
  upperEnd_eq_of_mem ⟨_, ha⟩ inter_subset_left <|
    inter_mem (upperEnd_mem s) (upperEnd_ge ha)

@[to_dual]
lemma upperEnd_univ [Nonempty α] : upperEnd (univ : Set α) = atTop :=
  map_val_atTop_of_Ici_subset (a := Classical.ofNonempty) (subset_univ _)

@[to_dual]
lemma upperEnd_Ici (a : α) : upperEnd (Ici a) = atTop :=
  map_val_Ici_atTop _

@[to_dual]
lemma upperEnd_Ioi [NoMaxOrder α] (a : α) : upperEnd (Ioi a) = atTop :=
  map_val_Ioi_atTop _

variable [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]

lemma upperEnd_Iio (a : α) : upperEnd (Iio a) = 𝓝[<] a :=
  map_coe_Iio_atTop _

lemma lowerEnd_Ioi (a : α) : lowerEnd (Ioi a) = 𝓝[>] a :=
  map_coe_Ioi_atBot _

lemma upperEnd_Ioo (h : a < b) : upperEnd (Ioo a b) = 𝓝[<] b :=
  map_coe_Ioo_atTop h

lemma lowerEnd_Ioo (h : a < b) : lowerEnd (Ioo a b) = 𝓝[>] a :=
  map_coe_Ioo_atBot h

lemma upperEnd_Ico (h : a < b) : upperEnd (Ico a b) = 𝓝[<] b :=
  map_coe_atTop_of_Ioo_subset Ico_subset_Iio_self
    (fun _ _ => ⟨_, h, Ioo_subset_Ico_self⟩)

lemma lowerEnd_Ioc (h : a < b) : lowerEnd (Ioc a b) = 𝓝[>] a :=
  map_coe_atBot_of_Ioo_subset Ioc_subset_Ioi_self
    (fun _ _ => ⟨_, h, Ioo_subset_Ioc_self⟩)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
