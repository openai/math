module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SplitSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good

/-! # Split kernels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [Group C]
variable (H : OpenSubgroup G) (φ : H →ₜ* C)

namespace Split

/-- Cell lifted from split coordinates. -/
def liftCell (U : Profile.Cell C) : Profile.Cell G where
  carrier := (Prod.snd ⁻¹' (H : Set G)) ∩ (send H φ ⁻¹' (U : Set (TimeGroup C)))
  measurableSet := (measurable_snd H.isOpen.measurableSet).inter
    ((continuous_send H φ).measurable U.measurableSet_coe)
  compact := ((U.compact.image continuous_fst).prod isCompact_univ).closure_of_subset
    (fun _ h => ⟨⟨_, subset_closure h.2, rfl⟩, Set.mem_univ _⟩)

lemma mem_cell (U : Profile.Cell C) (z : TimeGroup G) :
    z ∈ liftCell H φ U ↔ z.2 ∈ H ∧ send H φ z ∈ U := Iff.rfl

lemma lift_layer (U : Profile.Cell C) (a : ℝ) :
    lift H φ (U.layer a) = (liftCell H φ U).layer (H.index * a) := by
  ext z
  rw [Profile.Cell.coe_layer]
  by_cases hz : z.2 ∈ H
  · rw [lift_pos _ _ _ hz, Profile.Cell.coe_layer]
    by_cases h : send H φ z ∈ (U : Set (TimeGroup C))
    · have hh : z ∈ (liftCell H φ U : Set (TimeGroup G)) := ⟨hz, h⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hh,
        mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hm => h hm.2), mul_zero]
  · rw [lift_neg _ _ _ hz, Set.indicator_of_notMem (fun hm => hz hm.1)]

variable [IsTopologicalGroup C]

lemma lift_right (f : Profile C) (z : TimeGroup H) :
    lift H φ (f.right (TimeGroup.map φ z)) = (lift H φ f).right (incl H z) := by
  ext x
  rw [Profile.right_apply]
  by_cases hx : x.2 ∈ H
  · rw [lift_pos _ _ _ hx, Profile.right_apply]
    obtain ⟨x, rfl⟩ := (mem_range_incl H x).2 hx
    have hh : (incl H (x * z⁻¹)).2 ∈ H := (x * z⁻¹).2.property
    rw [← map_inv (incl H), ← map_mul, lift_pos _ _ _ hh, send_incl, send_incl,
      map_mul, map_inv]
  · have : (x * (incl H z)⁻¹).2 ∉ H := fun h => hx (by
      rw [← inv_mul_cancel_right x (incl H z)]
      exact H.mul_mem h z.2.property)
    rw [lift_neg _ _ _ hx, lift_neg _ _ _ this]

lemma lift_right_tau (f : Profile C) (n : ℝ) :
    lift H φ (f.right (tauBack n)) = (lift H φ f).right (tauBack n) := by
  simpa [tauBack, TimeGroup.map] using lift_right H φ f (tauBack n)

lemma lift_right_low (f : Profile C) (z : TimeGroup H) (n : ℝ) :
    lift H φ (f.right ((TimeGroup.map φ z)⁻¹ * tauBack n)) =
      (lift H φ f).right ((incl H z)⁻¹ * tauBack n) := by
  have h := lift_right H φ f (z⁻¹ * tauBack n)
  rw [map_mul, map_mul, map_inv, map_inv] at h
  simpa [tauBack, TimeGroup.map] using h

end Split

namespace KernelSource

variable {R : Arith} {P : PrimePlaces R}
open Split

/-- Split kernel, same tape source by definition. -/
@[instance_reducible] def split (k : KernelSource R G) : KernelSource R C where
  toTapeSource := k.toTapeSource
  ker w f := k.ker w (lift H φ f)

variable {k : KernelSource R G} {s : Sample P G} {m : ℝ}

lemma ker_split (w) (f) : (k.split H φ).ker w f = k.ker w (lift H φ f) := rfl
lemma height_split (w) (f) : (k.split H φ).height w f = k.height w (lift H φ f) := rfl

variable [IsTopologicalGroup C]

lemma split_layerContact (γ : ReturnGerm P) (z : TimeGroup H) (w l u)
    (U : Profile.Cell C) (a t r) :
    (k.split H φ).LayerContact γ (m * H.index) (TimeGroup.map φ z) w l u U a t r ↔
      k.LayerContact γ m (incl H z) w l u (liftCell H φ U)
        (H.index * a) (H.index * t) (H.index * r) := by
  simp only [LayerContact, ker_split, lift_right_low, lift_layer, ← mul_sub, ← mul_add]
  have he (x y) : m * H.index * (x * y) = m * (x * (H.index * y)) := by ring
  rw [he, he]
  rfl

variable [CompactSpace C]

lemma RankLaws.split (hk : k.RankLaws) (hφ : Function.Surjective φ) :
    (k.split H φ).RankLaws where
  source := hk.source
  rk_ker hw f := by rw [ker_split, hk.rk_ker hw, mass_lift _ _ hφ]; rfl
  ker_sup hw f g := by rw [ker_split, lift_sup, hk.ker_sup hw]; rfl

variable [T2Space C]

lemma Contact.split (hk : k.Contact s m) :
    (k.split H φ).Contact (s.split H φ) (m * H.index) := by
  intro γ hγ w hw l u hl hlu U hu a t r ha ht hr hrat
  obtain ⟨hγ, hz⟩ := (γ.selected_split H φ).1 hγ
  obtain ⟨z, he⟩ := (mem_range_incl H _).2 hz
  rw [γ.theta_split, ← he, send_incl, split_layerContact, he]
  have hi : 0 < (H.index : ℝ) := zero_lt_one.trans_le (one_le_index H)
  exact hk γ hγ hw hl hlu (liftCell H φ U) (fun x h => hu (send H φ x) h.2)
    (mul_nonneg hi.le ha) (mul_nonneg hi.le ht) (mul_pos hi hr)
    (by rw [← mul_add]; gcongr)

lemma Good.split (hk : k.Good s m) (hφ : Function.Surjective φ) (hf : (k.split H φ).CanFocus) :
    (k.split H φ).Good (s.split H φ) (m * H.index) where
  toRankLaws := hk.toRankLaws.split H φ hφ
  visible hw f := hk.visible hw _
  cheap hw f := by
    simp only [ker_split, lift_right_tau]
    exact hk.cheap hw (lift H φ f)
  canFocus := hf
  contact := hk.contact.split H φ
  sample := hk.sample.split H φ hφ

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
