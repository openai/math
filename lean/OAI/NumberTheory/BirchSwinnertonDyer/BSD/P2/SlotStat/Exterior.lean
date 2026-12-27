module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools

/-!
# RR: exterior axes with no nonnull seams among them
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

/-- Active unit rectangle (zero internal seams, widths one). -/
structure UnitRect (D : T) (s : Finset I) : Prop where
  seam (i : I) : i ∈ s → ∀ j ∈ s, D.seam i j = 0
  width (i : I) : i ∈ s → D.width i = 1

lemma UnitRect.null {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S}
    (h : UnitRect D s) : D.seam.NullOn s :=
  fun i hi j hj => by rw [h.seam i hi j hj]; simp


lemma UnitRect.volume {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S}
    (h : UnitRect D s) : volume s D = 1 := prod_eq_one h.width

/-- Normalization on active rectangles. -/
structure Normal (b : SlotStat T) (Ω : Set T) (s : Finset I) (ps : List (Cut T))
    (q : ℤ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  normalized {D : T} : D ∈ Ω → UnitRect D s → b.signed q ps D = c

/-- Strict stage with normalization. -/
structure Canvas (K : b.Kit) (Ω : Set T) (s : Finset I) (ps : List (Cut T))
    (q : ℤ) (c : ℝ) : Prop extends Stage K Ω s ps q, Normal b Ω s ps q c

variable {K : b.Kit}

/-- Splitting into negative and positive widths. -/
lemma split_signs {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S}
    (hv : volume s D ≠ 0) :
    ∃ t ⊆ s, ∃ v ⊆ s, t.card + v.card = s.card ∧
      (∀ i ∈ t, 0 < (-D).width i) ∧ (∀ i ∈ v, 0 < D.width i) ∧
      0 ≤ (-1 : ℝ)^t.card * volume s D := by
  let p i := D.width i < 0
  refine ⟨_, filter_subset p s, _, filter_subset (¬p ·) s,
    card_filter_add_card_filter_not _,fun i hi => ?_,fun i hi => ?_,?_⟩
  · simpa using (mem_filter.mp hi).2
  · obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact lt_of_le_of_ne (not_lt.mp hp) (Ne.symm (prod_ne_zero_iff.mp hv _ hi))
  · rw [← prod_const, prod_filter, volume, ← prod_mul_distrib]
    apply prod_nonneg
    intro i hi
    split <;> linarith

lemma Kit.signed_sign (K : b.Kit) (m : ℕ) {x : ℝ}
    (hl : b.Floor ps D (q+m)) (hr : b.Ceil ps D (q+m))
    (hx : 0 ≤ (-1 : ℝ)^m * x) : 0 ≤ b.signed q ps D * x := by
  have h := mul_nonneg (K.nonneg_of_at (at_signed hl hr)) hx
  have e : b.signed (q+m) ps D = b.signed q ps D * (-1)^m := by
    simp [signed, zpow_add₀]
    ring
  rwa [e,mul_assoc, ← mul_assoc _ _ x, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul] at h

namespace Stage

variable (h : Stage K Ω s ps q)
include h

lemma exterior_sign (hD : D ∈ Ω) (hn : D.seam.NullOn s) :
    0 ≤ b.signed q ps D * volume s D := by
  by_cases hz : volume s D = 0
  · simp [hz]
  obtain ⟨t,ht,v,hv,hc,hl,hr,hx⟩ := split_signs hz
  exact K.signed_sign t.card
    (h.floor ht hD (.of_null (hn.neg.mono ht) hl))
    ((h.ceil hv hD (.of_null (hn.mono hv) hr)).mono (by omega)) hx

theorem exterior (hD : D ∈ Ω) (hn : D.seam.NullOn s) :
    ∃ c, 0 ≤ c ∧ ∀ E, Band s D E → b.signed q ps E = c * volume s E :=
  linearity K.mass_surj (K.flexible q ps) (fun _ hE =>
    h.exterior_sign (h.band hD hE) (hE.seam.symm ▸ hn))

/-- Read the coefficient by unit differences in all exterior axes. -/
lemma fill (hD : D ∈ Ω) (hn : D.seam.NullOn s) (x : I → P)
    (hx : ∀ i ∈ s, mass (x i) = 1) :
    b.signed q ps D = mixed s x (b.signed q ps) D * volume s D := by
  obtain ⟨c,-,he⟩ := h.exterior hD hn
  rw [he D .refl,mixed_congr_band he, mixed_volume, _root_.ite_eq_left Subset.rfl,
    prod_eq_one hx]
  simp [volume]

end Stage

/-- Initial normalization with all axes active. -/
lemma Stage.initial (h : Stage K Set.univ univ ps q) :
    ∃ c, Normal b Set.univ univ ps q c := by
  obtain ⟨c,hc,he⟩ := h.exterior (Set.mem_univ 0) (fun i _ j _ => by simp)
  refine ⟨c,hc,fun {D} _ hu => ?_⟩
  have hb : Band univ 0 D := by
    refine ⟨?_,by simp⟩
    ext i j
    simpa using hu.seam i (by simp) j (by simp)
  simpa [hu.volume] using he D hb

lemma Canvas.rectangle (h : Canvas K Ω s ps q c) (hD : D ∈ Ω)
    (hr : ∀ i ∈ s, ∀ j ∈ s, D.seam i j = 0) :
    b.signed q ps D = c * volume s D := by
  obtain ⟨y, -, he⟩ := h.exterior hD
    (fun i hi j hj => by rw [hr i hi j hj]; simp)
  obtain ⟨Z,hZ,hw⟩ := Band.exists_widths K.mass_surj D s (fun _ => 1)
  have hu : UnitRect Z s := ⟨by rwa [hZ.seam],hw⟩
  rw [← h.normalized (h.band hD hZ) hu, he Z hZ, hu.volume, mul_one]
  exact he D .refl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
