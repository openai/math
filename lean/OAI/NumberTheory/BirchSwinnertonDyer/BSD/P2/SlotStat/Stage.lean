module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Base

/-!
# RR: strict numerical inertia, and its inheritance after further cuts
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

/-- Stability of the domain under active moves. -/
structure Stable (Ω : Set T) (s : Finset I) : Prop where
  add {D E : T} : D ∈ Ω → E.support ⊆ (s : Set I) → D + E ∈ Ω

/-- Support of all cuts. -/
def Supported (ps : List (Cut T)) (s : Finset I) : Prop :=
  ∀ A ∈ ps, A.val.support ⊆ (s : Set I)

lemma Supported.avoids {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s t : Finset I} {ps : List (Cut (Twist I P S))}
    (h : Supported ps s) (ht : Disjoint t s) : Avoids ps t :=
  fun A hA _ hi hj => disjoint_left.mp ht hi (h A hA hj)

namespace Stable

lemma univ {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} : Stable (Set.univ : Set (Twist I P S)) s := ⟨by simp⟩

lemma subset {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s t : Finset I} {Ω : Set (Twist I P S)}
    (h : Stable Ω s) (ht : t ⊆ s) : Stable Ω t :=
  ⟨fun hD hE => h.add hD (hE.trans ht)⟩

lemma minus {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {Ω : Set (Twist I P S)} {D E : Twist I P S} (h : Stable Ω s)
    (hD : D ∈ Ω) (hE : E.support ⊆ (s : Set I)) :
    D - E ∈ Ω := by rw [sub_eq_add_neg]; exact h.add hD (by simpa)

lemma plus {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {Ω : Set (Twist I P S)} {D : Twist I P S} {i : I} (h : Stable Ω s)
    (hD : D ∈ Ω) (hi : i ∈ s) (x : P) : D + unary i x ∈ Ω :=
  h.add hD ((support_unary ..).trans (Set.singleton_subset_iff.mpr hi))

lemma bridge {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {Ω : Set (Twist I P S)} {D : Twist I P S} {i j : I} (h : Stable Ω s)
    (hD : D ∈ Ω) (hi : i ∈ s) (hj : j ∈ s) (x : S) : D + pair i j x ∈ Ω :=
  h.add hD ((support_pair ..).trans (by simp [Set.insert_subset_iff,hi,hj]))

lemma band {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {Ω : Set (Twist I P S)} {D E : Twist I P S} (h : Stable Ω s)
    (hD : D ∈ Ω) (hb : Band s D E) : E ∈ Ω := by
  simpa using h.add hD hb.support

variable (h : Stable Ω s)
include h

lemma corners (hD : D ∈ Ω) (hp : Supported ps s) :
    Corners ps D (· ∈ Ω) := by
  induction ps generalizing D with
  | nil => simpa
  | cons A ps ih =>
    simp only [Supported, List.forall_mem_cons] at hp
    exact (Corners.cons _).mpr ⟨ih hD hp.2, ih (h.minus hD hp.1) hp.2⟩

end Stable

/-- Degree bounds (numerical). -/
def Floor (b : SlotStat T) (ps : List (Cut T)) (D : T) (q : ℤ) : Prop :=
  ∀ ⦃k⦄, k < q → b.betti ps D k = 0

def Ceil (b : SlotStat T) (ps : List (Cut T)) (D : T) (q : ℤ) : Prop :=
  ∀ ⦃k⦄, q < k → b.betti ps D k = 0

lemma Floor.mono {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {q k : ℤ} {D : Twist I P S} {ps : List (Cut (Twist I P S))}
    (h : b.Floor ps D q) (hk : k ≤ q) : b.Floor ps D k :=
  fun _ h' => h (h'.trans_le hk)

lemma Ceil.mono {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {q k : ℤ} {D : Twist I P S} {ps : List (Cut (Twist I P S))}
    (h : b.Ceil ps D q) (hk : q ≤ k) : b.Ceil ps D k :=
  fun _ h' => h (hk.trans_lt h')

/-- Concentration. -/
lemma at_signed {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {q : ℤ} {D : Twist I P S} {ps : List (Cut (Twist I P S))}
    (h : b.Floor ps D q) (h' : b.Ceil ps D q) :
    b.At ps D q (b.signed q ps D) :=
  at_of_concentrated fun _ hk => hk.lt_or_gt.elim (fun e => h e) (fun e => h' e)

namespace Kit

lemma tot_floor {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {q : ℤ} {D : Twist I P S} {ps qs : List (Cut (Twist I P S))}
    (K : b.Kit)
    (h : Corners qs D (fun E => b.Floor ps E q)) :
    b.Floor (qs ++ ps) D (q - qs.length) := by
  induction qs generalizing D with
  | nil => simpa using h
  | cons A qs ih =>
    obtain ⟨h,h'⟩ := (Corners.cons _).mp h
    intro k hk
    rw [List.length_cons] at hk
    rw [List.cons_append]
    exact K.cons_eq_zero (ih h' (by omega)) (ih h (by omega))

lemma tot_ceil {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {q : ℤ} {D : Twist I P S} {ps qs : List (Cut (Twist I P S))}
    (K : b.Kit)
    (h : Corners qs D (fun E => b.Ceil ps E q)) :
    b.Ceil (qs ++ ps) D q := by
  induction qs generalizing D with
  | nil => simpa using h
  | cons A qs ih =>
    obtain ⟨h,h'⟩ := (Corners.cons _).mp h
    intro k hk
    rw [List.cons_append]
    exact K.cons_eq_zero (ih h' (by omega)) (ih h hk)

/-- A shift supported in v, gaining M there, with unchanged statistics. -/
lemma gain {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {v : Finset I} {ps : List (Cut (Twist I P S))}
    (K : b.Kit)
    (h : b.Pliable ps v) (M : ℝ) :
    ∃ G : Twist I P S, G.support ⊆ (v : Set I) ∧ G.seam = 0 ∧
      (∀ i ∈ v, M ≤ G.width i) ∧ ∀ Z, b.betti ps (Z + G) = b.betti ps Z := by
  induction v using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i v hi ih =>
    obtain ⟨p,hp,hv⟩ := h i (mem_insert_self ..) M
    obtain ⟨G,hG,hs,hw,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨G + unary i p.val,?_,by simp [hs],?_,fun Z => ?_⟩
    · exact (support_add ..).trans (Set.union_subset (hG.trans (by simp))
        ((support_unary ..).trans (by simp)))
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · have : G.width j = 0 := width_eq_zero fun h => hi (hG h)
        simpa [this]
      · simpa [ne_of_mem_of_not_mem hj hi] using hw j hj
    · rw [← add_assoc]
      exact (K.betti_add (hv _)).trans (hb Z)

variable (K : b.Kit)
include K

/-- Both signs for degree bounds. -/
lemma shift (h : b.Pliable ps v) (M : ℝ) (ht : Disjoint t v) :
    ∃ G : T, G.support ⊆ (v : Set I) ∧
      (∀ Z, Paid t v M Z → Room (Z + G) (t ∪ v)) ∧
      (∀ Z, b.betti ps (Z + G) = b.betti ps Z) ∧
      ∀ Z, b.betti ps (Z - G) = b.betti ps Z := by
  obtain ⟨G,hG,hs,hw,hb⟩ := K.gain h M
  refine ⟨G,hG,fun Z hp => ?_,hb,fun Z => by simpa using (hb (Z-G)).symm⟩
  simpa [Room,hs] using hp G.width ⟨fun i hi =>
    (width_eq_zero (fun hx => disjoint_left.mp ht hi (hG hx))).ge,hw⟩

end Kit

/-- Active strict numerical inertia (no boundary tests required).
`K` is an index for convenience throughout the calculation. -/
structure Stage (K : b.Kit) (Ω : Set T) (s : Finset I) (ps : List (Cut T))
    (q : ℤ) : Prop extends Stable Ω s where
  floor {D : T} {t : Finset I} : t ⊆ s → D ∈ Ω → Room (-D) t →
    b.Floor ps D (q + t.card)
  ceil {D : T} {t : Finset I} : t ⊆ s → D ∈ Ω → Room D t →
    b.Ceil ps D (q + s.card - t.card)

namespace Stage

lemma low {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {s : Finset I} {q : ℤ} {Ω : Set (Twist I P S)}
    {D : Twist I P S} {ps : List (Cut (Twist I P S))} {K : b.Kit} (h : Stage K Ω s ps q)
    (hD : D ∈ Ω) : b.Floor ps D q := by
  simpa using h.floor (empty_subset _) hD Room.empty

lemma wide {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {s : Finset I} {q : ℤ} {Ω : Set (Twist I P S)}
    {D : Twist I P S} {ps : List (Cut (Twist I P S))} {K : b.Kit} (h : Stage K Ω s ps q)
    (hD : D ∈ Ω) (hr : Room D s) : b.Ceil ps D q := by
  simpa using h.ceil Subset.rfl hD hr

variable {K : b.Kit} (h : Stage K Ω s ps q)
include h

lemma nonneg_room (hD : D ∈ Ω) (hr : Room D s) : 0 ≤ b.signed q ps D :=
  K.nonneg_of_at (at_signed (h.low hD) (h.wide hD hr))

/-- Slot upper bound by totalizing wide corners. -/
lemma tot_wide (hD : D ∈ Ω) (hs : Supported qs s)
    (hc : Corners qs D (fun E => Room E s)) : b.Ceil (qs ++ ps) D q :=
  K.tot_ceil fun _ hp => h.wide (h.corners hD hs _ hp) (hc _ hp)

/-- Further cuts, totalized after moving silently. Slot accounting
loses nothing when the number of new cuts equals the number of
axes being taken out of the active set. -/
theorem erase (hv : v ⊆ s) (hs : Supported qs v)
    (hc : qs.length = v.card) (hp : b.Pliable (qs ++ ps) v) :
    Stage K Ω (s \ v) (qs ++ ps) q := by
  have stable := h.subset hv
  have sets {t : Finset I} (ht : t ⊆ s \ v) :
      Disjoint t v ∧ t ∪ v ⊆ s :=
    ⟨disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (ht hi)).2),
      union_subset (ht.trans sdiff_subset) hv⟩
  refine ⟨h.subset sdiff_subset, ?_, ?_⟩
  · intro D t ht hD hr k hk
    obtain ⟨hd,hsub⟩ := sets ht
    obtain ⟨M,hM⟩ := (hr.lower (hs.avoids hd) K.cheap v).exists
    obtain ⟨G,hG,hw,_,hb⟩ := K.shift hp M hd
    rw [← hb D]
    have hn := card_union_of_disjoint hd
    apply K.tot_floor (q := q + (t ∪ v).card) _ (by omega)
    intro us hu
    apply h.floor hsub (stable.corners (stable.minus hD hG) hs _ hu)
    rw [sub_right_comm, neg_sub, sub_eq_add_neg, add_comm]
    apply hw
    exact hM _ hu
  · intro D t ht hD hr k hk
    obtain ⟨hd,hsub⟩ := sets ht
    obtain ⟨M,hM⟩ := (hr.upper (hs.avoids hd) K.cheap v).exists
    obtain ⟨G,hG,hw,hb,_⟩ := K.shift hp M hd
    rw [← hb D]
    have hn := card_union_of_disjoint hd
    have hn' := card_sdiff_add_card_eq_card hv
    apply K.tot_ceil (q := q + s.card - (t ∪ v).card) _ (by omega)
    intro us hu
    apply h.ceil hsub (stable.corners (stable.add hD hG) hs _ hu)
    rw [add_sub_right_comm]
    exact hw _ (hM _ hu)

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
