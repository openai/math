module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Accounting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Det

/-!
# Inventory for deletions

v records axes carrying the marks (or the whole marked forest in P3).
u records frozen zero-width leaves: there are q of them, counted in
both signs along with any active inertia test.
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

variable {K : b.Rig}

structure Frozen (Ω : Set T) (s u : Finset I) : Prop where
  disjoint : Disjoint s u
  plus {D : T} : D ∈ Ω → ∀ {t : Finset I}, t ⊆ s → D.BigOn t 0 →
    D.BigOn (t ∪ u : Finset I) 0
  minus {D : T} : D ∈ Ω → ∀ {t : Finset I}, t ⊆ s → (-D).BigOn t 0 →
    (-D).BigOn (t ∪ u : Finset I) 0

structure Box (K : b.Rig) (Ω : Set T) (s : Finset I)
    (ps : List (Cut T)) (q : ℤ) : Prop extends Stable Ω s where
  inventory :
    ∃ u v, Frozen Ω s u ∧ Roster K ps v ∧ Disjoint (s ∪ u) v ∧
      (u.card : ℤ) = q ∧ (Fintype.card I : ℤ) = s.card + v.card + 2*q

/-- State of the determinant recurrence. -/
structure Good (K : b.Rig) (Ω : Set T) (s : Finset I)
    (ps : List (Cut T)) (q : ℤ) (c : ℝ) : Prop
    extends Box K Ω s ps q, Normal b Ω s ps q c

lemma Roster.box (h : Roster K ps sᶜ) : Box K Set.univ s ps 0 :=
  ⟨.univ, ∅, sᶜ, ⟨by simp,by simp,by simp⟩,h,by rw [union_empty]; exact disjoint_compl_right,by simp,by
    have := card_add_card_compl s; omega⟩

lemma Box.full (h : Box K Ω s ps q) : Full K.toKit Ω s ps q := by
  obtain ⟨u,v,hf,hr,hd,hq,hc⟩ := h.inventory
  have make {t : Finset I} (ht : t ⊆ s) :
      (t ∪ u).card = t.card + u.card ∧ Ticket K.key ps (t ∪ u) v :=
    ⟨card_union_of_disjoint (hf.disjoint.mono_left ht),
      hr.ticket (hd.mono_left (union_subset_union ht Subset.rfl))⟩
  refine ⟨h.toStable,fun ht hD hw => ?_,fun ht hD hw => ?_⟩
  · obtain ⟨hm,hk⟩ := make ht
    exact (hk.floor (hf.minus hD ht hw)).mono (by omega)
  · obtain ⟨hm,hk⟩ := make ht
    exact (hk.ceil (hf.plus hD ht hw)).mono (by omega)

lemma Frozen.subset {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s t : Finset I} {Ω : Set (Twist I P S)} {u}
    (h : Frozen Ω s u) (ht : t ⊆ s) : Frozen Ω t u :=
  ⟨h.disjoint.mono_left ht,fun hD _ ht' => h.plus hD (ht'.trans ht),
    fun hD _ ht' => h.minus hD (ht'.trans ht)⟩

lemma Box.erase_unary (h : Box K Ω s ps q) (hi : i ∈ s) (p : Cut P) :
    Box K Ω (s.erase i) (unaryCut i p :: ps) q := by
  obtain ⟨u,v,hf,hr,hd,hq,hc⟩ := h.inventory
  have hiv := disjoint_left.mp hd (mem_union_left u hi)
  refine ⟨h.subset (erase_subset ..),
    u, _,hf.subset (erase_subset ..), hr.root hiv p,?_,hq,?_⟩
  · exact disjoint_insert_right.mpr ⟨by simp [disjoint_left.mp hf.disjoint hi],
      hd.mono_left (union_subset_union (erase_subset ..) Subset.rfl)⟩
  · have := card_erase_add_one hi
    rw [card_insert_of_notMem hiv]
    omega

lemma UnitRect.det (hu : UnitRect D s) : D.rrDet s = 1 := by
  rw [rrDet_null hu.null]
  exact hu.volume

namespace Good

variable (h : Good K Ω s ps q c)
include h

lemma panel : Panel K.toKit Ω s ps q c :=
  ⟨h.full,h.toNormal⟩

lemma rr_star (hD : D ∈ Ω) (hi : i ∈ s) (hn : D.seam.StarOn s i) :
    b.signed q ps D = c * D.rrDet s := by
  rw [rrDet_star hi hn]
  exact h.panel.star hD hi hn

lemma rr_null (hD : D ∈ Ω) (hn : D.seam.NullOn s) :
    b.signed q ps D = c * D.rrDet s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [h.normalized hD ⟨by simp,by simp⟩,rrDet_empty,mul_one]
  · exact h.rr_star hD hi (hn.starOn i)

/-- First deletion, imposing a unary. No leaf hypothesis. On the
remaining unit rectangles all active nonnull seams run through i,
so we can take the difference on a star. -/
lemma root (hi : i ∈ s) (p : Cut P) :
    Good K Ω (s.erase i) (unaryCut i p :: ps) q (c * mass p.val) := by
  refine ⟨h.erase_unary hi p, mul_nonneg h.nonneg (map_nonneg _ p.2), ?_⟩
  intro D hD hu
  have hm : D - unary i p.val ∈ Ω :=
    h.minus hD ((support_unary ..).trans (by simpa))
  have hn := SeamTuple.starOn_iff_erase.mpr hu.null
  have he := rrDet_change (D := D - unary i p.val) (E := D)
    hi (fun j _ hj => by simp [hj]) (by simp)
  rw [K.toKit.signed_cons,coe_unaryCut,h.rr_star hD hi hn,
    h.rr_star hm hi (by simpa), he,hu.det]
  simp
  ring

end Good


def discrepancy (b : SlotStat T) (s : Finset I) (q : ℤ) (c : ℝ)
    (ps : List (Cut T)) (D : T) : ℝ :=
  b.signed q ps D - c * D.rrDet s

theorem disc_zero {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {s : Finset I} {q : ℤ} {c : ℝ}
    {D : Twist I P S} {ps : List (Cut (Twist I P S))} :
    b.discrepancy s q c ps D = 0 ↔ b.signed q ps D = c * D.rrDet s :=
  sub_eq_zero

namespace Good

/-- Discrepancy is unchanged by unary moves, provided RR is known
on erasing that axis. -/
theorem disc_unary (h : Good K Ω s ps q c) (hD : D ∈ Ω) (hi : i ∈ s) (x : P)
    (ih : ∀ E ∈ Ω, E.seam = D.seam →
      ∀ {ps' c'}, Good K Ω (s.erase i) ps' q c' →
        b.signed q ps' E = c' * E.rrDet (s.erase i)) :
    b.discrepancy s q c ps (D + unary i x) =
      b.discrepancy s q c ps D := by
  obtain ⟨p,p',rfl⟩ := cuts_sub x
  let E : T := D + unary i p.val
  have comp (u : Cut P) :
      b.discrepancy s q c ps (E - unary i u.val) = b.discrepancy s q c ps E := by
    have he := ih E (h.plus hD hi _) (by simp [E]) (h.root hi u)
    rw [K.toKit.signed_cons, coe_unaryCut] at he
    unfold discrepancy
    rw [rrDet_change (E := E) hi (fun j _ hj => by simp [hj]) (by simp)]
    simp
    linarith only [he]
  rw [unary_sub, ← add_sub_assoc, comp p', ← comp p]
  simp [E]

end Good

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
