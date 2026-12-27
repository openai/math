module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Normalization

/-!
# Forest recurrence and persistent agreement

The second type of deletion removes an axis at width zero along
with its unique possible partner. In the smaller state we freeze that
axis and shift degrees. Its normalization and the recurrence on the
determinant side both use Laplace at the leaf.

Finally we package persistent agreement from Marked states.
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
variable {b : SlotStat (Twist I P S)} {s t : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D : Twist I P S} {i j : I}
variable {ps : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

variable {K : b.Rig}

/-- Freeze the width of i and all incident seams. -/
def freeze (Ω : Set T) (D : T) (i : I) : Set T :=
  {E | E ∈ Ω ∧ E.width i = D.width i ∧ ∀ k, E.seam i k = D.seam i k}

lemma mem_freeze {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {Ω : Set (Twist I P S)} {D : Twist I P S}
    (hD : D ∈ Ω) (i) : D ∈ freeze Ω D i :=
  ⟨hD, rfl, fun _ => rfl⟩

lemma freeze_add {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {Ω : Set (Twist I P S)} {D : Twist I P S} {i : I}
    {E X : Twist I P S} (he : E ∈ freeze Ω D i) (hx : i ∉ X.support)
    (hm : E + X ∈ Ω) : E + X ∈ freeze Ω D i :=
  ⟨hm,by simp [width_eq_zero hx, he.2.1],
    fun k => by simp [seam_eq_zero_left _ hx, he.2.2 k]⟩

lemma Stable.frozen (h : Stable Ω s) (hi : i ∉ s) :
    Stable (freeze Ω D i) s where
  add he hx := freeze_add he (fun hx' => hi (hx hx')) (h.add he.1 hx)

private lemma null_swap {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] {D : Twist I P S}
    {i j : I}
    (hz : D.seam i j ∈ nulls S) : D.seam j i ∈ nulls S := by
  simpa using SeamSite.rev_mem_nulls hz

private lemma big_insert (hi : i ∉ t) (hb : D.BigOn t 0)
    (hw : D.width i = 0) (hz : ∀ k ∈ t, D.seam i k ∈ nulls S) :
    D.BigOn (insert i t : Finset I) 0 := by
  have hx : D.BigOn {i} 0 := by simp [hw]
  rw [coe_insert, ← Set.singleton_union]
  exact hx.fits.union hb (by simpa) (by
    rintro _ (rfl : _ = i) k hk
    exact ⟨hz k hk,null_swap (hz k hk)⟩)

structure Leaf (s : Finset I) (D : T) (i j : I) : Prop where
  first : i ∈ s
  second : j ∈ s
  ne : i ≠ j
  edge (k : I) : k ∈ s → k ≠ j → D.seam i k ∈ nulls S
  zero : D.width i = 0

namespace Leaf

lemma frozen {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] {s : Finset I}
    {Ω : Set (Twist I P S)} {D : Twist I P S} {i j : I} (hl : Leaf s D i j)
    {E : Twist I P S} (he : E ∈ freeze Ω D i) : Leaf s E i j where
  first := hl.first
  second := hl.second
  ne := hl.ne
  edge k hk hkj := by rw [he.2.2 k]; exact hl.edge k hk hkj
  zero := he.2.1.trans hl.zero

lemma det {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] {s : Finset I}
    {D : Twist I P S} {i j : I} (hl : Leaf s D i j)
    : D.rrDet s = -(rrEnergy (D.seam i j) * D.rrDet ((s.erase i).erase j)) := by
  rw [rrDet_leaf hl.first hl.second hl.ne hl.edge, hl.zero, zero_mul,zero_sub]

variable (hl : Leaf s D i j)
include hl

lemma star (hn : D.seam.NullOn ((s.erase i).erase j)) : D.seam.StarOn s j := by
  rw [SeamTuple.starOn_iff]
  intro x hx hxj y hy hyj
  by_cases hxi : x = i
  · rw [hxi]; exact hl.edge y hy hyj
  by_cases hyi : y = i
  · rw [hyi]; exact null_swap (hl.edge x hx hxj)
  exact hn x (by simp [hxj,hxi,hx]) y (by simp [hyj,hyi,hy])

end Leaf

lemma Frozen.extend {u} (h : Frozen Ω s u) (hl : Leaf s D i j) :
    Frozen (freeze Ω D i) ((s.erase i).erase j) (insert i u) where
  disjoint := disjoint_insert_right.mpr ⟨by simp,
    h.disjoint.mono_left ((erase_subset ..).trans (erase_subset ..))⟩
  plus he t ht hw := by
    obtain ⟨ht,hj⟩ := subset_erase.mp ht
    obtain ⟨ht,hi⟩ := subset_erase.mp ht
    have hf := hl.frozen he
    rw [union_insert,← insert_union]
    exact h.plus he.1 (insert_subset hl.first ht) (big_insert hi hw hf.zero
      (fun a ha => hf.edge a (ht ha) (ne_of_mem_of_not_mem ha hj)))
  minus he t ht hw := by
    obtain ⟨ht,hj⟩ := subset_erase.mp ht
    obtain ⟨ht,hi⟩ := subset_erase.mp ht
    have hf := hl.frozen he
    rw [union_insert,← insert_union]
    apply h.minus he.1 (insert_subset hl.first ht) (big_insert hi hw (by simp [hf.zero]) ?_)
    intro a ha
    simpa using hf.edge a (ht ha) (ne_of_mem_of_not_mem ha hj)

lemma Box.erase_pair (h : Box K Ω s ps q) (hl : Leaf s D i j) :
    Box K (freeze Ω D i) ((s.erase i).erase j) ps (q+1) where
  toStable := (h.subset ((erase_subset ..).trans (erase_subset ..))).frozen (by simp)
  inventory := by
    obtain ⟨u,v,hf,hr,hd,hq,hc⟩ := h.inventory
    refine ⟨_, _, hf.extend hl,hr,hd.mono_left ?_, ?_, ?_⟩
    · exact union_subset
        (((erase_subset ..).trans (erase_subset ..)).trans subset_union_left)
        (insert_subset (mem_union_left u hl.first) subset_union_right)
    · rw [card_insert_of_notMem (disjoint_left.mp hf.disjoint hl.first)]
      omega
    · have := card_erase_add_one hl.first
      have := card_erase_add_one (mem_erase.mpr ⟨hl.ne.symm,hl.second⟩)
      omega

namespace Good

/-- Paired deletion. Once active seams in the new (smaller) problem
are zero, in the old problem all active nonnull seams are incident to
the partner j. This supplies normalization via star. -/
lemma prune (h : Good K Ω s ps q c) (hl : Leaf s D i j) :
    Good K (freeze Ω D i) ((s.erase i).erase j) ps (q+1)
      (c * rrEnergy (D.seam i j)) where
  toBox := h.erase_pair hl
  nonneg := mul_nonneg h.nonneg (RREnergy.nonneg _)
  normalized he hu := by
    have hf := hl.frozen he
    rw [signed_succ, h.rr_star he.1 hl.second (hf.star hu.null), hf.det,
      hu.det,he.2.2 j]
    ring

private lemma of_step (hl : Leaf s D i j)
    (he : b.signed (q+1) ps D =
      c * rrEnergy (D.seam i j) * D.rrDet ((s.erase i).erase j)) :
    b.signed q ps D = c * D.rrDet s := by
  rw [hl.det,mul_neg,← mul_assoc,← he,signed_succ,neg_neg]

private lemma graph_eq {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] {D : Twist I P S}
    {E : Twist I P S} (he : D.seam = E.seam) : D.graph = E.graph := by
  ext; simp [he]

lemma rr_acyclic (h : Good K Ω s ps q c) (hD : D ∈ Ω)
    (ha : (D.graph.induce s).IsAcyclic) :
    b.signed q ps D = c * D.rrDet s := by
  induction s using Finset.strongInductionOn generalizing ps q c Ω D with
  | _ s ih =>
    by_cases hn : D.seam.NullOn s
    · exact h.rr_null hD hn
    obtain ⟨i,hi,j,hj,hij,he⟩ := exists_leaf ha hn
    let x := K.pin 0 (-D.width i)
    let E := D + unary i x
    have hE : E ∈ Ω := h.plus hD hi _
    have hse : E.seam = D.seam := by simp [E]
    have hl : Leaf s E i j :=
      ⟨hi,hj,hij.ne,by rwa [hse], by simp [E,x]⟩
    have ha' := isAcyclic_induce_mono ha (show (s.erase i : Set I) ⊆ s from erase_subset ..)
    apply disc_zero.mp
    rw [← h.disc_unary hD hi x]
    · apply disc_zero.mpr
      apply of_step hl
      have hsub : ((s.erase i).erase j) ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hi)
      exact ih _ hsub (h.prune hl) (mem_freeze hE _) (by
        rw [graph_eq hse]
        exact isAcyclic_induce_mono ha' (erase_subset ..))
    · intro E' hm heq ps' c' h'
      exact ih _ (erase_ssubset hi) h' hm (by rwa [graph_eq heq])

/-- RR for any good state in the peeling situation
(including all forests). -/
theorem rr (h : Good K Ω s ps q c) (hD : D ∈ Ω) (hp : D.Peels s) :
    b.signed q ps D = c * D.rrDet s := by
  induction hp generalizing Ω q c with
  | acyclic ha => exact h.rr_acyclic hD ha
  | @leaf s i j hi hj hne hw he _ ih =>
    have hl : Leaf s D i j := ⟨hi,hj,hne,he,hw⟩
    exact of_step hl (ih (h.prune hl) (mem_freeze hD _))

end Good

lemma Marked.good (h : Marked K s ps c) : Good K Set.univ s ps 0 c :=
  ⟨h.roster.box, h.toNormal⟩

lemma Marked.closed (K : b.Rig) : b.Closed (Marked K) where
  rr h := {
    isLES := K.toIsLES
    nonneg := h.nonneg
    lower ht hw _ hk := h.good.full.lower ht trivial hw (by simpa)
    upper ht hw _ hk := h.good.full.upper ht trivial hw (by simpa)
    rr hp := by simpa using h.good.rr trivial hp
    balanced hb _ hA := h.roster.balanced hb hA
  }
  perm h _ hp := h.perm hp
  root h i hi p A he := by
    have hA : A = unaryCut i p := Subtype.ext he
    subst A
    exact h.root hi p
  leaf h i hi j hj r hr A he := by
    have hA : A = seamCut i j r := Subtype.ext he
    subst A
    exact h.leaf hi hj r (K.edge_key (ne_of_mem_of_not_mem hi hj) hr)

/-- Persistent RR. -/
theorem Marked.agrees (h : Marked K s ps c) : b.Agrees s ps c :=
  (Marked.closed K).agrees h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
