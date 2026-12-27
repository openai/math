module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc

/-!
# Forest degree tests with quiet spectators

Consider the leg twist version of the forest test for a slot. A directed
forest allows a move gaining as much as needed on each selected vertex,
to win an upper bound by counting these vertices. Count additionally
any quiet spectators, for which the moves can be made harmless and the
width already covers the margin at every corner.
Likewise for a lower bound in case of negative width covering margin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open CategoryTheory P2 SharedCat
open scoped List

-- Keep a uniform suite of structural hypotheses throughout these generic lemmas.

variable {I P S L C : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

/-- Axis outside the live support of the cuts. -/
def Away (ps : List (Cut (LegTwist I P S L))) (i : I) : Prop :=
  ∀ p ∈ ps, i ∉ p.val.live 0

variable {ps qs : List (Cut (LegTwist I P S L))} {i : I}

namespace Away

lemma nil {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {i : I}
    : Away ([] : List (Cut (LegTwist I P S L))) i := by simp [Away]

@[simp] lemma cons {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {ps : List (Cut (LegTwist I P S L))} {i : I}
    {p : Cut (LegTwist I P S L)} :
    Away (p :: ps) i ↔ i ∉ p.val.live 0 ∧ Away ps i := by
  simp [Away]

lemma subset {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {ps qs : List (Cut (LegTwist I P S L))} {i : I}
    (h : Away ps i) (hq : qs ⊆ ps) : Away qs i := fun _ hm => h _ (hq hm)

lemma pin (h : Away ps i) {j : I} (hn : i ≠ j) (p : Cut P) :
    Away (pinCut j p :: ps) i :=
  cons.mpr ⟨fun m => hn (live_unary _ _ m), h⟩

lemma legCut (h : Away ps i) {j : I} (hn : i ≠ j) (l : Cut L) :
    Away (legCut j l :: ps) i :=
  cons.mpr ⟨fun m => hn (live_oneLeg _ _ m), h⟩

lemma edge (h : Away ps i) {j k : I} (hj : i ≠ j) (hk : i ≠ k) (s : Cut S) :
    Away (edgeCut j k s :: ps) i :=
  cons.mpr ⟨fun m => Or.elim (live_pair _ _ _ m) hj hk, h⟩

lemma sum (h : Away ps i) : i ∉ ps.sum.val.live 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    obtain ⟨hp,h⟩ := cons.mp h
    exact fun m => Or.elim (live_add _ _ _ m) hp (ih h)

lemma corners (h : Away ps i) (d : LegTwist I P S L) :
    Corners ps d fun x =>
      x.twist.pole i = d.twist.pole i ∧
      (∀ j, x.twist.seam i j = d.twist.seam i j) ∧ x.leg i = d.leg i ∧
      x.twist.width i = d.twist.width i := by
  intro qs hq
  obtain ⟨p,s,l⟩ := (notMem_live ..).mp (h.subset hq.subset).sum
  refine ⟨?_, ?_, ?_, Twist.width_congr ?_ ?_⟩ <;> simp [p,s,l]

lemma not_edge {I P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    {ps : List (Cut (LegTwist I P S L))} {i : I}
    (h : Away ps i) (h0 : 0 ∉ ps) {j : I} {E : Cut S → Prop} (hn : j ≠ i)
    {p : Cut (LegTwist I P S L)} (hp : p ∈ ps) : ¬ Edge E j i p := by
  intro he
  cases he with
  | seam s _ =>
    have hs := ((notMem_live ..).mp (h _ hp)).2.1 j
    have hs' : s.val = 0 := by simpa [hn] using congrArg rev hs
    have hp0 : edgeCut (P := P) (L := L) j i s = 0 := Subtype.ext (by simp [hs'])
    exact h0 (hp0 ▸ hp)

end Away

/-- Arbitrary gain on active axes; nonnegative gain also on all
axes away from cuts. In slots with a zero cut this is vacuous. -/
lemma Flex.gain_away [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    [Apart S] [Nulls S] [SeamSite S] [Category* C] [Abelian C]
    {R : ChDiagram (LegTwist I P S L) C} {leg : Bool} {E : Cut S → Prop}
    {lo hi : (I → L) → I → W} {vs : List I}
    (h : Flex R leg E lo hi) (f : Rooted leg E ps vs) (b : I → W) :
    ∃ δ, Move rectangle R ps δ ∧ (∀ i ∈ vs, b i ≤ δ i) ∧
      ∀ i, Away ps i → 0 ≤ δ i := by
  classical
  by_cases h0 : 0 ∈ ps
  · have ht : SlotAcyclic R ps := SlotAcyclic.zero.subperm (List.singleton_subperm_iff.mpr h0)
    choose δ hδ hδ' using fun i => exists_ge_ge (b i) 0
    exact ⟨δ, {
      lower' hp _ _ _ :=
        (CochainComplex.isGE_iff _ _).mpr fun _ _ => ht.subperm hp _ _
      upper' hp _ _ _ :=
        (CochainComplex.isLE_iff _ _).mpr fun _ _ => ht.subperm hp _ _
    }, fun i _ => hδ i, fun i _ => hδ' i⟩
  obtain ⟨rank,f⟩ := f
  obtain ⟨δ,m,g,g'⟩ := h.allows.gain vs.toFinset
    (fun i hi => f.arrow (List.mem_toFinset.mp hi)) b {i | Away ps i}
    (fun _ _ _ hj _ hp lt => Away.not_edge hj h0 (ne_of_apply_ne rank lt.ne') hp)
  exact ⟨δ,m,by simpa using g,g'⟩

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [Apart S] [Nulls S] [SeamSite S]

variable [Category* C] [Abelian C]
variable {R : ChDiagram (LegTwist I P S L) C}
variable {leg : Bool} {E : Cut S → Prop} {lo hi : (I → L) → I → W}
variable {vs : List I} {U : Set I}

open Filter

private lemma corner_fits (d : LegTwist I P S L) (ps : List (Cut (LegTwist I P S L)))
    (σ : W → W) (hi : (I → L) → I → W) :
    ∃ b : I → W, Corners ps d (fun x =>
      x.twist.seam.Fits .univ ((σ ∘ x.twist.width) + b - hi x.leg)) := by
  have : IsDirectedOrder (I → W) := ⟨fun f g => by
    choose h fh gh using fun i => exists_ge_ge (f i) (g i)
    exact ⟨h,fh,gh⟩⟩
  apply Eventually.exists (f := atTop)
  apply Corners.eventually
  intro qs _
  set x := d - _
  obtain ⟨b,hb⟩ := x.twist.seam.exists_fits
  filter_upwards [eventually_ge_atTop (b + hi x.leg - σ ∘ x.twist.width)] with b' hb'
  exact hb.mono fun i _ => le_sub_iff_add_le.mpr (sub_le_iff_le_add'.mp (hb' i))

private lemma Flex.move_away (h : Flex R leg E lo hi) (f : Rooted leg E ps vs)
    (d : LegTwist I P S L) (ha : ∀ i ∈ U, i ∉ vs → Away ps i)
    (hs : ∀ i ∈ U, i ∉ vs → ∀ j ∈ U, d.twist.seam i j = 0)
    (σ : W → W) (fee : (I → L) → I → W)
    (hw : ∀ i ∈ U, i ∉ vs → ∀ l : I → L, l i = d.leg i → fee l i ≤ σ (d.twist.width i)) :
    ∃ δ, Move rectangle R ps δ ∧ Corners ps d (fun x =>
      x.twist.seam.Fits U ((σ ∘ x.twist.width) + δ - fee x.leg)) := by
  obtain ⟨b,hb⟩ := corner_fits d ps σ fee
  obtain ⟨δ,m,g,g'⟩ := h.gain_away f b
  refine ⟨δ,m,?_⟩
  intro qs hq
  set x := d - _
  let V := {i ∈ U | i ∈ vs}
  have good (i : I) (m : i ∈ U \ V) : (∀ j ∈ U, x.twist.seam i j = 0) ∧
      fee x.leg i ≤ σ (x.twist.width i) + δ i := by
    have u := m.1
    have n : i ∉ vs := fun t => m.2 ⟨u,t⟩
    have qi := ha i u n
    obtain ⟨-,s,l,w⟩ := qi.corners d qs hq
    exact ⟨fun j hj => (s j).trans (hs i u n j hj),
      (hw i u n _ l).trans ((congrArg σ w).ge.trans (le_add_of_nonneg_right (g' i qi)))⟩
  refine SeamTuple.Fits.enlarge_of_zero (U := V) ?_ (fun _ m => m.1) ?_
    (fun i hi => sub_nonneg.mpr (good i hi).2)
  · refine ((hb qs hq).subset (Set.subset_univ V)).mono ?_
    exact fun _ hv => sub_le_sub_right (add_le_add_right (g _ hv.2) _) _
  · intro i hi j hj
    rw [← x.twist.seam.symm j i,(good j hj).1 i hi,map_zero]

/-- Count also axes away from cuts. On every such axis
* to all other counted axes the seam is zero,
* the width covers the margin at any corner.

For the latter we assume it even for arbitrary leg twists off that
axis. In application the margin there depends only on legs there. -/
lemma Flex.upper_away (h : Flex R leg E lo hi) (f : Rooted leg E ps vs)
    (d : LegTwist I P S L) (ha : ∀ i ∈ U, i ∉ vs → Away ps i)
    (hs : ∀ i ∈ U, i ∉ vs → ∀ j ∈ U, d.twist.seam i j = 0)
    (hw : ∀ i ∈ U, i ∉ vs → ∀ l : I → L, l i = d.leg i → hi l i ≤ d.twist.width i) :
    ((KSlot R ps).obj d).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  obtain ⟨δ,m,c⟩ := h.move_away f d ha hs id hi hw
  exact h.upper_move m c

/-- Similarly for lower bounds, using minus the width on the
axes away from cuts. -/
lemma Flex.lower_away (h : Flex R leg E lo hi) (f : Rooted leg E ps vs)
    (d : LegTwist I P S L) (ha : ∀ i ∈ U, i ∉ vs → Away ps i)
    (hs : ∀ i ∈ U, i ∉ vs → ∀ j ∈ U, d.twist.seam i j = 0)
    (hw : ∀ i ∈ U, i ∉ vs → ∀ l : I → L, l i = d.leg i → lo l i ≤ -d.twist.width i) :
    ((KSlot R ps).obj d).IsGE (U.ncard - (ps.length : ℤ)) := by
  obtain ⟨δ,m,c⟩ := h.move_away f d ha hs (fun z => -z) lo hw
  exact h.lower_move m (c.mono fun _ t => by rw [sub_eq_add_neg δ,add_comm δ]; exact t)

/-- Single additional axis for the lower forest test. -/
lemma Flex.positive_away (h : Flex R leg E lo hi) (f : Rooted leg E ps vs)
    (d : LegTwist I P S L) (hne : i ∉ vs) (ha : Away ps i)
    (hs : ∀ j ∈ vs, d.twist.seam i j = 0)
    (hw : ∀ l : I → L, l i = d.leg i → lo l i ≤ -d.twist.width i) :
    ((KSlot R ps).obj d).IsGE 1 := by
  classical
  let U : Set I := (i :: vs).toFinset
  have only {j} (m : j ∈ U) (n : j ∉ vs) : j = i := by simpa [U,n] using m
  have deg : (U.ncard : ℤ) - ps.length = 1 := by
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (.cons hne f.nodup),List.length_cons,f.length]
    simp
  rw [←deg]
  refine h.lower_away f d (fun _ m n => only m n ▸ ha) ?_ (fun _ m n => only m n ▸ hw)
  intro j m n k mk
  rw [only m n]
  by_cases t : k ∈ vs
  · exact hs k t
  simp [only mk t]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
