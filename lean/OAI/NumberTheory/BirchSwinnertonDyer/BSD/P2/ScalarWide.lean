module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarLocal

/-!
# Wide layout

In a varying wide twist we require control also for the switches used
to witness allowances. We express this with a finite palette as in
`LocalFam`, which handles the case of varying axis names.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {A P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [Apart S] [Nulls S]
variable [AddCommGroup P] [PartialOrder P]

namespace Twist

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

/-- Allowance witnessed inside a palette of permitted switches'
constituents. -/
def Ticket (p : Set S) (s : S) (a b : W) : Prop :=
  ∃ t : SwitchPair S, t.Fits s ∧ mass t.total = a ∧ mass (rev t.total) = b ∧
    ∀ i, t.plus i ∈ p ∧ t.minus i ∈ p

variable {p p' : Set S} {s : S} {a b : W}

lemma Ticket.allowance : Ticket p s a b → Allowance s a b :=
  fun ⟨t, h, l, r, _⟩ => ⟨t, h, l, r⟩

lemma Ticket.mono (h : Ticket p s a b) (hp : p ⊆ p') : Ticket p' s a b := by
  obtain ⟨t, h, l, r, hm⟩ := h
  exact ⟨t, h, l, r, fun i => ⟨hp (hm i).1, hp (hm i).2⟩⟩

lemma Ticket.null (hp : 0 ∈ p) (hs : s ∈ nulls S) : Ticket p s 0 (0 : W) := by
  let t : SwitchPair S := ⟨fun _ => 0, fun _ => 0⟩
  have h (i) : t.part i = 0 := add_zero _
  have hz : t.total = 0 := by simp [SwitchPair.total, h]
  refine ⟨t, ?_, by simp [hz], by simp [hz], fun _ => ⟨hp, hp⟩⟩
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => ?_, fun _ => ?_, ?_⟩
  · exact (nulls S).sub_mem (nulls S).zero_mem hs
  · exact (nulls S).add_mem (nulls S).zero_mem hs
  · rw [h]
    exact Apart.zero_left _

/-- Costs everywhere nonnegative and fitting, with tickets required
only on nonzero seams. -/
structure PaidBy (D : Twist A P S) (p : Set S) (c : A → A → W) : Prop where
  applies : ∀ i j, D.seam i j ≠ 0 → Ticket p (D.seam i j) (c i j) (c j i)
  nonneg : ∀ i j, 0 ≤ c i j
  finite : ∀ i, (Function.support (c i)).Finite
  fits : ∀ i, ∑ᶠ j, c i j ≤ D.width i

def Paid (D : Twist A P S) (p : Set S) : Prop := ∃ c, D.PaidBy p c

variable {D E : Twist A P S} {c : A → A → W}

lemma PaidBy.mono (h : D.PaidBy p c) (hp : p ⊆ p') : D.PaidBy p' c :=
  { h with applies := fun i j e => (h.applies i j e).mono hp }

lemma Paid.mono (h : D.Paid p) (hp : p ⊆ p') : D.Paid p' :=
  h.imp fun _ h' => h'.mono hp

lemma Paid.extract [IsOrderedAddMonoid W] (h : D.Paid p) (hp : 0 ∈ p) :
    ∃ c, D.PaidBy p c ∧ ∀ i j, Ticket p (D.seam i j) (c i j) (c j i) := by
  classical
  obtain ⟨c, h⟩ := h
  let d (i j) := if D.seam i j = 0 then 0 else c i j
  have flip (i j) (e : D.seam i j = 0) : D.seam j i = 0 := by
    rw [← D.seam.symm i j, e, map_zero]
  have hd (i j) : Ticket p (D.seam i j) (d i j) (d j i) := by
    by_cases e : D.seam i j = 0
    · simpa [d, e, flip i j e] using (Ticket.null hp (nulls S).zero_mem (W := W))
    · simpa [d, e, mt (flip j i) e] using h.applies i j e
  have hs (i) : Function.support (d i) ⊆ Function.support (c i) := by
    intro j hj
    exact fun h' => hj (by simp [d, h'])
  refine ⟨d, ⟨fun i j _ => hd i j, ?_, fun i => (h.finite i).subset (hs i), ?_⟩, hd⟩
  · intro i j
    exact ite_nonneg le_rfl (h.nonneg i j)
  · intro i
    apply le_trans _ (h.fits i)
    have hh : Function.support (c i) ⊆ ((h.finite i).toFinset : Set A) :=
      (h.finite i).coe_toFinset.ge
    rw [finsum_eq_sum_of_support_subset _ ((hs i).trans hh),
        finsum_eq_sum_of_support_subset _ hh]
    apply Finset.sum_le_sum
    intro j _
    unfold d
    split
    · exact h.nonneg i j
    · exact le_rfl

lemma Paid.wide [IsOrderedAddMonoid W] (h : D.Paid p) : D.Wide := by
  obtain ⟨c, hc, ht⟩ := (h.mono (Set.subset_univ _)).extract (Set.mem_univ _)
  exact ⟨c, ⟨fun i _ j _ => (ht i j).allowance,
    fun i _ => by simpa using hc.finite i⟩, fun i _ => by simpa using hc.fits i⟩

lemma Wide.paid [IsOrderedAddMonoid S] (h : D.Wide) : D.Paid Set.univ := by
  obtain ⟨c, hc, hf⟩ := h
  have ht i j := hc.applies i (Set.mem_univ _) j (Set.mem_univ _)
  refine ⟨c, ⟨?_, ?_, fun i => by simpa using hc.finite i (Set.mem_univ _),
    fun i => by simpa using hf i (Set.mem_univ _)⟩⟩
  · intro i j _
    obtain ⟨t, h, l, r⟩ := ht i j
    exact ⟨t, h, l, r, fun _ => ⟨trivial, trivial⟩⟩
  · intro i j
    obtain ⟨t, h, l, _⟩ := ht i j
    have hh b := add_nonneg (h.plus_nonneg b) (h.minus_nonneg b)
    rw [← l, ← map_zero (mass (P := S))]
    exact mass.monotone' (add_nonneg (hh false) (hh true))

variable {r : P}

lemma Wide.paid_finite [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]
    (h : D.Wide) (hd : (D.live r).Finite) : ∃ p, p.Finite ∧ D.Paid p := by
  obtain ⟨c, hc, ht⟩ := h.paid.extract (Set.mem_univ _)
  unfold Ticket at ht
  choose t h l r' _ using ht
  let s : Set ((A × A) × Bool) := (D.live r ×ˢ D.live r) ×ˢ Set.univ
  have hs : s.Finite := (hd.prod hd).prod (Set.finite_univ)
  refine ⟨_, (hs.image (fun x => (t x.1.1 x.1.2).plus x.2)).union
    (hs.image (fun x => (t x.1.1 x.1.2).minus x.2)), c, { hc with applies := ?_ }⟩
  intro i j hij
  have hi : i ∈ D.live r := by
    by_contra h'
    exact hij (seam_of_notMem_live h' j)
  have hj : j ∈ D.live r := by
    by_contra h'
    exact hij (seam_of_notMem_live' h' i)
  refine ⟨_, h i j, l i j, r' i j, fun b => ?_⟩
  have hb : ((i,j),b) ∈ s := ⟨⟨hi,hj⟩, trivial⟩
  exact ⟨Or.inl ⟨_, hb, rfl⟩, Or.inr ⟨_, hb, rfl⟩⟩

lemma Paid.null (h : D.Null) (hw : ∀ i, 0 ≤ D.width i) : D.Paid {0} := by
  exact ⟨fun _ _ => 0, ⟨fun i j _ => Ticket.null (Set.mem_singleton _) (h i j),
    fun _ _ => le_rfl, fun _ => by simp, fun i => by simpa using hw i⟩⟩

lemma Paid.boxplus (h : D.Paid p) (k : E.Paid p) (hd : Disjoint (D.live r) (E.live r)) :
    (D.boxplus r E).Paid p := by
  classical
  obtain ⟨c, h⟩ := h
  obtain ⟨d, k⟩ := k
  have ha (i) (hi : i ∈ D.live r) := Set.disjoint_left.mp hd hi
  refine ⟨fun i => if i ∈ D.live r then c i else d i, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j
    split
    · next hi =>
        rw [boxplus_seam_of_notMem_right (ha i hi)]
        intro e
        split
        · exact h.applies i j e
        · next hj => exact (e (seam_of_notMem_live' hj i)).elim
    · next hi =>
        rw [boxplus_seam_of_notMem_left hi]
        intro e
        split
        · next hj => exact (e (seam_of_notMem_live' (ha j hj) i)).elim
        · exact k.applies i j e
  · intro i j; split
    · exact h.nonneg i j
    · exact k.nonneg i j
  · intro i; split
    · exact h.finite i
    · exact k.finite i
  · intro i
    by_cases hi : i ∈ D.live r
    · simpa [hi, boxplus_width_of_notMem_right (ha i hi)] using h.fits i
    · simpa [hi, boxplus_width_of_notMem_left hi] using k.fits i

lemma Wide.boxplus [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]
    (h : D.Wide) (k : E.Wide) (hd : Disjoint (D.live r) (E.live r)) :
    (D.boxplus r E).Wide :=
  (h.paid.boxplus k.paid hd).wide

end Twist

variable {ι κ : Type} {u : ι → ℝ}
variable [Mass P ℝ] [Mass S ℝ] [Controls P] [Controls S]

structure WideFam (r : P) (u : ι → ℝ) (D : ι → Twist A P S) : Prop extends LocalFam r u D where
  paid : ∃ p, Palette u p ∧ ∀ i, (D i).Paid (p i)

variable {r : P} {D E : ι → Twist A P S}

lemma WideFam.wide (h : WideFam r u D) (i : ι) : (D i).Wide := by
  obtain ⟨_, _, h⟩ := h.paid
  exact (h i).wide

lemma WideFam.boxplus (h : WideFam r u D) (k : WideFam r u E)
    (hd : ∀ i, Disjoint ((D i).live r) ((E i).live r)) :
    WideFam r u (fun i => (D i).boxplus r (E i)) := by
  obtain ⟨p, hp, hD⟩ := h.paid
  obtain ⟨q, hq, hE⟩ := k.paid
  exact ⟨h.toLocalFam.boxplus k.toLocalFam hd, _, hp.union hq,
    fun i => ((hD i).mono Set.subset_union_left).boxplus
      ((hE i).mono Set.subset_union_right) (hd i)⟩

lemma WideFam.reindex (h : WideFam r u D) (f : κ → ι) {v} (hf : Lin v (u ∘ f)) :
    WideFam r v (D ∘ f) := by
  obtain ⟨p, hp, hD⟩ := h.paid
  exact ⟨h.toLocalFam.reindex f hf, _, hp.reindex f hf, fun _ => hD _⟩

lemma LocalFam.wideFam_null (h : LocalFam r u D) (hw : ∀ i, (D i).Null ∧ ∀ a, 0 ≤ (D i).width a) :
    WideFam r u D :=
  ⟨h, _, Palette.const _ (Set.finite_singleton 0),
    fun i => Twist.Paid.null (hw i).1 (hw i).2⟩

variable (A S) in
def wideHard (r : P) : HardScope (Twist A P S) where
  Good D := (D.live r).Finite ∧ D.Wide
  Fam := WideFam r
  good h i := ⟨h.finite i, h.wide i⟩
  reindex h f hf := h.reindex f hf

open Filter

variable [IsOrderedAddMonoid S]

lemma WideFam.const (u : ι → ℝ) {d : Twist A P S} (hd : (d.live r).Finite) (hw : d.Wide) :
    WideFam r u (fun _ => d) := by
  obtain ⟨p, hp, h⟩ := hw.paid_finite hd
  exact ⟨LocalFam.const u hd, _, Palette.const _ hp, fun _ => h⟩

variable (A S) in
def WideLayout (hr : 0 ≤ mass r) : Layout A P S r where
  toScope := (wideHard A S r).relax
  base := ⟨by simp, (Twist.Paid.null (Twist.null_base r) (fun _ => by simpa using hr)).wide⟩
  finite h := h.1
  const _ _ h := Eventually.of_forall fun _ => WideFam.const _ h.1 h.2
  good_boxplus h k hd := ⟨(h.1.union k.1).subset (Twist.live_boxplus_subset ..), h.2.boxplus k.2 hd⟩
  fam_boxplus h k hd := (Eventually.and h k).mono fun _ p => WideFam.boxplus p.1 p.2 hd

lemma WideFam.soft {b : Budget ι} (h : WideFam r b.u D) (hr : 0 ≤ mass r) :
    (WideLayout A S hr).Fam b D :=
  (wideHard A S r).soft h

lemma wide_le_local (hr : 0 ≤ mass r) : WideLayout A S hr ≤ LocalLayout A S r :=
  ⟨fun _ h => h.1, fun h => Eventually.mono h fun _ k => k.toLocalFam⟩

lemma wideNull_le_wide (hr : 0 ≤ mass r) : WideNullLayout A S hr ≤ WideLayout A S hr :=
  ⟨fun _ h => ⟨h.1, (Twist.Paid.null h.2.1 h.2.2).wide⟩,
    fun h => Eventually.mono h.1 fun _ k => k.wideFam_null h.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
