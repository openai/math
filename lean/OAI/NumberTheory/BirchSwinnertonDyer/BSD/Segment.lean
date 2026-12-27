module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CapsuleFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart

/-!
# Exact sequences and regularity on intervals
-/

/-!
## Stripe sequences on intervals

Package the two basic geometries behind restriction exact sequences.
For a shortening at one leaf we have three intervals: whole, lower
part and upper part. On pages the order in the sequence will be
upper → whole → lower, the first map multiplying by the lower cut.
For adding a leaf the sequence starts not with an interval, but an
unrestricted slot with reduced twist.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Folio
open SharedCat QSlot

variable {I T C : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {x y z : Folio T}

/-- `Stripe` sequence on folios. -/
structure BandEdge (x y z : Folio T) : Prop where
  degree : y.d = z.d
  stripe : Stripe x.d y.d x.ps y.ps z.ps

lemma le_of_stamp (h : Stamp x.d x.ps y.d y.ps) : x ≤ y := by
  refine ⟨h.le, fun p hp => ?_⟩
  obtain ⟨q,hq,g⟩ := h.covers _ hp
  refine ⟨_,hq,?_⟩
  rwa [le_sub_iff_add_le',← add_sub_assoc,sub_le_iff_le_add',← le_sub_iff_add_le,
    add_sub_assoc]

lemma stripe_fwd (s : Stamp x.d x.ps y.d y.ps) (X : Sh I T C) :
    (sends X (le_of_stamp s)).fwd = s.step.hom :=
  (sends X (le_of_stamp s)).fwd_eq _ (s.step.π_hom.trans ((π X y.ps).naturality _).symm)

namespace BandEdge
variable (h : BandEdge x y z)
include h
lemma left : x ≤ y := le_of_stamp h.stripe.fst

lemma right : y ≤ z := by
  apply le_of_stamp
  rw [← h.degree]; exact h.stripe.snd

lemma ses (X : Sh I T C) (reg : Regular X z.ps) :
    IsSES (sends X h.left).fwd (sends X h.right).fwd := by
  obtain ⟨ps,d⟩ := z
  obtain rfl : y.d = d := h.degree
  rw [stripe_fwd h.stripe.fst, stripe_fwd (y := ⟨ps,y.d⟩) h.stripe.snd]
  exact h.stripe.ses reg

end BandEdge

/-- Subtract a twist. -/
@[instance_reducible] def minus (x : Folio T) (d : T) : Folio T :=
  ⟨x.ps,x.d - d⟩

private lemma stripe_sub {dx dy : T} {ps qs rs} (d) (s : Stripe dx dy ps qs rs) :
    Stripe (dx - d) (dy - d) ps qs rs := by
  induction s with
  | cut e => exact .cut (by rw [← e]; abel)
  | tail e f => exact .tail (by rw [← e]; abel) f
  | perm _ a b c ih => exact ih.perm a b c

lemma BandEdge.minus (h : BandEdge x y z) (d) :
    BandEdge (x.minus d) (y.minus d) (z.minus d) :=
  ⟨congrArg (· - d) h.degree, stripe_sub _ h.stripe⟩

end BSD.P2.Folio

namespace BSD.P3.Raw.Cabin

open SharedCat P2 P4 Stars

variable {C : Context} {b : Cabin C} {D : Sheet C}
  {i : ℝ} {a l : Spokes} {w : Offsets}

/-- New offset on taking the upper interval after a snip. -/
def after (w : Offsets) (i : ℝ) (l : Spokes) : Offsets :=
  Function.update w i (l.spoke i)

@[simp] lemma after_self (w i l) : after w i l i = l.spoke i := by
  simp [after]

lemma after_away (w) {j} (ne : j ≠ i) (l) : after w i l j = w j := by
  simp [after,ne]

lemma Snip.afterOK (e : Snip i a l) (h : b.PairOK D a w) (hl : b.Covers D l) :
    b.PairOK D a (after w i l) := by
  refine ⟨h.toCovers,fun j => ?_,fun j hj => ?_⟩
  · obtain rfl|n := eq_or_ne j i
    · rw [after_self]; exact hl.valid.lc _
    · rw [after_away _ n]; exact h.lc _
  obtain rfl|n := eq_or_ne j i
  · rw [after_self]; exact e.le
  rw [after_away _ n]; exact h.le _ hj

lemma seam_congr (b : Cabin C) (r : a.root = l.root) (s : a.spoke i = l.spoke i) :
    b.seam a i = b.seam l i :=
  Subtype.ext (by rw [seam_val,seam_val,s,r])

lemma seam_res_congr (b : Cabin C) (r : a.root = l.root) (s : a.spoke i = l.spoke i)
    {w'} (e : w i = w' i) :
    b.seam (residual a w) i = b.seam (residual l w') i := by
  refine seam_congr _ r ?_
  change (fun g => remainder (a.spoke i g) (w i g)) =
    (fun g => remainder (l.spoke i g) (w' i g))
  rw [s,e]

private lemma perm_core {s : Finset ℝ} (m : i ∉ s) (bs : blades a = insert i s)
    {c : ℝ → Cut b.T} (eq : ∀ j ∈ s, b.seam (residual a w) j = c j) :
    (b.seam (residual a w) i :: s.toList.map c).Perm (b.spokes (residual a w)) := by
  have p := (Finset.toList_insert m).symm.map (b.seam (residual a w))
  rw [List.map_cons,List.map_congr_left (fun j hj => eq j (Finset.mem_toList.mp hj)),
    ←bs] at p
  exact p

lemma Snip.lower_after_self (e : Snip i a l) (b : Cabin C) (w) :
    b.lower a (after w i l) i = b.seam l i := by
  rw [lower_val,after_self,e.root,seam_val]

lemma Snip.sumLow_after (e : Snip i a l) (b : Cabin C) (w) :
    b.sumLow a (after w i l) = b.sumLow a w + ((b.seam l i).val - b.lower a w i) := by
  rw [← sub_eq_iff_eq_add']
  unfold sumLow
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (mem_blades.mpr e.leaf)]
  · rw [e.lower_after_self]
  intro j _ n
  rw [lower_val,lower_val,after_away _ n,sub_self]

lemma Snip.tail (e : Snip i a l) (h : b.PairOK D a w) (hl : b.PairOK D l w) (o) :
    (b.pair D a (after w i l) o).BandEdge (b.pair D a w o) (b.pair D l w o) := by
  refine ⟨(e.narrow w).degree_eq .., ?_⟩
  have p := e.afterOK h hl.toCovers
  let s := (blades a).erase i
  let c := b.seam (residual a w)
  have m : i ∉ s := Finset.notMem_erase _ _
  have k : blades a = insert i s := (Finset.insert_erase (mem_blades.mpr e.leaf)).symm
  refine QSlot.Stripe.perm (.tail ?_ ?_)
    (perm_core (c := c) m k (fun j hj => b.seam_res_congr rfl rfl
      (after_away _ (Finset.mem_erase.mp hj).1 _)))
    (perm_core m k (fun _ _ => rfl))
    (perm_core m ((e.narrow w).blades_eq.symm.trans k) (fun j hj =>
      let ⟨n,hj⟩ := Finset.mem_erase.mp hj
      b.seam_res_congr e.root.symm (e.away j (mem_blades.mp hj) n) rfl))
  · rw [hl.residual_val e.leaf']
    simp only [pair,e.sumLow_after,lower_val,e.root]
    abel
  · apply Subtype.ext
    change (b.seam _ _).val + (b.seam _ _).val = _
    rw [p.residual_val e.leaf,hl.residual_val e.leaf',h.residual_val e.leaf,e.lower_after_self,
      lower_val,lower_val,e.root,sub_add_sub_cancel]

lemma Attach.cut {w'} (e : Attach i a w l w') (hl : b.PairOK D l w') (o) :
    ((b.pair D a w o).minus (b.seam l i)).BandEdge (b.pair D a w o) (b.pair D l w' o) := by
  refine ⟨e.degree_eq .., ?_⟩
  refine QSlot.Stripe.perm (.cut ?_) (.refl _) (.refl _)
    (perm_core e.notMem e.blades_eq (fun j hj =>
      b.seam_res_congr e.root.symm (e.spoke j (mem_blades.mp hj)) (e.off j (mem_blades.mp hj))))
  rw [hl.residual_val e.leaf,b.lower_eq_zero e.zero,sub_zero]
  exact sub_add_cancel ..

/-! ## Induction on offsets -/

/-- Remove one offset. -/
def clearOff (w : Offsets) (i : ℝ) : Offsets :=
  Function.update w i 0

@[simp] lemma clearOff_self (w i) : clearOff w i i = 0 := by
  simp [clearOff]

lemma clearOff_away (w) {j} (ne : j ≠ i) : clearOff w i j = w j := by
  simp [clearOff,ne]

@[instance_reducible] def downOne (a : Spokes) (w : Offsets) (i : ℝ) : Spokes :=
  a.setWind i (w i)

lemma after_clear (a w i) : after (clearOff w i) i (downOne a w i) = w := by
  funext j
  obtain rfl | ne := eq_or_ne j i
  · simp [downOne]
  rw [after_away _ ne,clearOff_away _ ne]

namespace PairOK
variable (h : b.PairOK D a w)
include h

lemma down_snip (hi : a.Leaf i) : Snip i a (downOne a w i) :=
  .setWind hi (h.le i hi)

lemma clear_ok (i) : b.PairOK D a (clearOff w i) := by
  refine ⟨h.toCovers,fun j => ?_,fun j hj => ?_⟩
  · obtain rfl | ne := eq_or_ne j i
    · rw [clearOff_self]; exact .const _
    · rw [clearOff_away _ ne]; exact h.lc _
  obtain rfl | ne := eq_or_ne j i
  · rw [clearOff_self]; exact fun _ => Window.zero_le _
  rw [clearOff_away _ ne]
  exact h.le j hj

lemma down_ok (i) : b.PairOK D (downOne a w i) (clearOff w i) := by
  refine ⟨h.drop_covers i,(h.clear_ok i).lc,fun j hj => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · rw [clearOff_self]; exact fun _ => Window.zero_le _
  rw [downOne,setWind_spoke_ne _ ne]
  exact (h.clear_ok i).le j hj

lemma clear_edge (hi : a.Leaf i) (o) :
    (b.pair D a w o).BandEdge (b.pair D a (clearOff w i) o)
      (b.pair D (downOne a w i) (clearOff w i) o) := by
  simpa only [after_clear] using
    (h.down_snip hi).tail (h.clear_ok i) (h.down_ok i) o

/-- To prove a property of intervals, by induction we may
remove one offset, either keeping the cut ceiling as-is or lowering
it to the offset (whole and lower interval). -/
@[elab_as_elim]
lemma clear_induction
    {motive : (a : Spokes) → (w : Offsets) → b.PairOK D a w → Prop}
    (base : ∀ a w h, (∀ j, a.Leaf j → w j = 0) → motive a w h)
    (step : ∀ a w (h : b.PairOK D a w) (i), a.Leaf i →
      motive _ _ (h.clear_ok i) → motive _ _ (h.down_ok i) → motive _ _ h) :
    motive a w h := by
  suffices ∀ (s : Finset ℝ) (a : Spokes) (w : Offsets) (h : b.PairOK D a w),
      s ⊆ blades a → (∀ j, a.Leaf j → j ∉ s → w j = 0) → motive a w h from
    this _ a w h (by exact Finset.Subset.refl _) (fun _ hj n => (n (mem_blades.mpr hj)).elim)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact fun a w h _ hz => base _ _ _ (fun j hj => hz j hj (by simp))
  | @insert i s _ ih =>
    intro a w h sub hz
    obtain ⟨hi,sub⟩ := Finset.insert_subset_iff.mp sub
    have hz' (j) (hj : a.Leaf j) (n : j ∉ s) : clearOff w i j = 0 := by
      obtain rfl|ne := eq_or_ne j i
      · exact clearOff_self ..
      rw [clearOff_away _ ne]
      exact hz j hj (by simp [ne,n])
    exact step a w h i (mem_blades.mp hi) (ih _ _ _ sub hz') (ih _ _ _ sub hz')

end PairOK

lemma Safe.clear {f} (hf : Safe D f a w) (i) : Safe D f a (clearOff w i) := by
  refine hf.smaller rfl le_rfl (fun j hj => ?_)
  obtain rfl|ne := eq_or_ne j i
  · rw [clearOff_self]
    exact Set.insert_subset (Set.mem_insert ..) (by simp)
  rw [clearOff_away _ ne]

lemma Safe.down {f} (hf : Safe D f a w) (i) : Safe D f (downOne a w i) (clearOff w i) := by
  refine hf.smaller rfl (Finset.Subset.refl _) (fun j hj => ?_)
  obtain rfl|ne := eq_or_ne j i
  · rw [clearOff_self,downOne,setWind_spoke_self]
    exact Set.insert_subset (by simp) (by simp)
  rw [clearOff_away _ ne,downOne,setWind_spoke_ne _ ne]

lemma Narrow.pair_eq {v} (e : Narrow a w l v) (eq : ∀ i, a.Leaf i → l.spoke i = a.spoke i)
    (b : Cabin C) (D o) :
    b.pair D a w o = b.pair D l v o := by
  unfold pair
  refine congrArg₂ Folio.mk ?_ (e.degree_eq ..)
  change (blades a).toList.map _ = (blades l).toList.map _
  rw [← e.blades_eq]
  exact List.map_congr_left (fun i hi =>
    let k := mem_blades.mp (Finset.mem_toList.mp hi)
    b.seam_res_congr e.root (eq i k).symm (e.off i k).symm)

lemma pair_eq_upper (hz : ∀ i, a.Leaf i → w i = 0) (b : Cabin C) (D o) :
    b.pair D a w o = b.upper D a o := by
  have e : Narrow a w a 0 := ⟨rfl,rfl,fun _ _ => le_rfl,fun i hi => (hz i hi).symm⟩
  rw [e.pair_eq (fun _ _ => rfl),pair_zero]

/-- To compare intervals with the same offsets, inductively
we may take one step, along a snip. -/
lemma Narrow.path {v} (e : Narrow a w l v)
    (h : b.PairOK D a w) (hl : b.PairOK D l v) (o)
    (P : ∀ (x : Folio b.T), x ≤ b.pair D l v o → Prop)
    (base : P _ le_rfl)
    (step : ∀ a a' i (s : Snip i a a')
      (h : b.PairOK D a w) (h' : b.PairOK D a' w)
      (k : b.pair D a' w o ≤ b.pair D l v o),
      P _ k → P _ (((s.narrow w).pair_le h h' le_rfl).trans k)) :
    P _ (e.pair_le h hl le_rfl) := by
  suffices ∀ (u : Finset ℝ) (a) (h : b.PairOK D a w) (e : Narrow a w l v),
      u ⊆ blades a → (∀ i, a.Leaf i → i ∉ u → l.spoke i = a.spoke i) →
      P _ (e.pair_le h hl le_rfl) from
    this _ a h e (by exact Finset.Subset.refl _) (fun _ hj n => (n (mem_blades.mpr hj)).elim)
  intro u
  induction u using Finset.induction with
  | empty =>
    intro a h e _ eq
    have eq' := e.pair_eq (fun i hi => eq i hi (by simp)) b D o
    generalize_proofs k
    revert k
    rw [eq']
    exact fun _ => base
  | @insert i u _ ih =>
    intro a h e sub eq
    obtain ⟨hi,sub⟩ := Finset.insert_subset_iff.mp sub
    let a' := a.setWind i (l.spoke i)
    have s : Snip i a a' := .setWind (mem_blades.mp hi) (e.spoke i (mem_blades.mp hi))
    have e' : Narrow a' w l v := by
      refine ⟨e.root,e.face,fun j hj => ?_,e.off⟩
      obtain rfl | ne := eq_or_ne j i
      · simp [a']
      · rw [s.away j hj ne]
        exact e.spoke j hj
    have h' : b.PairOK D a' w := by
      refine ⟨h.toCovers.setWind_capsule i (hl.valid.lc i), h.lc, fun j hj => ?_⟩
      rw [← e'.off j hj]
      exact (hl.le j ((e'.leaf_iff j).mp hj)).trans (e'.spoke j hj)
    refine step _ _ i s h h' _ (ih _ h' e' sub (fun j hj n => ?_))
    obtain rfl | ne := eq_or_ne j i
    · simp [a']
    rw [s.away j hj ne, eq j hj (by simp [ne,n])]

end BSD.P3.Raw.Cabin

end

/-!
## Regularity and marking

All interval slots are regular as pages. The same holds with a mark
at the root, giving the slot short exact sequence on pages comparing
two depths. Adding pins disjoint from a mark does not change the
marked slot.
-/

@[expose] public noncomputable section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Stars

open Limits

variable {C : Context} {b : Cabin C} {D : Sheet C} (M : FAb)
  {a : Spokes} {w : Offsets}

lemma PairOK.regular (h : b.PairOK D a w) (o) :
    QSlot.Regular (b.X M) (b.pair D a w o).ps :=
  h.residualOK.fits.regular M.obj

/-- Mark slot over an interval. -/
@[instance_reducible] def label (b : Cabin C) (D : Sheet C) (a : Spokes) (w : Offsets)
    (k : Cut Pole) (o : Ceiling) : Folio b.T :=
  ⟨b.stamp a k :: (b.pair D a w o).ps,(b.pair D a w o).d⟩

lemma PairOK.regular_label (h : b.PairOK D a w) (k o) :
    QSlot.Regular (b.X M) (b.label D a w k o).ps :=
  h.residualOK.fits.regular_mark M.obj _ _

lemma pair_d_add (b : Cabin C) (D a w o r) :
    (b.pair D a w (o+r)).d = (b.pair D a w o).d + b.rise a r := by
  simp [pair,top]
  abel

lemma pair_mark_edge (b : Cabin C) (D a w) {o p : Ceiling} {k : Cut Pole}
    (hk : k.val = Pole.uniform (p - o)) :
    (b.pair D a w o).BandEdge (b.pair D a w p) (b.label D a w k p) := by
  refine ⟨rfl,.cut ?_⟩
  change _ + Twist.unary (b.axis a.root) k.val = _
  rw [hk,← rise_apply,← pair_d_add,add_sub_cancel]

lemma PairOK.label_iso (h : b.PairOK D a w) (k : Cut Pole) (o : Ceiling)
    {r : Ceiling} (hr : 0 ≤ r) (apart : P2.apart (Pole.uniform r) k.val) :
    Nonempty ((b.label D a w k o).page (b.X M) ≅
      (b.label D a w k (o+r)).page (b.X M)) := by
  let q : Cut Pole := ⟨Pole.uniform r, by simpa using Pole.uniform_le.mpr hr⟩
  let z := b.label D a w k o
  have use : ∀ d, IsIso (QSlot.inc (QSlot (b.X M) z.ps) (b.stamp a q) d) := by
    apply ((b.isSheaf M).iso_qslot_iff (h.regular_label M k o)).mpr
    have t : SlotAcyclic (RΓ (b.X M)) [b.stamp a q,b.stamp a k] :=
      (b.frame M).cr _ apart
    exact t.subset (by simp [label])
  let d := (b.pair D a w (o+r)).d
  change Nonempty ((QSlot (b.X M) z.ps).obj z.d ≅ (QSlot (b.X M) z.ps).obj d)
  have he : z.d = d - (b.stamp a q).val := by
    change (b.pair D a w o).d = (b.pair D a w (o+r)).d - b.rise a r
    rw [pair_d_add,add_sub_cancel_right]
  rw [he]
  exact ⟨asIso (QSlot.inc _ (b.stamp a q) _)⟩

lemma large_rise (p : Ceiling) (t : ℝ) :
    ∃ r : Ceiling, 0 ≤ r ∧ t ≤ Wide.deg r ∧ apart (Pole.uniform r) (Pole.uniform p) := by
  have : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q))
      (fun _ _ h => Place.finite.inj h)
  obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset p.support
  have hv : p v = 0 := by simpa using hv
  refine ⟨Finsupp.single v (max t 0), Finsupp.single_nonneg.mpr (le_max_right ..), ?_, ?_⟩
  · simp
  classical
  rw [Pole.apart_def]
  rintro (x|x)
  · rw [Pole.uniform_inl,Pole.uniform_inl]
    rw [Finsupp.single_apply]
    split
    · subst v; right; exact hv
    left; rfl
  · left; exact Pole.uniform_inr ..

lemma empty_page {i} (hi : a.Leaf i) (hz : a.spoke i = 0) (o : Ceiling) :
    IsZero ((b.upper D a o).page (b.X M)) := by
  have m : (0 : Cut b.T) ∈ (b.upper D a o).ps := by
    refine (b.mem_spokes _).mpr ⟨i,hi,Subtype.ext ?_⟩
    rw [seam_val,hz]
    simp
  rw [IsZero.iff_id_eq_zero]
  simpa using (QSlot.killed (b.X M) m).eq_zero (𝟙 (b.upper D a o).d) (by simp)

end BSD.P3.Raw.Cabin

end

/-!
## Interval cohomology sequences
-/

public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.LES

variable {D : Type*} [Category* D] [Abelian D]
  {A B C A' B' C' : ℤ → D}
  {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i} {s : LES f g}
  {f' : ∀ i, A' i ⟶ B' i} {g' : ∀ i, B' i ⟶ C' i} {t : LES f' g'}
  {a : ∀ i, A i ⟶ A' i} {b : ∀ i, B i ⟶ B' i} {c : ∀ i, C i ⟶ C' i}

private def turn (s : LES f g) : LES (C := fun i => A (i+1)) g s.δ where
  δ' i _ h := h ▸ f (i+1)
  exact₁' _ _ h := by subst h; exact s.exact₂ _
  exact₂ := s.exact₃
  exact₃' _ _ h := by subst h; exact s.exact₁ _

/-- Pull-push when the left terms match. -/
lemma Ladder.pull_push (h : s.Ladder t a b c) (i)
    (ha : ∀ i, IsIso (a i)) (hz : IsZero (C' (i-1))) (hy : IsZero (B (i+1))) :
    IsPullback (g i) (b i) (c i) (g' i) ∧ IsPushout (g i) (b i) (c i) (g' i) := by
  have g : s.turn.Ladder t.turn b c (fun i => a (i+1)) :=
    ⟨h.comm₂,h.comm₃,fun i j e => by subst e; exact h.comm₁ (i+1)⟩
  exact ⟨g.isPullback i (ha _) inferInstance hz, g.isPushout i inferInstance (ha _) hy⟩

end BSD.SharedCat.LES

namespace BSD.P2.Folio
open SharedCat

variable {I C T : Type*} [LinearOrder I] [Finite I] [Category* C] [Abelian C]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {x y z : Folio T}

variable (X : Sh I T C)

/-- Čech complex at a folio. -/
abbrev cardComplex (x : Folio T) :=
  (cech I).cochainFunctor.obj (x.page X)

/-- Čech restriction. -/
@[expose] def cardMap (p : x ≤ y) : cardComplex X x ⟶ cardComplex X y :=
  (cech I).cochainFunctor.map (sends X p).fwd

lemma card_comp (p : x ≤ y) (q : y ≤ z) :
    cardMap X p ≫ cardMap X q = cardMap X (p.trans q) := by
  rw [cardMap,cardMap,← Functor.map_comp,Sends.fwd_comp]; rfl

lemma BandEdge.card_ses (e : x.BandEdge y z) (hz : QSlot.Regular X z.ps) :
    IsSES (cardMap X e.left) (cardMap X e.right) :=
  (e.ses X hz).map _

/-- The cohomology LES at an edge. -/
def BandEdge.card_les (e : x.BandEdge y z) (hz : QSlot.Regular X z.ps) :
    ComplexLES (cardMap X e.left) (cardMap X e.right) :=
  (e.card_ses X hz).les

lemma BandEdge.card_ladder {x' y' z'} (e : x.BandEdge y z) (e' : x'.BandEdge y' z')
    (hz : QSlot.Regular X z.ps) (hz' : QSlot.Regular X z'.ps)
    (a : x ≤ x') (b : y ≤ y') (c : z ≤ z') :
    (e.card_les X hz).ComplexLadder (e'.card_les X hz')
      (cardMap X a) (cardMap X b) (cardMap X c) :=
  (e.card_ses X hz).ladder (e'.card_ses X hz') _ _ _
    (by rw [card_comp, card_comp]) (by rw [card_comp, card_comp])

end BSD.P2.Folio

end
end OAI.NumberTheory.BirchSwinnertonDyer
