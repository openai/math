module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveEdge
import Mathlib.Tactic.Abel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice

open CategoryTheory P2 SharedCat LegTwist

-- Keep a uniform suite of structural hypotheses throughout these generic lemmas.
open scoped BigOperators

variable {I P S L C : Type*} {W : Type}

section

variable [Fintype I] [DecidableEq I]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W] [Mass S W]
variable [Apart S] [Nulls S]

variable [Category* C] [Abelian C]

inductive Dir
  | high
  | low

def Dir.wt : Dir → (W →+ W)
  | .high => .id _
  | .low => -.id _

/-- Single leaf-seam bill, for a corner with spoken twist −e.
The allowance comes in only when also counting this leaf. -/
structure Stamp (dir : Dir) (counted : Prop) (e : S) (b c : W) : Prop where
  root : dir.wt (mass (rev e)) ≤ c
  fees : counted → ∃ x y, Allowance (-e) x y ∧
    dir.wt (mass e) + x ≤ b ∧ dir.wt (mass (rev e)) + y ≤ c

/-- Pole contribution at an axis. -/
abbrev budget (dir : Dir) (margin : (I → L) → I → W)
    (x : LegTwist I P S L) (i : I) : W :=
  dir.wt (mass (x.twist.pole i)) - margin x.leg i

/-- Corner conditions at leaf i. -/
def Leaf (dir : Dir) (margin : (I → L) → I → W) (U : Set I) (r i : I)
    (cost g f : W) (x : LegTwist I P S L) : Prop :=
  (∀ j, j ≠ r → x.twist.seam i j = 0) ∧
  Stamp dir (i ∈ U) (-(x.twist.seam i r)) (budget dir margin x i + g) (cost - f)

/-- One-leaf voucher. -/
def Voucher (R : ChDiagram (LegTwist I P S L) C)
    (dir : Dir) (margin : (I → L) → I → W)
    (ps : List (Cut (LegTwist I P S L))) (d : LegTwist I P S L) (U : Set I) (r i : I)
    (cost : W) : Prop :=
  ∃ g f, Move rectangle R ps (unitVec i g - unitVec r f) ∧
    Corners ps d (Leaf dir margin U r i cost g f)

/-- Hub covers total bill. -/
def Covers (R : ChDiagram (LegTwist I P S L) C)
    (dir : Dir) (margin : (I → L) → I → W)
    (ps : List (Cut (LegTwist I P S L))) (d : LegTwist I P S L) (r : I) (c : W) : Prop :=
  ∃ t : W, Move rectangle R ps (unitVec r t) ∧
    Corners ps d (fun x => c ≤ budget dir margin x r + t)

/-- Sum over leaves (all axes except the root). -/
def total (r : I) (cost : I → W) : W := ∑ i ∈ Finset.univ.erase r, cost i

end

@[simp] lemma wt_high [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    (b : W) : Dir.high.wt b = b := rfl

@[simp] lemma wt_low [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    (b : W) : Dir.low.wt b = -b := rfl

private lemma unitVec_zero [Fintype I] [DecidableEq I] [AddCommGroup W]
    [PartialOrder W] [IsOrderedAddMonoid W] (i : I) : unitVec i (0 : W) = 0 := by
  ext; simp [unitVec]

lemma Stamp.mono [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass S W] [Apart S] [Nulls S]
    {dir : Dir} {counted : Prop} {e : S} {b c : W}
    (h : Stamp dir counted e b c) {b' c' : W} (hb : b ≤ b') (hc : c ≤ c') :
    Stamp dir counted e b' c' :=
  ⟨h.root.trans hc,fun u =>
    let ⟨_,_,a,l,r⟩ := h.fees u; ⟨_,_,a,l.trans hb,r.trans hc⟩⟩

lemma Stamp.zero [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [Mass S W] [Apart S] [Nulls S]
    {dir : Dir} {counted : Prop} {b c : W}
    (l : counted → 0 ≤ b) (r : 0 ≤ c) : Stamp dir counted (0:S) b c :=
  ⟨by simpa,fun u => ⟨0,0,by simp,by simpa using l u,by simpa⟩⟩

lemma Leaf.mono [Fintype I] [DecidableEq I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [AddCommGroup L] [PartialOrder L]
    [IsOrderedAddMonoid L] [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [Mass P W] [Mass S W] [Apart S] [Nulls S] {dir : Dir} {r i : I}
    {margin : (I → L) → I → W} {U : Set I} {cost cost' g f : W}
    {x : LegTwist I P S L} (h : Leaf dir margin U r i cost g f x) (hc : cost ≤ cost') :
    Leaf dir margin U r i cost' g f x :=
  ⟨h.1,h.2.mono le_rfl (sub_le_sub_right hc _)⟩

lemma Covers.free [Fintype I] [DecidableEq I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [Mass P W] [Mass S W] [Apart S] [Nulls S]
    {dir : Dir} {c : W} {r : I} [Category* C] [Abelian C] {R : ChDiagram (LegTwist I P S L) C}
    {margin : (I → L) → I → W} {ps : List (Cut (LegTwist I P S L))} {d : LegTwist I P S L}
    [IsDirectedOrder W] (h : Move.Free rectangle R ps r) :
    Covers R dir margin ps d r c := by
  have h' : ∀ᶠ t : W in Filter.atTop, Corners ps d (fun x => c ≤ budget dir margin x r + t) :=
    Corners.eventually fun _ _ => (Filter.eventually_ge_atTop _).mono
      (fun _ h => sub_le_iff_le_add'.mp h)
  obtain ⟨t,p⟩ := h'.exists
  exact ⟨t,h t,p⟩

lemma Covers.of_le [Fintype I] [DecidableEq I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [Mass P W] [Mass S W] [Apart S]
    [Nulls S] {dir : Dir} {b c : W} {r : I} [Category* C] [Abelian C]
    {R : ChDiagram (LegTwist I P S L) C} {margin : (I → L) → I → W}
    {ps : List (Cut (LegTwist I P S L))} {d : LegTwist I P S L}
    (h : Covers R dir margin ps d r c) (hbc : b ≤ c) :
    Covers R dir margin ps d r b :=
  let ⟨_,m,p⟩ := h; ⟨_,m,p.mono fun _ x => hbc.trans x⟩

variable [Fintype I]

lemma width_leaf [DecidableEq I] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [AddCommGroup L] [PartialOrder L]
    [IsOrderedAddMonoid L] [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [Mass P W] [Mass S W] [Apart S] [Nulls S] {r i : I}
    (x : LegTwist I P S L) (hs : ∀ j, j ≠ r → x.twist.seam i j = 0) :
    x.twist.width i = mass (x.twist.pole i) + mass (x.twist.seam i r) := by
  rw [Twist.width_def, SeamTuple.offset_eq_sum, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
    (fun j _ n => by rw [hs j n,map_zero])]

variable [DecidableEq I] [AddCommGroup P] [PartialOrder P]

lemma width_root [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [AddCommGroup L]
    [PartialOrder L] [IsOrderedAddMonoid L] [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [Mass P W] [Mass S W] [Apart S] [Nulls S]
    (r : I) (x : LegTwist I P S L) :
    x.twist.width r = mass (x.twist.pole r) + total r (fun i => mass (x.twist.seam r i)) := by
  rw [Twist.width_def, SeamTuple.offset_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  simp [total]

variable [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
variable [SeamFlip S] [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [AddCommGroup W]

lemma total_zero [PartialOrder W] [IsOrderedAddMonoid W] {r : I}
    : total r (fun _ => (0:W)) = 0 := Finset.sum_const_zero

variable [PartialOrder W] [IsOrderedAddMonoid W] [Mass P W]

lemma Covers.pure [Mass S W] [Apart S] [Nulls S] {dir : Dir} {c : W}
    {r : I} [Category* C] [Abelian C] {R : ChDiagram (LegTwist I P S L) C}
    {margin : (I → L) → I → W} {ps : List (Cut (LegTwist I P S L))} {d : LegTwist I P S L}
    (h : Corners ps d (fun x => c ≤ budget dir margin x r)) :
    Covers R dir margin ps d r c :=
  ⟨0,by rw [unitVec_zero]; exact .zero,by simpa⟩

variable [Mass S W] [Apart S] [Nulls S]

variable {dir : Dir} {counted : Prop} {e : S} {b c : W}
variable {r i : I}
variable [Category* C] [Abelian C]
variable {R : ChDiagram (LegTwist I P S L) C}
variable {margin : (I → L) → I → W}
variable {ps : List (Cut (LegTwist I P S L))} {d : LegTwist I P S L} {U : Set I}

lemma Stamp.of_fees {x y : W} (h : Allowance (-e) x y)
    (l : dir.wt (mass e) + x ≤ b) (r : dir.wt (mass (rev e)) + y ≤ c) :
    Stamp dir counted e b c :=
  ⟨(le_add_of_nonneg_right h.nonneg_right).trans r,fun _ => ⟨_,_,h,l,r⟩⟩

lemma Voucher.mono (h : Voucher R dir margin ps d U r i b) (hbc : b ≤ c) :
    Voucher R dir margin ps d U r i c :=
  let ⟨_,_,m,p⟩ := h; ⟨_,_,m,p.mono fun _ x => x.mono hbc⟩

lemma Voucher.pure (h : Corners ps d (Leaf dir margin U r i c 0 0)) :
    Voucher R dir margin ps d U r i c :=
  ⟨_,_,by simp [unitVec_zero, Move.zero],h⟩

lemma total_le_total {c c' : I → W} (h : ∀ i, i ≠ r → c i ≤ c' i) :
    total r c ≤ total r c' :=
  Finset.sum_le_sum fun _ m => h _ (Finset.ne_of_mem_erase m)

variable [SeamSite S]

/-- With star seams a bill consists of the leaf allowances, with
only the hub paying their sum on its side. -/
lemma star_fits {s : SeamTuple I S} (hr : r ∈ U) {B cost : I → W}
    (hs : ∀ i, i ≠ r → ∀ j, j ≠ r → s i j = 0)
    (h : ∀ i ∈ U, i ≠ r → ∃ x y, Allowance (s i r) x y ∧ x ≤ B i ∧ y ≤ cost i)
    (hc : ∀ i, i ≠ r → 0 ≤ cost i) (ht : total r cost ≤ B r) :
    s.Fits U B := by
  let c (i j) :=
    if i = r then (if j = r then 0 else cost j) else if j = r then B i else 0
  refine SeamTuple.Fits.of_bounds (c := c) (fun _ _ => Set.toFinite _) ?_ ?_
  · intro i hi j hj
    rcases eq_or_ne i r with rfl | n
    · rcases eq_or_ne j i with rfl | m
      · exact ⟨0,0,by simp [c]⟩
      obtain ⟨x,y,a,l,k⟩ := h _ hj m
      exact ⟨y,x,by simpa using a.rev,by simpa [c,m],by simpa [c,m]⟩
    rcases eq_or_ne j r with rfl | m
    · simpa [c,n] using h i hi n
    exact ⟨0,0,by simp [c,n,m,hs i n j m]⟩
  · intro i _
    rcases eq_or_ne i r with rfl | n
    · apply (SeamTuple.due_subset (Set.toFinite _) (fun j _ => ?_) (Set.subset_univ U)).trans
      · rw [SeamTuple.due_univ_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          show c i i = 0 by simp [c], zero_add]
        refine le_trans (Finset.sum_le_sum (g := cost) ?_) ht
        exact fun _ m => by simp [c,Finset.ne_of_mem_erase m]
      · rcases eq_or_ne j i with rfl | m
        · simp [c]
        · simpa [c,m] using hc j m
    unfold SeamTuple.due
    rw [finsum_mem_def,finsum_eq_single _ r]
    · simp [hr,c,n]
    · intro j m; by_cases j ∈ U <;> simp [*, c]

variable {cost : I → W}

/-- Single-corner bill. -/
lemma fits (hr : r ∈ U) {x : LegTwist I P S L} {δ f : I → W} {t : W}
    (l : ∀ i, i ≠ r → Leaf dir margin U r i (cost i) (δ i) (f i) x)
    (hub : total r cost ≤ budget dir margin x r + t)
    (eq : δ r = t - total r f) :
    x.twist.seam.Fits U (dir.wt ∘ x.twist.width + δ - margin x.leg) := by
  refine star_fits (cost := fun i => cost i - f i + dir.wt (mass (x.twist.seam r i)))
    hr (fun i n => (l i n).1) ?_ ?_ ?_
  · intro i hi n
    obtain ⟨a,b,p,la,lb⟩ := (l i n).2.fees hi
    rw [map_neg,map_neg,neg_add_le_iff_le_add'] at la
    rw [map_neg,x.twist.seam.symm,map_neg,map_neg,neg_add_le_iff_le_add'] at lb
    refine ⟨_,_,by rwa [neg_neg] at p,la.trans_eq ?_,lb⟩
    rw [budget,Pi.sub_apply,Pi.add_apply,Function.comp_apply,width_leaf x (l i n).1,map_add]
    abel
  · intro i n
    apply neg_le_iff_add_nonneg.mp
    simpa using (l i n).2.root
  · rw [Pi.sub_apply,Pi.add_apply,Function.comp_apply,width_root r x,map_add,eq]
    unfold total budget at *
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,map_sum]
    exact (add_le_add (sub_le_sub_right hub _) le_rfl).trans_eq (by abel)

lemma fits_pure (hr : r ∈ U) {x : LegTwist I P S L}
    (l : ∀ i, i ≠ r → Leaf dir margin U r i (cost i) 0 0 x)
    (hub : total r cost ≤ budget dir margin x r) :
    x.twist.seam.Fits U (dir.wt ∘ x.twist.width - margin x.leg) := by
  rw [← add_zero (dir.wt ∘ _)]
  exact fits (δ := 0) (f := 0) (t := 0) hr l (by simpa) (by simp [total])

lemma combine (hr : r ∈ U) (h : Covers R dir margin ps d r (total r cost))
    (l : ∀ i, i ≠ r → Voucher R dir margin ps d U r i (cost i)) :
    ∃ δ, Move rectangle R ps δ ∧ Corners ps d (fun x =>
      x.twist.seam.Fits U (dir.wt ∘ x.twist.width + δ - margin x.leg)) := by
  obtain ⟨t,m,h⟩ := h
  choose! g f n p using l
  refine ⟨_,m.add (Move.sum fun _ i => n _ (Finset.ne_of_mem_erase
    (s := Finset.univ) i)),fun qs hq => ?_⟩
  refine fits (f := f) hr ?_ (h qs hq) ?_
  · intro i hi
    rw [Pi.add_apply,unitVec_ne hi,zero_add,Finset.sum_apply,
      Finset.sum_eq_single_of_mem i (by simpa), Pi.sub_apply, unitVec_same, unitVec_ne hi, sub_zero]
    · exact p i hi qs hq
    exact fun _ _ hj => by rw [Pi.sub_apply,unitVec_ne hj.symm,unitVec_ne hi,sub_zero]
  · rw [Pi.add_apply,unitVec_same,Finset.sum_apply,sub_eq_add_neg,total, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun _ hi => by
      rw [Pi.sub_apply,unitVec_ne (Finset.ne_of_mem_erase hi).symm,unitVec_same,zero_sub])

variable {lo hi : (I → L) → I → W} {leg : Bool} {E : Cut S → Prop}

/-- Upper star test. -/
lemma upper (k : Flex R leg E lo hi)
    (hr : r ∈ U) (h : Covers R .high hi ps d r (total r cost))
    (l : ∀ i, i ≠ r → Voucher R .high hi ps d U r i (cost i)) :
    ((KSlot R ps).obj d).IsLE (Nat.card I - (U.ncard : ℤ)) :=
  let ⟨_,m,x⟩ := combine hr h l
  k.upper_move m x

/-- Lower star test. -/
lemma lower (k : Flex R leg E lo hi)
    (hr : r ∈ U) (h : Covers R .low lo ps d r (total r cost))
    (l : ∀ i, i ≠ r → Voucher R .low lo ps d U r i (cost i)) :
    ((KSlot R ps).obj d).IsGE (U.ncard - (ps.length : ℤ)) :=
  let ⟨δ,m,x⟩ := combine hr h l
  k.lower_move m (x.mono fun _ h => by rw [sub_eq_add_neg δ, add_comm δ]; exact h)

/-- High pure test (without any moves). -/
lemma high (k : Flex R leg E lo hi)
    (h : total r cost ≤ budget .high hi d r)
    (l : ∀ i, i ≠ r → Leaf .high hi Set.univ r i (cost i) 0 0 d) :
    (R.obj d).IsLE 0 := by
  have hw : d.twist.BigOn Set.univ (hi d.leg) := fits_pure (Set.mem_univ r) l h
  simpa using k.upper hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice
