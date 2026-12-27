module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistRestrict
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel

/-!
# Single-edge allowance calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat
open scoped Classical

section Unary

variable {P : Type*}

section
variable [Zero P] [Apart P]

attribute [simp] Apart.zero_left
@[simp] theorem Apart.zero_right (p : P) : apart p 0 := Apart.symm (Apart.zero_left _)

theorem apart_comm {p q : P} : apart p q ↔ apart q p :=
  ⟨fun h => Apart.symm h, fun h => Apart.symm h⟩
end

variable {W : Type*} [AddCommGroup P] [PartialOrder P] [Apart P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]

attribute [simp] Atlas.mass_ray

def Atlas.cut (A : Atlas P) (b : Bool) (w : Cut W) : Cut P :=
  ⟨A.ray b w, map_nonneg _ w.2⟩

@[simp] theorem Atlas.coe_cut (A : Atlas P) (b : Bool) (w : Cut W) :
    (A.cut b w).val = A.ray b w := rfl

theorem Atlas.apart_cut (A : Atlas P) (x y : Cut W) :
    apart (A.cut false x).val (A.cut true y).val :=
  A.apart_ray x.2 y.2

theorem Atlas.mass_surjective (A : Atlas P) :
    Function.Surjective (mass : P →+o W) :=
  fun w => ⟨_, A.mass_ray false w⟩

variable [PoleSite P]

instance : Nonempty (Atlas P) := PoleSite.atlas_exists

theorem PoleSite.fresh_cut (p : Cut P) {w : W} (hw : 0 ≤ w) :
    ∃ q : Cut P, apart p.val q.val ∧ mass q.val = w := by
  obtain ⟨q,hq,h,h'⟩ := PoleSite.fresh p.2 hw
  exact ⟨⟨q,hq⟩, h,h'⟩

end Unary

variable {I J K P S : Type*}

section
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]

theorem rev_injective : Function.Injective (rev : S →+o S) :=
  Function.LeftInverse.injective (g := rev) SeamFlip.rev_rev

@[simp] theorem rev_inj {s t : S} : rev s = rev t ↔ s = t :=
  rev_injective.eq_iff

@[simp] theorem rev_le_rev {s t : S} : rev s ≤ rev t ↔ s ≤ t :=
  ⟨fun h => by simpa using rev.monotone' h, fun h => rev.monotone' h⟩

@[simp] theorem rev_nonneg {s : S} : 0 ≤ rev s ↔ 0 ≤ s := by
  simpa only [map_zero] using (rev_le_rev (s := 0) (t := s))

variable [Apart S] [Nulls S] [SeamSite S]

@[simp] theorem apart_rev_iff {s t : S} : apart (rev s) (rev t) ↔ apart s t :=
  ⟨fun h => by simpa using SeamSite.apart_rev h, fun h => SeamSite.apart_rev h⟩

@[simp] theorem rev_mem_nulls_iff {s : S} : rev s ∈ nulls S ↔ s ∈ nulls S :=
  ⟨fun h => by simpa using SeamSite.rev_mem_nulls h, fun h => SeamSite.rev_mem_nulls h⟩
end
section Null

variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

namespace SeamTuple.Null

variable {s t : SeamTuple I S}

@[simp] theorem zero : Null (0 : SeamTuple I S) := fun _ _ => (nulls S).zero_mem

theorem add (hs : s.Null) (ht : t.Null) : (s+t).Null :=
  fun _ _ => (nulls S).add_mem (hs _ _) (ht _ _)

theorem neg (hs : s.Null) : (-s).Null :=
  fun _ _ => (nulls S).neg_mem (hs _ _)

theorem sub (hs : s.Null) (ht : t.Null) : (s-t).Null :=
  fun _ _ => (nulls S).sub_mem (hs _ _) (ht _ _)

@[simp] theorem neg_iff : (-s).Null ↔ s.Null :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

def subgroup : AddSubgroup (SeamTuple I S) where
  carrier := {s | s.Null}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem sum (u : Finset K) (x : K → SeamTuple I S) (h : ∀ i ∈ u, (x i).Null) :
    (∑ i ∈ u, x i).Null :=
  subgroup.sum_mem h

theorem restrict (hs : s.Null) (f : J → I) : (s.restrict f).Null :=
  fun _ _ => hs _ _

theorem extend (hs : s.Null) (f : I ↪ J) : (s.extend f).Null := by
  intro j k
  by_cases hj : j ∈ Set.range f
  · by_cases hk : k ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩; rcases hk with ⟨_,rfl⟩
      simpa using hs _ _
    · simp [hk]
  · simp [hj]

@[simp] theorem extend_iff (f : I ↪ J) : (s.extend f).Null ↔ s.Null :=
  ⟨fun h => by simpa using h.restrict f, fun h => h.extend _⟩

variable [Apart S] [SeamSite S]

theorem pair (i j : I) {x : S} (hx : x ∈ nulls S) : (SeamTuple.pair i j x).Null := by
  intro _ _
  rw [pair_apply]
  split_ifs <;> simp [hx]

@[simp] theorem pair_iff {i j : I} (h : i ≠ j) (x : S) :
    (SeamTuple.pair i j x).Null ↔ x ∈ nulls S :=
  ⟨fun hs => by simpa [h] using hs i j, pair _ _⟩

end SeamTuple.Null

namespace Twist.Null

variable [AddCommGroup P]
variable {D E : Twist I P S}

@[simp] theorem zero : Null (0 : Twist I P S) := SeamTuple.Null.zero
theorem add (hD : D.Null) (hE : E.Null) : (D+E).Null := SeamTuple.Null.add hD hE
theorem neg (hD : D.Null) : (-D).Null := SeamTuple.Null.neg hD
theorem sub (hD : D.Null) (hE : E.Null) : (D-E).Null := SeamTuple.Null.sub hD hE
@[simp] theorem neg_iff : (-D).Null ↔ D.Null := SeamTuple.Null.neg_iff
def subgroup : AddSubgroup (Twist I P S) where
  carrier := {D | D.Null}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

theorem sum (u : Finset K) (x : K → Twist I P S) (h : ∀ i ∈ u, (x i).Null) :
    (∑ i ∈ u, x i).Null :=
  subgroup.sum_mem h

omit [AddCommGroup P] in
theorem restrict (h : D.Null) (f : J → I) : (D.restrict f).Null :=
  SeamTuple.Null.restrict h _

theorem extend (h : D.Null) (f : I ↪ J) : (D.extend f).Null :=
  SeamTuple.Null.extend h _

@[simp] theorem extend_iff (f : I ↪ J) : (D.extend f).Null ↔ D.Null :=
  SeamTuple.Null.extend_iff f

omit [AddCommGroup P] in
@[simp] theorem rectangle (p : I → P) : (Twist.rectangle (S := S) p).Null :=
  SeamTuple.Null.zero

@[simp] theorem unary (i : I) (p : P) : (Twist.unary (S := S) i p).Null :=
  SeamTuple.Null.zero

variable [Apart S] [SeamSite S]

theorem pair (i j : I) {x : S} (hx : x ∈ nulls S) : (Twist.pair (P := P) i j x).Null :=
  SeamTuple.Null.pair i j hx

@[simp] theorem pair_iff {i j : I} (h : i ≠ j) (x : S) :
    (Twist.pair (P := P) i j x).Null ↔ x ∈ nulls S :=
  SeamTuple.Null.pair_iff h _

end Twist.Null

end Null
section Sep

variable [AddCommGroup S] [PartialOrder S] [Apart S] [Nulls S] {s t : S}

theorem Separated.of_null (hs : s ∈ nulls S) (ht : t ∈ nulls S) (h : apart s t) :
    Separated s t := ⟨_,hs,_,ht,le_rfl,le_rfl,h⟩

theorem Separated.symm (h : Separated s t) : Separated t s := by
  obtain ⟨_,ha,_,hb,hs,ht,h⟩ := h
  exact ⟨_,hb,_,ha,ht,hs,Apart.symm h⟩

theorem Separated.mono (h : Separated s t) {s' t'} (hs' : s' ≤ s) (ht' : t' ≤ t) :
    Separated s' t' := by
  obtain ⟨_,ha,_,hb,hs,ht,h⟩ := h
  exact ⟨_,ha,_,hb,hs'.trans hs,ht'.trans ht,h⟩

variable [SeamFlip S] [SeamSite S]

theorem Separated.rev (h : Separated s t) : Separated (rev s) (rev t) := by
  obtain ⟨_,ha,_,hb,hs,ht,h⟩ := h
  exact ⟨_,SeamSite.rev_mem_nulls ha,_,SeamSite.rev_mem_nulls hb,
    rev_le_rev.mpr hs,rev_le_rev.mpr ht,SeamSite.apart_rev h⟩

@[simp] theorem separated_rev_iff : Separated (rev s) (rev t) ↔ Separated s t :=
  ⟨fun h => by simpa using h.rev, fun h => h.rev⟩

end Sep
namespace SwitchPair

instance [Zero S] : Zero (SwitchPair S) := ⟨⟨0,0⟩⟩

variable (t : SwitchPair S)

def swap : SwitchPair S := ⟨t.minus, t.plus⟩

@[simp] theorem swap_plus : t.swap.plus = t.minus := rfl
@[simp] theorem swap_minus : t.swap.minus = t.plus := rfl

section

variable [AddCommGroup S]

@[simp] theorem part_zero (b) : (0 : SwitchPair S).part b = 0 := add_zero 0
@[simp] theorem total_zero : (0 : SwitchPair S).total = 0 := by simp [total]
@[simp] theorem swap_part (b) : t.swap.part b = t.part b := add_comm _ _
@[simp] theorem swap_total : t.swap.total = t.total := by simp [total]

variable [PartialOrder S] {S' : Type*} [AddCommGroup S'] [PartialOrder S'] (f : S →+o S')

def map : SwitchPair S' := ⟨fun b => f (t.plus b), fun b => f (t.minus b)⟩

@[simp] theorem map_plus (b) : (t.map f).plus b = f (t.plus b) := rfl
@[simp] theorem map_minus (b) : (t.map f).minus b = f (t.minus b) := rfl
@[simp] theorem map_part (b) : (t.map f).part b = f (t.part b) := (map_add _ _ _).symm
@[simp] theorem map_total : (t.map f).total = f t.total := by simp [total]

end

namespace Fits

variable [AddCommGroup S] [PartialOrder S] [Apart S] [Nulls S] {t}
variable {s s' : S}

theorem part_null (h : t.Fits s) (b) : t.part b ∈ nulls S := by
  have e : t.part b = t.plus b - s + (t.minus b + s) := by unfold part; abel
  exact e.symm ▸ (nulls S).add_mem (h.plus_packet _) (h.minus_packet _)

theorem total_null (h : t.Fits s) : t.total ∈ nulls S :=
  (nulls S).add_mem (h.part_null _) (h.part_null _)

theorem separated (h : t.Fits s) : Separated (t.part false) (t.part true) :=
  .of_null (h.part_null _) (h.part_null _) h.apart_parts

theorem zero : (0 : SwitchPair S).Fits 0 where
  plus_nonneg _ := le_rfl
  minus_nonneg _ := le_rfl
  plus_packet _ := by change 0 - 0 ∈ nulls S; simp
  minus_packet _ := by change 0 + 0 ∈ nulls S; simp
  apart_parts := by simp

theorem congr (h : t.Fits s) (hs : s' - s ∈ nulls S) : t.Fits s' where
  plus_nonneg := h.plus_nonneg
  minus_nonneg := h.minus_nonneg
  plus_packet b := by
    rw [show t.plus b - s' = (t.plus b - s) - (s' - s) by abel]
    exact (nulls S).sub_mem (h.plus_packet _) hs
  minus_packet b := by
    rw [show t.minus b + s' = (t.minus b + s) + (s' - s) by abel]
    exact (nulls S).add_mem (h.minus_packet _) hs
  apart_parts := h.apart_parts

theorem of_null (hs : s ∈ nulls S) : (0 : SwitchPair S).Fits s :=
  zero.congr (by simpa)
theorem swap (h : t.Fits s) : t.swap.Fits (-s) where
  plus_nonneg := h.minus_nonneg
  minus_nonneg := h.plus_nonneg
  plus_packet b := by simpa using h.minus_packet b
  minus_packet b := by simpa [sub_eq_add_neg] using h.plus_packet b
  apart_parts := by simpa using h.apart_parts

theorem map (h : t.Fits s) {S' : Type*}
    [AddCommGroup S'] [PartialOrder S'] [Apart S'] [Nulls S'] (f : S →+o S')
    (hn : ∀ ⦃x⦄, x ∈ nulls S → f x ∈ nulls S')
    (ha : ∀ ⦃x y⦄, apart x y → apart (f x) (f y)) :
    (t.map f).Fits (f s) where
  plus_nonneg _ := map_nonneg _ (h.plus_nonneg _)
  minus_nonneg _ := map_nonneg _ (h.minus_nonneg _)
  plus_packet b := by simpa using hn (h.plus_packet b)
  minus_packet b := by simpa using hn (h.minus_packet b)
  apart_parts := by simpa using ha h.apart_parts

theorem rev [SeamFlip S] [SeamSite S] (h : t.Fits s) : (t.map rev).Fits (rev s) :=
  h.map _ SeamSite.rev_mem_nulls SeamSite.apart_rev

variable [IsOrderedAddMonoid S]

theorem part_nonneg (h : t.Fits s) (b) : 0 ≤ t.part b :=
  add_nonneg (h.plus_nonneg _) (h.minus_nonneg _)

theorem total_nonneg (h : t.Fits s) : 0 ≤ t.total :=
  add_nonneg (h.part_nonneg _) (h.part_nonneg _)

theorem plus_le_part (h : t.Fits s) (b) : t.plus b ≤ t.part b :=
  le_add_of_nonneg_right (h.minus_nonneg _)

theorem minus_le_part (h : t.Fits s) (b) : t.minus b ≤ t.part b :=
  le_add_of_nonneg_left (h.plus_nonneg _)

theorem part_le_total (h : t.Fits s) (b) : t.part b ≤ t.total := by
  cases b
  · exact le_add_of_nonneg_right (h.part_nonneg _)
  · exact le_add_of_nonneg_left (h.part_nonneg _)

end Fits
end SwitchPair

variable [AddCommGroup S] [PartialOrder S] [Apart S] [Nulls S] [SeamFlip S]

section
variable [IsOrderedAddMonoid S] [SeamSite S]

theorem SeamSite.exists_null_ge (s : S) : ∃ t ∈ nulls S, s ≤ t := by
  obtain ⟨_,ht⟩ := SeamSite.switch s
  exact ⟨_, ht.minus_packet false, le_add_of_nonneg_left (ht.minus_nonneg _)⟩

theorem SeamSite.exists_null_le (s : S) : ∃ t ∈ nulls S, t ≤ s := by
  obtain ⟨_,h,h'⟩ := SeamSite.exists_null_ge (-s)
  exact ⟨_,(nulls S).neg_mem h,neg_le.mp h'⟩

@[simp] theorem Separated.zero_left (s : S) : Separated 0 s := by
  obtain ⟨_,h,h'⟩ := SeamSite.exists_null_ge s
  exact ⟨0,(nulls S).zero_mem,_,h,le_rfl,h',Apart.zero_left _⟩

@[simp] theorem Separated.zero_right (s : S) : Separated s 0 := (Separated.zero_left s).symm

end

namespace Allowance

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass S W]
variable {s s' : S} {a b : W}
theorem of_null (hs : s ∈ nulls S) : Allowance s 0 0 :=
  ⟨0,.of_null hs,by simp,by simp⟩

@[simp] theorem zero : Allowance (0 : S) 0 0 := of_null (nulls S).zero_mem

theorem congr (h : Allowance s a b) (hs : s' - s ∈ nulls S) : Allowance s' a b := by
  obtain ⟨_,ht,rfl,rfl⟩ := h
  exact ⟨_,ht.congr hs,rfl,rfl⟩

theorem add_null (h : Allowance s a b) (hs : s' ∈ nulls S) : Allowance (s + s') a b :=
  h.congr (by simpa)

theorem neg (h : Allowance s a b) : Allowance (-s) a b := by
  obtain ⟨_,ht,rfl,rfl⟩ := h
  exact ⟨_,ht.swap,by simp,by simp⟩

@[simp] theorem neg_iff : Allowance (-s) a b ↔ Allowance s a b :=
  ⟨fun h => by simpa using h.neg, neg⟩

theorem nonneg_left [IsOrderedAddMonoid S] (h : Allowance s a b) : 0 ≤ a := by
  obtain ⟨_,ht,rfl,_⟩ := h
  exact map_nonneg _ ht.total_nonneg

theorem nonneg_right [IsOrderedAddMonoid S] (h : Allowance s a b) : 0 ≤ b := by
  obtain ⟨_,ht,_,rfl⟩ := h
  exact map_nonneg _ (rev_nonneg.mpr ht.total_nonneg)

variable [SeamSite S]

theorem exists_allowance (s : S) : ∃ a b, Allowance s a b := by
  obtain ⟨_,ht⟩ := SeamSite.switch s
  exact ⟨_,_,_,ht,rfl,rfl⟩

theorem rev (h : Allowance s a b) : Allowance (rev s) b a := by
  obtain ⟨_,ht,rfl,rfl⟩ := h
  exact ⟨_,ht.rev,by simp,by simp⟩

theorem rev_iff : Allowance (SeamFlip.rev s) a b ↔ Allowance s b a :=
  ⟨fun h => by simpa using h.rev, rev⟩

end Allowance
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
