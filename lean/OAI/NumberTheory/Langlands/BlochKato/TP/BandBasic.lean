module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandDefs
public import Mathlib.Algebra.Ring.Subring.Defs

/-! # Elementary packet calculus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Band

variable {I J L H : Band}

theorem Pos.mono (h : J.Pos) (hle : I ≤ J) : I.Pos :=
  h.trans_le hle.1

theorem high_pos : high.Pos := one_half_pos

theorem lo_mem (I : Band) : I.lo ∈ I.range := ⟨le_rfl, I.lo_le_hi⟩
theorem hi_mem (I : Band) : I.hi ∈ I.range := ⟨I.lo_le_hi, le_rfl⟩

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

theorem range_mono (h : I ≤ J) : I.range ⊆ J.range := Set.Icc_subset_Icc h.1 h.2

theorem Split.left (h : I.Split L H) : L ≤ I :=
  ⟨h.lo.ge, by rw [h.mid, ← h.hi]; exact H.lo_le_hi⟩

theorem Split.right (h : I.Split L H) : H ≤ I :=
  ⟨by rw [← h.lo, ← h.mid]; exact L.lo_le_hi, h.hi.le⟩

theorem split_at (I : Band) {a : ℝ} (ha : a ∈ I.range) (ha0 : 0 < a) :
    ∃ L H, I.Split L H ∧ L.hi = a :=
  ⟨⟨I.lo, a, I.lo_nonneg, ha.1, ha0⟩, ⟨a, I.hi, ha0.le, ha.2, I.hi_pos⟩,
    ⟨rfl, rfl, rfl⟩, rfl⟩

theorem scale_one (I : Band) : I.scale 1 one_pos = I := Band.ext (one_mul _) (one_mul _)

theorem Pos.scale (h : I.Pos) (a : ℝ) (ha : 0 < a) : (I.scale a ha).Pos :=
  mul_pos ha h

theorem Split.scale (h : I.Split L H) (a : ℝ) (ha : 0 < a) :
    (I.scale a ha).Split (L.scale a ha) (H.scale a ha) :=
  ⟨congrArg (a * ·) h.lo, congrArg (a * ·) h.mid, congrArg (a * ·) h.hi⟩

end Band

variable {R : Type} [CommRing R]

namespace Spectrum

variable (A : Spectrum R) {a b : ℝ} {x y : R}

theorem cut_comm (a b : ℝ) (x : R) : A.cut a (A.cut b x) = A.cut b (A.cut a x) := by
  rw [A.cut_cut, A.cut_cut, min_comm]

theorem cut_cut_right (h : a ≤ b) (x : R) : A.cut b (A.cut a x) = A.cut a x := by
  rw [A.cut_cut, min_eq_right h]

theorem cut_cut_left (h : a ≤ b) (x : R) : A.cut a (A.cut b x) = A.cut a x := by
  rw [A.cut_cut, min_eq_left h]

@[simp] theorem cut_idem (a : ℝ) (x : R) : A.cut a (A.cut a x) = A.cut a x :=
  A.cut_cut_left le_rfl _

@[simp] theorem cut_zero_apply (x : R) : A.cut 0 x = 0 := A.cut_nonpos le_rfl _

theorem below_cut (a : ℝ) (x : R) : A.Below a (A.cut a x) := A.cut_idem a x

theorem above_zero (x : R) : A.Above 0 x := A.cut_zero_apply _

theorem above_sub_cut (a : ℝ) (x : R) : A.Above a (x - A.cut a x) := by
  rw [Above, map_sub, cut_idem, sub_self]

section
variable {A}

theorem Below.eq (hx : A.Below a x) : A.cut a x = x := hx

theorem Above.eq (hx : A.Above a x) : A.cut a x = 0 := hx

theorem Below.mono (hx : A.Below a x) (h : a ≤ b) : A.Below b x := by
  rw [Below, ← hx.eq, A.cut_cut_right h]

theorem Above.mono (hx : A.Above a x) (h : b ≤ a) : A.Above b x := by
  rw [Above, ← A.cut_cut_left h, hx.eq, map_zero]

theorem Below.eq_zero (hx : A.Below a x) (ha : a ≤ 0) : x = 0 :=
  hx.eq.symm.trans (A.cut_nonpos ha _)

theorem Below.mul (hx : A.Below a x) (hy : A.Below b y) :
    A.Below (a + b) (x * y) := by
  rcases le_or_gt a 0 with h|ha
  · rw [Below, hx.eq_zero h, zero_mul, map_zero]
  rcases le_or_gt b 0 with h|hb
  · rw [Below, hy.eq_zero h, mul_zero, map_zero]
  exact A.mul_below_pos ha hb hx hy

theorem Above.nonneg (hx : A.Above a x) : A.Above (max a 0) x := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h]
    exact A.above_zero _
  · rw [max_eq_left h]
    exact hx

theorem Above.mul (hx : A.Above a x) (hy : A.Above b y) :
    A.Above (a + b) (x * y) :=
  Above.mono (A.mul_above_nonneg (le_max_right _ _) (le_max_right _ _) hx.nonneg hy.nonneg)
    (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem Above.mul_right (hx : A.Above a x) (y : R) : A.Above a (x * y) := by
  simpa only [add_zero] using hx.mul (A.above_zero y)

theorem Above.mul_left (hx : A.Above a x) (y : R) : A.Above a (y * x) := by
  simpa only [zero_add] using (A.above_zero y).mul hx

end

theorem cut_cut_mul (a : ℝ) (x y : R) : A.cut a (A.cut a x * y) = A.cut a (x * y) := by
  have := ((A.above_sub_cut a x).mul_right y).eq
  rwa [sub_mul, map_sub, sub_eq_zero, eq_comm] at this

theorem cut_mul_cut (a : ℝ) (x y : R) : A.cut a (x * A.cut a y) = A.cut a (x * y) := by
  rw [mul_comm, cut_cut_mul, mul_comm]

theorem cut_mul_cut_cut (a : ℝ) (x y : R) :
    A.cut a (A.cut a x * A.cut a y) = A.cut a (x * y) := by
  rw [cut_cut_mul, cut_mul_cut]

variable {I J L H : Band}

theorem slice_apply (I : Band) (x : R) : A.slice I x = A.cut I.hi x - A.cut I.lo x := rfl

theorem slice_upto (a : ℝ) (ha : 0 < a) : A.slice (.upto a ha) = A.cut a :=
  AddMonoidHom.ext fun x => by simp [slice_apply]

theorem slice_unit : A.slice .unit = A.cut 1 := A.slice_upto _ _

theorem slice_split (h : I.Split L H) (x : R) :
    A.slice I x = A.slice L x + A.slice H x := by
  rw [slice_apply, slice_apply, slice_apply, h.mid, h.hi, h.lo, add_comm, sub_add_sub_cancel]

theorem slice_cut (I : Band) (a : ℝ) (x : R) :
    A.slice I (A.cut a x) = A.cut a (A.slice I x) := by
  rw [slice_apply, slice_apply, map_sub, cut_comm _ I.hi, cut_comm _ I.lo]

theorem slice_comm (I J : Band) (x : R) : A.slice I (A.slice J x) = A.slice J (A.slice I x) := by
  simp only [slice_apply _ J, map_sub, slice_cut]

theorem below_slice (I : Band) (x : R) : A.Below I.hi (A.slice I x) := by
  rw [Below, slice_apply, map_sub, cut_idem, A.cut_cut_right I.lo_le_hi]

theorem above_slice (I : Band) (x : R) : A.Above I.lo (A.slice I x) := by
  rw [Above, slice_apply, map_sub, cut_idem, A.cut_cut_left I.lo_le_hi, sub_self]

theorem mem_part : x ∈ A.part I ↔ A.slice I x = x := Iff.rfl

theorem mem_part_iff : x ∈ A.part I ↔ A.Below I.hi x ∧ A.Above I.lo x := by
  rw [mem_part]
  refine ⟨fun h => ?_, fun ⟨hb, ha⟩ => ?_⟩
  · rw [← h]
    exact ⟨A.below_slice _ _, A.above_slice _ _⟩
  rw [slice_apply, hb.eq, ha.eq, sub_zero]

theorem mem_part_upto (a : ℝ) (ha : 0 < a) : x ∈ A.part (.upto a ha) ↔ A.Below a x := by
  rw [mem_part, slice_upto, Below]

theorem below_of_mem_part (hx : x ∈ A.part I) : A.Below I.hi x := (A.mem_part_iff.mp hx).1
theorem above_of_mem_part (hx : x ∈ A.part I) : A.Above I.lo x := (A.mem_part_iff.mp hx).2

theorem slice_mem_part (I : Band) (x : R) : A.slice I x ∈ A.part I :=
  A.mem_part_iff.mpr ⟨A.below_slice I x, A.above_slice I x⟩

theorem cut_mem_part (a : ℝ) (hx : x ∈ A.part I) : A.cut a x ∈ A.part I := by
  rw [mem_part, slice_cut, A.mem_part.mp hx]

theorem slice_mem_part_of_mem (J : Band) (hx : x ∈ A.part I) :
    A.slice J x ∈ A.part I := by
  rw [mem_part, slice_comm, A.mem_part.mp hx]

theorem part_mono (h : I ≤ J) : A.part I ≤ A.part J :=
  fun _ hx => A.mem_part_iff.mpr
    ⟨(A.below_of_mem_part hx).mono h.2, (A.above_of_mem_part hx).mono h.1⟩

theorem mul_mem_part (hx : x ∈ A.part I) (hy : y ∈ A.part J) : x * y ∈ A.part (I + J) :=
  A.mem_part_iff.mpr
    ⟨(A.below_of_mem_part hx).mul (A.below_of_mem_part hy),
     (A.above_of_mem_part hx).mul (A.above_of_mem_part hy)⟩

theorem slice_slice_right (h : I ≤ J) (x : R) : A.slice J (A.slice I x) = A.slice I x :=
  A.part_mono h (A.slice_mem_part I x)

theorem slice_slice_left (h : I ≤ J) (x : R) : A.slice I (A.slice J x) = A.slice I x :=
  (A.slice_comm _ _ _).trans (A.slice_slice_right h x)

@[simp] theorem slice_idem (I : Band) (x : R) : A.slice I (A.slice I x) = A.slice I x :=
  A.slice_slice_right le_rfl _

theorem slice_zero_of_below (hx : A.Below I.lo x) : A.slice I x = 0 := by
  rw [slice_apply, (hx.mono I.lo_le_hi).eq, hx.eq, sub_self]

theorem slice_zero_of_above (hx : A.Above I.hi x) : A.slice I x = 0 := by
  rw [slice_apply, hx.eq, (hx.mono I.lo_le_hi).eq, sub_self]

theorem zero_of_separated (h : I.hi ≤ J.lo) (hi : x ∈ A.part I) (hj : x ∈ A.part J) :
    x = 0 :=
  (A.mem_part.mp hj).symm.trans (A.slice_zero_of_below ((A.below_of_mem_part hi).mono h))

theorem disjoint_part (h : I.hi ≤ J.lo) : Disjoint (A.part I) (A.part J) :=
  disjoint_iff_inf_le.mpr fun _ hx => AddSubgroup.mem_bot.mpr (A.zero_of_separated h hx.1 hx.2)

theorem part_bot (h : I.lo = I.hi) : A.part I = ⊥ :=
  disjoint_self.mp (A.disjoint_part h.ge)

/-- To analyze a slice of something on I, either it vanishes or one can shrink
the slice to an interval contained in I. -/
theorem slice_shrink (hx : x ∈ A.part I) (J : Band) :
    A.slice J x = 0 ∨ ∃ K ≤ I, K ≤ J ∧ A.slice J x = A.slice K x := by
  have hu := A.below_of_mem_part hx
  have hl := A.above_of_mem_part hx
  rcases le_total I.hi J.lo with h|h
  · exact Or.inl (A.slice_zero_of_below (hu.mono h))
  rcases le_total J.hi I.lo with h'|h'
  · exact Or.inl (A.slice_zero_of_above (hl.mono h'))
  right
  let K : Band :=
    ⟨max I.lo J.lo, min I.hi J.hi,
      I.lo_nonneg.trans (le_max_left _ _),
      max_le (le_min I.lo_le_hi h') (le_min h J.lo_le_hi), lt_min I.hi_pos J.hi_pos⟩
  refine ⟨K, ⟨le_max_left .., min_le_left ..⟩, ⟨le_max_right .., min_le_right ..⟩, ?_⟩
  simp only [slice_apply, K]
  congr 1
  · rw [min_comm, ← cut_cut, hu.eq]
  · rcases le_total J.lo I.lo with h''|h''
    · rw [max_eq_left h'', (hl.mono h'').eq, hl.eq]
    · rw [max_eq_right h'']

theorem static_zero : A.Static 0 := by
  intro a y; rw [zero_mul, zero_mul, map_zero]

theorem static_one : A.Static 1 := by
  intro a y; rw [one_mul, one_mul]

section
variable {A}

theorem Static.below (hx : A.Static x) (ha : 0 < a) : A.Below a x := by
  simpa only [Below, A.cut_one ha, mul_one] using hx a 1

theorem Static.slice_mul (hx : A.Static x) (I : Band) (y : R) :
    A.slice I (x * y) = x * A.slice I y := by
  rw [slice_apply, hx, hx, slice_apply, mul_sub]

theorem Static.mul_mem_part (hx : A.Static x) (hy : y ∈ A.part I) :
    x * y ∈ A.part I := by
  rw [mem_part, hx.slice_mul, A.mem_part.mp hy]

theorem Static.add (hx : A.Static x) (hy : A.Static y) : A.Static (x + y) := by
  intro a z; rw [add_mul, add_mul, map_add, hx, hy]

theorem Static.neg (hx : A.Static x) : A.Static (-x) := by
  intro a z; rw [neg_mul, neg_mul, map_neg, hx]

theorem Static.mul (hx : A.Static x) (hy : A.Static y) : A.Static (x * y) := by
  intro a z; rw [mul_assoc, hx, hy, mul_assoc]

end

def static : Subring R where
  carrier := {x | A.Static x}
  zero_mem' := A.static_zero
  one_mem' := A.static_one
  add_mem' := Static.add
  neg_mem' := Static.neg
  mul_mem' := Static.mul

theorem mem_static : x ∈ A.static ↔ A.Static x := Iff.rfl

end Spectrum

namespace Budget

variable {U : Type} [AddCommGroup U] [Lattice U] (B : Budget R U)
variable {x y : R} {I J L H : Band} {p q : U}

theorem box_mono (hp : p ≤ q) : B.box p ≤ B.box q :=
  inf_eq_left.mp (by rw [← box_inf, inf_eq_left.mpr hp])

theorem slice_mem (I : Band) (hx : x ∈ B.box p) : B.slice I x ∈ B.box p :=
  (B.box p).sub_mem (B.cut_mem I.hi hx) (B.cut_mem I.lo hx)

theorem mem_wire : x ∈ B.wire I p ↔ x ∈ B.part I ∧ x ∈ B.box p := Iff.rfl

theorem wire_le_part (I : Band) (p : U) : B.wire I p ≤ B.part I := inf_le_left

theorem wire_le_box (I : Band) (p : U) : B.wire I p ≤ B.box p := inf_le_right

theorem wire_mono (h : I ≤ J) (hp : p ≤ q) : B.wire I p ≤ B.wire J q :=
  inf_le_inf (B.part_mono h) (B.box_mono hp)

theorem wire_inf (I : Band) (p q : U) : B.wire I (p ⊓ q) = B.wire I p ⊓ B.wire I q := by
  simp only [wire, box_inf]
  rw [inf_inf_inf_comm, inf_idem]

theorem wire_bot (h : I.lo = I.hi) (p : U) : B.wire I p = ⊥ := by
  rw [wire, B.part_bot h, bot_inf_eq]

theorem slice_mem_wire (I : Band) (hx : x ∈ B.box p) : B.slice I x ∈ B.wire I p :=
  ⟨B.slice_mem_part I x, B.slice_mem I hx⟩

theorem cut_mem_wire (a : ℝ) (hx : x ∈ B.wire I p) : B.cut a x ∈ B.wire I p :=
  ⟨B.cut_mem_part a hx.1, B.cut_mem a hx.2⟩

theorem mul_mem_wire (hx : x ∈ B.wire I p) (hy : y ∈ B.wire J q) :
    x * y ∈ B.wire (I + J) (p + q) :=
  ⟨B.mul_mem_part hx.1 hy.1, B.mul_mem hx.2 hy.2⟩

theorem static_mul_mem_wire (hx : B.Static x) (hx' : x ∈ B.box p) (hy : y ∈ B.wire I q) :
    x * y ∈ B.wire I (p + q) :=
  ⟨hx.mul_mem_part hy.1, B.mul_mem hx' hy.2⟩

theorem disjoint_wire (h : I.hi ≤ J.lo) (p q : U) : Disjoint (B.wire I p) (B.wire J q) :=
  (B.disjoint_part h).mono (B.wire_le_part I p) (B.wire_le_part J q)

theorem wire_split (h : I.Split L H) (p : U) : B.wire I p = B.wire L p ⊔ B.wire H p := by
  refine le_antisymm ?_ (sup_le (B.wire_mono h.left le_rfl) (B.wire_mono h.right le_rfl))
  intro x hx
  rw [← B.mem_part.mp hx.1, B.slice_split h]
  exact AddSubgroup.add_mem_sup (B.slice_mem_wire _ hx.2) (B.slice_mem_wire _ hx.2)

end Budget

end OAI.NumberTheory.Langlands.BlochKato.TP
