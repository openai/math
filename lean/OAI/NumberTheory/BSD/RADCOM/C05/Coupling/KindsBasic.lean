module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Basic API for two kinds

* `part`, `Mono`: sets and predicates
* arithmetic on widths, rays, grades
* closed domains
* relation with standard axes domains, especially on sets of a single kind
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Kinds

open scoped Quaternion

variable {k : Kinds} {s t : Finset ℕ} {c d : Bool} {i : ℕ}

/-! ## Sets of axes -/

@[simp]
theorem mem_part : i ∈ k.part c s ↔ i ∈ s ∧ k i = c := Finset.mem_filter

theorem part_subset (k : Kinds) (c : Bool) (s : Finset ℕ) : k.part c s ⊆ s :=
  fun _ hi => (mem_part.mp hi).1

theorem kind_of_mem_part (hi : i ∈ k.part c s) : k i = c := (mem_part.mp hi).2

theorem part_mono (k : Kinds) (c : Bool) : Monotone (k.part c) :=
  fun _ _ h _ hi => mem_part.mpr ⟨h (mem_part.mp hi).1, (mem_part.mp hi).2⟩

variable (k c s)

theorem mono_part : k.Mono c (k.part c s) :=
  fun _ hi => kind_of_mem_part hi

@[simp]
theorem part_empty : k.part c ∅ = ∅ := by ext; simp

@[simp]
theorem part_union (s t : Finset ℕ) : k.part c (s ∪ t) = k.part c s ∪ k.part c t := by
  ext; simp only [mem_part, Finset.mem_union, or_and_right]

theorem part_union_part : k.part false s ∪ k.part true s = s := by
  ext i
  cases h : k i <;> simp [h]

variable {k c s}

theorem Mono.subset (hs : k.Mono c s) (h : t ⊆ s) : k.Mono c t :=
  fun _ hi => hs (h hi)

theorem Mono.union (hs : k.Mono c s) (ht : k.Mono c t) : k.Mono c (s ∪ t) :=
  fun _ hi => (Finset.mem_union.mp hi).elim (fun h => hs h) (fun h => ht h)

theorem Mono.disjoint (hs : k.Mono c s) (ht : k.Mono d t) (h : c ≠ d) :
    Disjoint s t :=
  Finset.disjoint_left.mpr fun _ hi hj => h ((hs hi).symm.trans (ht hj))

theorem Mono.part_eq_self (hs : k.Mono c s) : k.part c s = s :=
  Finset.Subset.antisymm (part_subset ..) fun _ hi => mem_part.mpr ⟨hi, hs hi⟩

theorem Mono.part_eq_empty (hs : k.Mono c s) (h : d ≠ c) : k.part d s = ∅ := by
  ext
  simp only [mem_part, Finset.notMem_empty, iff_false, not_and]
  exact fun hi hj => h (hj.symm.trans (hs hi))

@[simp] theorem mono_empty : k.Mono c ∅ := by simp [Mono]
@[simp] theorem mono_singleton : k.Mono c {i} ↔ k i = c := by simp [Mono]

theorem Mono.insert (hs : k.Mono c s) (hi : k i = c) : k.Mono c (insert i s) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hi
  · exact hs hj

theorem disjoint_part (k : Kinds) (h : c ≠ d) (s t : Finset ℕ) :
    Disjoint (k.part c s) (k.part d t) :=
  (mono_part ..).disjoint (mono_part ..) h

/-! ## Widths -/

variable {rw : Bool} {A B : HMat ℕ}

theorem Width.entries (h : k.Width rw A) : A.EntriesIn (WallDom.field rw) := h.mem

theorem Width.ofRat (rw : Bool) (h : k.Width false A) : k.Width rw A :=
  h.mono fun _ => qRat_le _

theorem Width.real (h : k.Width rw A) : k.Width true A := by
  cases rw
  · exact h.ofRat _
  · exact h

private theorem scalar_mem {r : ℝ} (hr : WallDom.scalar rw r) : (r : ℍ) ∈ WallDom.field rw := by
  cases rw
  · obtain ⟨q, rfl⟩ := hr
    exact mem_qRat.mpr ⟨q, (qcoe_ratCast q).symm⟩
  · exact coe_mem_qReal r

theorem Width.smul_scalar (h : k.Width rw A) {r : ℝ} (hr : WallDom.scalar rw r) :
    k.Width rw (r • A) :=
  h.smul_of_mem fun _ => scalar_mem hr

namespace Valid

theorem entries (h : k.Valid s rw A) : A.EntriesIn (WallDom.field rw) := h.width.entries

theorem mono (h : k.Valid s rw A) (hst : s ⊆ t) : k.Valid t rw A := ⟨h.on.mono hst, h.width⟩

theorem ofRat (rw : Bool) (h : k.Valid s false A) : k.Valid s rw A :=
  ⟨h.on, h.width.ofRat _⟩

theorem real (h : k.Valid s rw A) : k.Valid s true A :=
  ⟨h.on, h.width.real⟩

theorem real_entries (h : k.Valid s rw A) : A.EntriesIn qReal := h.real.entries

theorem axes (h : k.Valid s rw A) : (WallDom.axes s rw).Valid A := ⟨h.on, h.entries⟩

theorem zero : k.Valid s rw 0 := ⟨by simp, .zero⟩

theorem diagId : k.Valid s rw (.diagId s) := ⟨by simp, .diagId s⟩

theorem add (h : k.Valid s rw A) (g : k.Valid s rw B) : k.Valid s rw (A + B) :=
  ⟨h.on.add g.on, h.width.add g.width⟩

theorem neg (h : k.Valid s rw A) : k.Valid s rw (-A) := ⟨h.on.neg, h.width.neg⟩

theorem sub (h : k.Valid s rw A) (g : k.Valid s rw B) : k.Valid s rw (A - B) :=
  ⟨h.on.sub g.on, h.width.sub g.width⟩

theorem add_union (h : k.Valid s rw A) (g : k.Valid t rw B) :
    k.Valid (s ∪ t) rw (A + B) :=
  (h.mono Finset.subset_union_left).add (g.mono Finset.subset_union_right)

theorem smul (h : k.Valid s rw A) {r} (hr : WallDom.scalar rw r) : k.Valid s rw (r • A) :=
  ⟨h.on.smul _, h.width.smul_scalar hr⟩

theorem real_smul (h : k.Valid s true A) (r : ℝ) : k.Valid s true (r • A) :=
  h.smul trivial

theorem rat_smul (h : k.Valid s rw A) (r : ℚ) : k.Valid s rw (r • A) :=
  ⟨h.on.rat_smul _, h.width.rat_smul _⟩

theorem zsmul (h : k.Valid s rw A) (n : ℤ) : k.Valid s rw (n • A) := by
  simpa only [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] using h.rat_smul (n : ℚ)

theorem nsmul (h : k.Valid s rw A) (n : ℕ) : k.Valid s rw (n • A) := by
  simpa only [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] using h.rat_smul (n : ℚ)

theorem sum {ι : Type*} {f : ι → HMat ℕ} {I : Finset ι} (h : ∀ i ∈ I, k.Valid s rw (f i)) :
    k.Valid s rw (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Valid

theorem Mono.valid (hs : k.Mono c s) (h : (WallDom.axes s rw).Valid A) : k.Valid s rw A :=
  ⟨h.1, ⟨fun _ _ nz => (hs (h.1.rows nz)).trans (hs (h.1.cols nz)).symm, h.2⟩⟩

/-! ## Rays -/

variable {v : QRow ℕ}

theorem Ray.entries (h : k.Ray v) : v.EntriesIn qRat := by
  obtain ⟨c, hc⟩ := h.2
  exact hc.mem

theorem Ray.ne (h : k.Ray v) : v ≠ 0 := h.1

theorem Ray.sq (h : k.Ray v) : k.Width false v.sq := by
  obtain ⟨_, hc⟩ := h.2
  exact hc.sq

theorem Ray.unitRow : k.Ray (QMat.unitRow i) :=
  ⟨norm_ne_zero_iff.mp (by simp), _, .unitRow _⟩

theorem RayOn.unitRow (hi : i ∈ s) : k.RayOn s (QMat.unitRow i) :=
  ⟨QMat.cols_unitRow hi, .unitRow⟩

theorem RayOn.mono (h : k.RayOn s v) (hst : s ⊆ t) : k.RayOn t v :=
  ⟨h.cols.mono hst, h.ray⟩

theorem RayOn.ne (h : k.RayOn s v) : v ≠ 0 := h.ray.ne

theorem RayOn.entries (h : k.RayOn s v) : v.EntriesIn qRat := h.ray.entries

theorem RayOn.axes (rw : Bool) (h : k.RayOn s v) : (WallDom.axes s rw).Ray v :=
  ⟨h.cols, h.entries, h.ne⟩

theorem RayOn.sq (h : k.RayOn s v) : k.Valid s false v.sq :=
  ⟨h.cols.sq, h.ray.sq⟩

theorem Mono.rayOn (hs : k.Mono c s) (h : (WallDom.axes s rw).Ray v) : k.RayOn s v :=
  ⟨h.1, h.2.2, c, fun _ _ nz => (hs (h.1 nz)).symm, h.2.1⟩

/-! ## Wall domains -/

theorem dom_closed (k : Kinds) (s : Finset ℕ) (rw : Bool) : (k.dom s rw).Closed where
  rat h := by
    cases rw
    · exact h
    · trivial
  add := by
    cases rw
    · exact RatReal.add
    · intros; trivial
  neg := by
    cases rw
    · exact RatReal.neg
    · intros; trivial
  step' ha hv ht := ha.add ((hv.sq.ofRat rw).smul ht)

theorem dom_mono (k : Kinds) (rw : Bool) (hst : s ⊆ t) : k.dom s rw ≤ k.dom t rw where
  valid h := h.mono hst
  ray h := h.mono hst
  scalar := id

theorem dom_le_axes (k : Kinds) (s : Finset ℕ) (rw : Bool) :
    k.dom s rw ≤ WallDom.axes s rw where
  valid h := h.axes
  ray h := h.axes rw
  scalar := id

theorem dom_rat_le (k : Kinds) (s : Finset ℕ) (rw : Bool) :
    k.dom s false ≤ k.dom s rw where
  valid h := h.ofRat rw
  ray := id
  scalar h := (dom_closed ..).rat h

theorem dom_le_real (k : Kinds) (s : Finset ℕ) (rw : Bool) :
    k.dom s rw ≤ k.dom s true where
  valid h := h.real
  ray := id
  scalar _ := trivial

theorem Mono.dom_eq (rw : Bool) (hs : k.Mono c s) : k.dom s rw = WallDom.axes s rw := by
  have ha : (k.dom s rw).Valid = (WallDom.axes s rw).Valid := by
    funext A
    exact propext ⟨fun h => h.axes, hs.valid⟩
  have hb : (k.dom s rw).Ray = (WallDom.axes s rw).Ray := by
    funext v
    exact propext ⟨fun h => h.axes _, hs.rayOn⟩
  unfold dom WallDom.axes
  exact WallDom.mk.injEq .. |>.mpr ⟨ha, hb, rfl⟩

variable {J : Type} {p : Wall J}

theorem valid_wt (h : (k.dom s rw).Step p) : k.Valid s rw p.wt :=
  (h.ray.sq.ofRat rw).smul h.scalar

theorem Valid.add_wt (h : k.Valid s rw A) (hp : (k.dom s rw).Step p) :
    k.Valid s rw (A + p.wt) := h.add (valid_wt hp)

theorem Valid.sub_wt (h : k.Valid s rw A) (hp : (k.dom s rw).Step p) :
    k.Valid s rw (A - p.wt) := h.sub (valid_wt hp)

/-! ## Marker grades -/

variable {H G : HMat ℕ}

namespace Mark

theorem kind' (h : k.Mark H) {i j} (nz : H i j ≠ 0) : k i = true := by
  exact h.kind (i := j) (by rwa [← H.star_apply, Ne, star_eq_zero])

theorem width (h : k.Mark H) : k.Width false H :=
  ⟨fun _ _ nz => (h.kind' nz).trans (h.kind nz).symm, h.entries⟩

private theorem iff_graded :
    k.Mark H ↔ H.mat.Graded (fun _ => qRat) (fun _ => true) k :=
  ⟨fun h => ⟨fun _ _ nz => (h.kind nz).symm, h.entries⟩,
   fun h => ⟨h.mem, fun _ _ nz => (h.color nz).symm⟩⟩

theorem zero : k.Mark 0 := iff_graded.mpr .zero

theorem add (h : k.Mark H) (g : k.Mark G) : k.Mark (H + G) :=
  iff_graded.mpr ((iff_graded.mp h).add (iff_graded.mp g))

theorem neg (h : k.Mark H) : k.Mark (-H) := iff_graded.mpr (iff_graded.mp h).neg

theorem sub (h : k.Mark H) (g : k.Mark G) : k.Mark (H - G) :=
  iff_graded.mpr ((iff_graded.mp h).sub (iff_graded.mp g))

theorem rat_smul (h : k.Mark H) (r : ℚ) : k.Mark (r • H) :=
  iff_graded.mpr ((iff_graded.mp h).rat_smul r)

end Mark

namespace Allows

theorem entries (h : k.Allows s H) : H.EntriesIn qRat := h.mark.entries

theorem valid (rw : Bool) (h : k.Allows s H) : k.Valid s rw H :=
  ⟨h.on, h.mark.width.ofRat rw⟩

theorem mono (h : k.Allows s H) (hst : s ⊆ t) : k.Allows t H :=
  ⟨h.on.mono hst, h.mark⟩

theorem part (h : k.Allows s H) : k.Allows (k.part true s) H :=
  ⟨⟨fun _ _ nz => mem_part.mpr ⟨h.on.rows nz, h.mark.kind' nz⟩,
    fun _ _ nz => mem_part.mpr ⟨h.on.cols nz, h.mark.kind nz⟩⟩, h.mark⟩

theorem zero : k.Allows s 0 := ⟨by simp, .zero⟩

theorem add (h : k.Allows s H) (g : k.Allows s G) : k.Allows s (H + G) :=
  ⟨h.on.add g.on, h.mark.add g.mark⟩

theorem neg (h : k.Allows s H) : k.Allows s (-H) := ⟨h.on.neg, h.mark.neg⟩

theorem sub (h : k.Allows s H) (g : k.Allows s G) : k.Allows s (H - G) :=
  ⟨h.on.sub g.on, h.mark.sub g.mark⟩

theorem rat_smul (h : k.Allows s H) (r : ℚ) : k.Allows s (r • H) :=
  ⟨h.on.rat_smul r, h.mark.rat_smul r⟩

theorem axes (h : k.Allows s H) : (WallDom.rat s).Valid H := ⟨h.on, h.entries⟩

end Allows

theorem Valid.add_mark (h : k.Valid s rw A) (g : k.Allows s H) :
    k.Valid s rw (A + H) := h.add (g.valid rw)

theorem Valid.sub_mark (h : k.Valid s rw A) (g : k.Allows s H) :
    k.Valid s rw (A - H) := h.sub (g.valid rw)

theorem Mono.allows (hs : k.Mono true s) (h : (WallDom.rat s).Valid H) : k.Allows s H :=
  ⟨h.1, h.2, fun _ _ nz => hs (h.1.cols nz)⟩

theorem Mono.allows_eq (hs : k.Mono true s) : k.Allows s = (WallDom.rat s).Valid :=
  funext fun _ => propext ⟨Allows.axes, hs.allows⟩

theorem allows_eq (k : Kinds) (s : Finset ℕ) :
    k.Allows s = (WallDom.rat (k.part true s)).Valid := by
  rw [← (mono_part ..).allows_eq]
  exact funext fun _ => propext ⟨Allows.part, fun h => h.mono (part_subset ..)⟩

theorem allows_congr (h : k.part true s = k.part true t) :
    k.Allows s = k.Allows t := by
  rw [allows_eq, allows_eq, h]

@[simp]
theorem valid_empty : k.Valid ∅ rw A ↔ A = 0 := by
  constructor
  · intro h
    apply HMat.ext_apply
    intro i j
    change A i j = 0
    exact h.on.rows.eq_zero (by simp) j
  · rintro rfl; exact .zero

@[simp]
theorem allows_empty : k.Allows ∅ H ↔ H = 0 :=
  ⟨fun h => valid_empty.mp (h.valid false), by rintro rfl; exact .zero⟩

theorem Mono.allows_iff (hs : k.Mono false s) : k.Allows s H ↔ H = 0 := by
  rw [allows_congr (t := ∅) (by rw [part_empty, hs.part_eq_empty (by decide)]), allows_empty]

end OAI.NumberTheory.BSD.RADCOM.C05.Kinds
