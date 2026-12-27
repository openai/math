module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide

/-!
# Studio decoding

Specify paths from actual cohomology of slots in a studio back
to the wide-system object. This will not depend on extra choices
such as a refined lift, but may depend on the cabin. (Accordingly,
one should always choose a common cabin before a calculation.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin

open SharedCat P2 P4

variable {C : Context} (b : Cabin C) (M : FAb)

/-- Coefficient studio. -/
abbrev X : Sh b.I b.T (Curr C) := C.R.studio M.obj b.phys

lemma frame : IsFrame 0 0 FrameRule (RΓ (b.X M)) :=
  C.R.studio_frame _ _

lemma isSheaf : ((atlas Pole).rays b.I Seam).IsSheaf (b.X M) :=
  C.R.studio_isSheaf _ _

abbrev change {M N : FAb} (f : M ⟶ N) : b.X M ⟶ b.X N :=
  C.R.studioMap b.phys f.hom

abbrev Y (a : Spokes) := QSlot (b.X M) (b.spokes a)

/-- Sections of a slot in the studio. -/
abbrev val (x : Folio b.T) := x.val (b.X M)

/-- Canonical comparison for comparable folios. -/
abbrev res {x y : Folio b.T} (h : x ≤ y) : b.val M x ⟶ b.val M y :=
  Folio.restrict (b.X M) h

/-- Regular and marked decodings. -/
structure Decoder where
  rectangle {D : Sheet C} (h : b.Room D) (M : FAb) :
    b.val M (b.cover D) ≅ D.W.obj M.obj
  transmit {D : Sheet C} {a : Spokes} (h : b.Covers D a)
    (M : FAb) (o : Ceiling) :
      b.val M (b.upper D a o) ⟶ (D.wide a M).total
  window {D : Sheet C} {a : Spokes} (h : b.Covers D a)
    (M : FAb) (v : Place ℚ) (k l : ℝ) :
      b.val M (b.slice D a v k l) ≅ ((D.wide a M).band v).B k l

/-! Elementary restriction shapes. -/

variable {b M} {D : Sheet C} {a : Spokes}

abbrev Decoder.straight (δ : b.Decoder) (h : b.Covers D a) (M : FAb) :
    b.val M (b.page D a) ⟶ (D.wide a M).total :=
  b.res M (b.page_le_upper D a) ≫ δ.transmit h M 0

variable (b M)

/-- Every cut defining the source slot kills the target slot. -/
def Receives (a a' : Spokes) : Prop :=
  ∀ p ∈ b.spokes a, QSlot.Killed (b.Y M a') p

variable {b M} {E : Sheet C} {a' : Spokes} {o o' : Ceiling}

abbrev Receives.upper (h : b.Receives M a a')
    (e : b.top D a o ≤ b.top E a' o') :
    Folio.Sends (b.X M) (b.upper D a o) (b.upper E a' o') :=
  Folio.sends_res _ e h

abbrev Receives.page (h : b.Receives M a a') (d : D ≤ E) :
    Folio.Sends (b.X M) (b.page D a) (b.page E a') :=
  Folio.sends_res _ (b.rect_mono d) h

/-- Marked slot. -/
abbrev Marked (b : Cabin C) (M) (a : Spokes) (v) (t) :=
  QSlot (b.X M) (b.stamp a (mark v t) :: b.spokes a)

/-- Criterion for a marked restriction: top increases and the old mark
plus the increase kills the target marked slot. (One also needs
`Receives`.) -/
structure Reads (b : Cabin C) (M) (D E : Sheet C) (a a' : Spokes)
    (v : Place ℚ) (k l k' l' : ℝ) : Prop where
  le : (b.slice D a v k l).d ≤ (b.slice E a' v k' l').d
  killed : QSlot.Killed (b.Marked M a' v (l'-k'))
    (b.stamp a (mark v (l-k)) + ⟨_,sub_nonneg.mpr le⟩)

variable {v : Place ℚ} {k l k' l' : ℝ}

lemma Receives.marked (h : b.Receives M a a') (ep : b.top D a o ≤ b.top E a' o')
    {p p' : Cut Pole}
    (hk : QSlot.Killed (QSlot (b.X M) (b.stamp a' p' :: b.spokes a'))
      (b.stamp a p + ⟨_,sub_nonneg.mpr ep⟩)) :
    Folio.Sends (b.X M) (b.marked D a o p) (b.marked E a' o' p') := by
  apply Folio.sends_of_killed _ ep
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact hk
  exact ((h q hq).mono
    (show q.1 ≤ q.1 + _ from le_add_of_nonneg_right (sub_nonneg.mpr ep))).of_epi (G := QSlot (b.Y M a') [b.stamp a' p'])
      (QSlot.π (b.Y M a') [b.stamp a' p'])

lemma Reads.sends (h : b.Reads M D E a a' v k l k' l')
    (u : b.Receives M a a') :
    Folio.Sends (b.X M) (b.slice D a v k l) (b.slice E a' v k' l') :=
  u.marked h.le h.killed

variable (b M)

lemma reads_of_both
    (h : b.top D a (Finsupp.single v (-k)) ≤ b.top E a' (Finsupp.single v (-k')))
    (hl : b.top D a (Finsupp.single v (-max k l)) ≤
      b.top E a' (Finsupp.single v (-max k' l'))) :
    b.Reads M D E a a' v k l k' l' := by
  refine ⟨h,(QSlot.killed _ List.mem_cons_self).mono ?_⟩
  rw [← slice_bottom,← slice_bottom] at hl
  change (b.stamp a' _).val ≤ (b.stamp a _).val + (_ - _)
  rw [← sub_le_iff_le_add', le_sub_iff_add_le, add_comm,
    ← add_sub_assoc, ← sub_add_eq_add_sub, ← le_sub_iff_add_le]
  exact hl

lemma reads_same (d : D ≤ E) (r : a.root = a'.root)
    (v : Place ℚ) (hk : k' ≤ k) (hl : l' ≤ l) :
    b.Reads M D E a a' v k l k' l' :=
  b.reads_of_both M
    (b.top_mono _ _ d r (Finsupp.single_le_single.mpr (neg_le_neg hk)))
    (b.top_mono _ _ d r (Finsupp.single_le_single.mpr (neg_le_neg (max_le_max hk hl))))

lemma receives_refl (a) : b.Receives M a a :=
  fun _ hp => QSlot.killed _ hp

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
