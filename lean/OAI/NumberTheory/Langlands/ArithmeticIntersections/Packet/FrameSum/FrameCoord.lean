module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutFinite

/-!
# Coordinates and zip
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace FrameSum

open Pt Cut
open Finset hiding Nonempty
variable {S : PP Mat}
variable {κ : Type} {F F' F'' : FrameSum S κ}
    {I I' I'' : Ivl S} {J J' J'' : κ → Ivl S}
    {X Y R T : κ → Cut S} {A B : Cut S}
    {x y : Pt S} {u v : κ → Pt S}

/-- Coordinates of a point representing an element in the sum object. -/
def Coord (F : FrameSum S κ) (x : Pt S) (u : κ → Pt S) : Prop :=
  ∀ i, pair x (u i) ∈ F.proj i

theorem coord_zero (F : FrameSum S κ) : F.Coord 0 0 :=
  fun _ => pair_zero_mem _

theorem Coord.add (a : F.Coord x u) (b : F.Coord y v) :
    F.Coord (x+y) (u+v) :=
  fun i => pair_add_mem (a i) (b i)

theorem Coord.sub (a : F.Coord x u) (b : F.Coord y v) :
    F.Coord (x-y) (u-v) :=
  fun i => pair_sub_mem (a i) (b i)

theorem Coord.neg (a : F.Coord x u) : F.Coord (-x) (-u) :=
  fun i => pair_neg_mem (a i)

namespace Good

variable [Fintype κ]
variable (h : F.Good I J) (h' : F'.Good I' J') (h'' : F''.Good I'' J'')
include h

theorem ker_inc (i) : (F.inc i).ker = (J i).lo :=
  (h.inc_hom i).rel.ker_of_inverse (h.inc_proj i)

theorem ran_proj (i) : (F.proj i).ran = (J i).hi :=
  (h.proj_hom i).rel.ran_of_inverse (h.inc_proj i)

theorem exists_coord (hx : x ∈ I.hi) : ∃ u, F.Coord x u := by
  choose u hu using fun i => (h.proj_hom i).exists_output hx
  exact ⟨u, hu⟩

theorem coord_hi (a : F.Coord x u) (i) : u i ∈ (J i).hi :=
  (h.proj_hom i).rel.ran_le (mem_ran_of (a i))

theorem coord_unique (a : F.Coord x u) (b : F.Coord x v) (i) :
    u i - v i ∈ (J i).lo :=
  (h.proj_hom i).sub_mem (a i) (b i)

theorem coord_inc [DecidableEq κ] {i} (hy : pair x y ∈ F.inc i) :
    F.Coord y (fun j => if i = j then x else 0) := by
  intro j
  have hx := (h.inc_hom i).rel.dom_le (mem_dom_of hy)
  have mem : pair x (if i = j then x else 0) ∈ F.inc i ≫ₖ F.proj j := by
    split
    · next e => subst j; rw [h.inc_proj, Ivl.pair_mem_ident]; exact ⟨hx, by simp⟩
    · next e => rw [h.inc_proj_ne e]; exact ⟨hx, zero_mem _⟩
  obtain ⟨y', hy', z⟩ := pair_mem_seq.mp mem
  exact of_sub_mem_ker z ((h.proj_hom j).rel.lo_le_ker ((h.inc_hom i).sub_mem hy hy'))

theorem coord_sum (e : ∀ i, pair (u i) (v i) ∈ F.inc i) :
    F.Coord (∑ i, v i) u := by
  classical
  intro i
  rw [← show ∑ j, (if j = i then u j else 0) = u i by simp]
  exact pair_sum_mem fun j _ => h.coord_inc (e j) i

theorem exists_coord_of_hi (e : ∀ i, u i ∈ (J i).hi) : ∃ x, F.Coord x u := by
  choose v hv using fun i => (h.inc_hom i).exists_output (e i)
  exact ⟨_, h.coord_sum hv⟩

variable [Nonempty κ]

theorem hi_of_coord (a : F.Coord x u) : x ∈ I.hi := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact (h.proj_hom i).rel.dom_le (mem_dom_of (a i))

theorem coord_decomp (a : F.Coord x u) :
    ∃ v : κ → Pt S, (∀ i, pair (u i) (v i) ∈ F.inc i) ∧ ∑ i, v i = x := by
  have hx := h.hi_of_coord a
  rw [← h.full] at hx
  obtain ⟨v, hv, rfl⟩ := mem_univ_sup.mp hx
  choose w hw using fun i => mem_ran.mp (hv i)
  exact ⟨v, fun i => of_sub_mem_ker (hw i)
    ((h.inc_hom i).rel.lo_le_ker (h.coord_unique a (h.coord_sum hw) i)), rfl⟩

theorem coord_unique_left (a : F.Coord x u) (b : F.Coord y u) : x - y ∈ I.lo := by
  obtain ⟨v, hv, e⟩ := h.coord_decomp (a.sub b)
  rw [sub_self] at hv
  rw [← e]
  exact Cut.sum_mem fun i _ => by rw [← (h.inc_hom i).mulVal]; exact hv i

omit [Nonempty κ] in
theorem ext_sub {A B : Cut S} (a : I.Has A) (b : I.Has B)
    (e : ∀ x u, F.Coord x u → (x ∈ A ↔ x ∈ B)) : A = B := by
  refine Cut.ext fun x => ?_
  by_cases hx : x ∈ I.hi
  · obtain ⟨u, hu⟩ := h.exists_coord hx
    exact e x u hu
  · exact ⟨fun m => (hx (a.2 m)).elim, fun m => (hx (b.2 m)).elim⟩

include h' in
omit [Nonempty κ] in
theorem ext_rel (a : A.Rel I I') (b : B.Rel I I')
    (e : ∀ x u y v, F.Coord x u → F'.Coord y v → (pair x y ∈ A ↔ pair x y ∈ B)) :
    A = B := by
  refine ext_pair fun x y => ?_
  by_cases hm : pair x y ∈ I.hi.prod I'.hi
  · obtain ⟨u, hu⟩ := h.exists_coord hm.1
    obtain ⟨v, hv⟩ := h'.exists_coord hm.2
    exact e x u y v hu hv
  · exact ⟨fun m => (hm (a.2 m)).elim, fun m => (hm (b.2 m)).elim⟩

/-! ## Zipped subobjects -/

theorem has_zip (X) : I.Has (F.zip X) :=
  Ivl.has_univ_sup fun i => (h.inc_hom i).rel.has_image _

theorem zip_lo : F.zip (fun i => (J i).lo) = I.lo := by
  unfold zip
  rw [show (fun i => (F.inc i).image (J i).lo) = (fun _ => I.lo)
    from funext fun i => (h.inc_hom i).image_lo]
  exact sup_const univ_nonempty _

omit [Nonempty κ] in
theorem zip_hi : F.zip (fun i => (J i).hi) = I.hi := by
  unfold zip
  rw [show (fun i => (F.inc i).image (J i).hi) = (fun i => (F.inc i).ran)
    from funext fun i => (h.inc_hom i).rel.image_hi, h.full]

theorem mem_zip (hx : ∀ i, (J i).Has (X i)) (a : F.Coord x u) :
    x ∈ F.zip X ↔ ∀ i, u i ∈ X i := by
  unfold zip
  rw [mem_univ_sup]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    choose w hw ew using fun i => mem_image.mp (hv i)
    simpa only [sub_add_cancel] using add_mem
      ((hx i).1 (h.coord_unique a (h.coord_sum ew) i)) (hw i)
  · intro hu
    obtain ⟨v, hv, e⟩ := h.coord_decomp a
    exact ⟨v, fun i => ⟨_, hu i, hv i⟩, e⟩

include h' in
theorem rel_zipRel (R) : (F.zipRel F' R).Rel I I' := by
  refine rel_univ_sup fun i => ?_
  apply Rel.mk
  · rw [seq_assoc, dom_seq, rev_rev]; exact ((h.inc_hom i).rel.has_image _).2
  · rw [ran_seq]; exact ((h'.inc_hom i).rel.has_image _).2
  · rw [seq_assoc, ker_seq, rev_rev]; exact ((h.inc_hom i).rel.has_image _).1
  · rw [mulVal_seq]; exact ((h'.inc_hom i).rel.has_image _).1

include h' in
theorem mem_zipRel (hr : ∀ i, (R i).Rel (J i) (J' i))
    (a : F.Coord x u) (b : F'.Coord y v) :
    pair x y ∈ F.zipRel F' R ↔ ∀ i, pair (u i) (v i) ∈ R i := by
  unfold zipRel
  rw [pair_mem_univ_sup]
  constructor
  · rintro ⟨s, t, e, rfl, rfl⟩ i
    choose w hw ew using fun i => pair_mem_seq.mp (e i)
    choose z hz ez using fun i => pair_mem_seq.mp (hw i)
    simp only [pair_mem_rev] at hz
    exact of_sub_mem_mulVal
      (of_sub_mem_ker (ez i) ((hr i).lo_le_ker (h.coord_unique a (h.coord_sum hz) i)))
      ((hr i).lo_le_mulVal (h'.coord_unique b (h'.coord_sum ew) i))

  · intro huv
    obtain ⟨s, hs, es⟩ := h.coord_decomp a
    obtain ⟨t, ht, et⟩ := h'.coord_decomp b
    exact ⟨s, t, fun i => ⟨_, ⟨_, hs i, huv i⟩, ht i⟩, es, et⟩

end Good

variable [Fintype κ] (F F' : FrameSum S κ)

theorem zip_mono (h : ∀ i, X i ≤ Y i) : F.zip X ≤ F.zip Y :=
  Finset.sup_mono_fun fun i _ => image_mono_right (h i)

theorem zipRel_mono (h : ∀ i, R i ≤ T i) : F.zipRel F' R ≤ F.zipRel F' T :=
  Finset.sup_mono_fun fun i _ => seq_mono (seq_mono le_rfl (h i)) le_rfl

theorem le_zip (X : κ → Cut S) (i) : (F.inc i).image (X i) ≤ F.zip X :=
  Finset.le_sup (f := fun i => (F.inc i).image (X i)) (mem_univ i)

theorem rev_zipRel (R : κ → Cut S) :
    (F.zipRel F' R).rev = F'.zipRel F (fun i => (R i).rev) := by
  simp only [zipRel, rev_finset_sup, rev_seq, rev_rev, seq_assoc]

end FrameSum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
