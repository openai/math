module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Inflate

/-!
# Passive inflation and extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat


namespace LegTwist

variable {I J K P S L : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup L] [PartialOrder L]
variable (r : P) (f : I ↪ J) (g : J ↪ K)
variable (d e : LegTwist I P S L) (x : LegTwist J P S L)

omit [PartialOrder L] in
@[simp] theorem restrict_inflate [PartialOrder L] (r : P) (f : I ↪ J)
    (d : LegTwist I P S L) : (d.inflate r f).restrict f = d :=
  LegTwist.ext (Twist.restrict_inflate ..) (funext fun _ => f.injective.extend_apply ..)

theorem inflate_mono : Monotone (inflate r f : LegTwist I P S L → _) :=
  fun _ _ h => ⟨Twist.inflate_mono _ _ h.1, (piExtend f).monotone' h.2⟩

@[simp] theorem inflate_le_inflate_iff : d.inflate r f ≤ e.inflate r f ↔ d ≤ e :=
  ⟨fun h => by simpa using restrict_mono f h, fun h => inflate_mono _ _ h⟩

theorem inflate_injective : Function.Injective (inflate r f : LegTwist I P S L → _) :=
  fun _ _ h => by simpa using congrArg (restrictHom f) h

omit [PartialOrder L] in
private theorem extSupport [PartialOrder L] (f : I ↪ J) (l : I → L) :
    Function.support (Function.extend f l 0) = f '' Function.support l := by
  ext j
  rw [Function.mem_support]
  constructor
  · intro h
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.injective.extend_apply] at h
      exact ⟨_,h,rfl⟩
    · exact (h (Function.extend_apply' _ _ _ hj)).elim
  · rintro ⟨i,hi,rfl⟩
    rw [f.injective.extend_apply]; exact hi


@[simp] theorem live_inflate : (d.inflate r f).live r = f '' d.live r := by
  simp [live, Set.image_union, extSupport]

theorem live_inflate_subset : (d.inflate r f).live r ⊆ Set.range f := by
  rw [live_inflate]; exact Set.image_subset_range _ _

omit [PartialOrder L] in
@[simp] theorem inflate_restrict [PartialOrder L] (r : P) (f : I ↪ J)
    (x : LegTwist J P S L) (h : x.live r ⊆ Set.range f) :
    (x.restrict f).inflate r f = x := by
  rw [live, Set.union_subset_iff] at h
  refine LegTwist.ext (Twist.inflate_restrict _ _ h.1) ?_
  funext j
  rw [leg_inflate]
  by_cases hj : j ∈ Set.range f
  · obtain ⟨_,rfl⟩ := hj
    rw [f.injective.extend_apply]; rfl
  · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply]
    exact (not_not.mp (mt (@h.2 j) hj)).symm

theorem inflate_eq_iff :
    d.inflate r f = x ↔ d = x.restrict f ∧ x.live r ⊆ Set.range f :=
  ⟨by rintro rfl; exact ⟨by simp, live_inflate_subset ..⟩,
    by rintro ⟨rfl,h⟩; exact inflate_restrict _ _ _ h⟩

@[simp] theorem inflate_base :
    (base r : LegTwist I P S L).inflate r f = base r :=
  (inflate_eq_iff ..).mpr ⟨rfl, by simp⟩

@[simp] theorem inflate_refl : d.inflate r (.refl _) = d :=
  (inflate_eq_iff ..).mpr ⟨rfl, fun _ _ => ⟨_,rfl⟩⟩


@[simp] theorem inflate_inflate :
    (d.inflate r f).inflate r g = d.inflate r (f.trans g) := by
  symm; rw [inflate_eq_iff]
  constructor
  · change d = (((d.inflate r f).inflate r g).restrict g).restrict f
    rw [restrict_inflate, restrict_inflate]
  · rw [live_inflate, live_inflate]
    rintro _ ⟨_,⟨_,_,rfl⟩,rfl⟩
    exact ⟨_,rfl⟩

@[simp] theorem inflate_plain (z : Twist I P S) :
    (plain (L := L) z).inflate r f = plain (z.inflate r f) :=
  LegTwist.ext rfl (map_zero (piExtend f))

@[simp] theorem inflate_sub_inflate :
    d.inflate r f - e.inflate r f = (d-e).extend f :=
  LegTwist.ext (Twist.inflate_sub_inflate ..) (map_sub (piExtend f) d.leg e.leg).symm

@[simp] theorem inflate_boxplus :
    (d.boxplus r e).inflate r f = (d.inflate r f).boxplus r (e.inflate r f) :=
  LegTwist.ext (Twist.inflate_boxplus ..) (map_add (piExtend f) d.leg e.leg)

theorem restrict_inflate_disjoint (k : K → J) (h : Disjoint (Set.range f) (Set.range k)) :
    (d.inflate r f).restrict k = base r :=
  restrict_of_disjoint _ _ _ (h.symm.mono_right (live_inflate_subset ..))

omit [PartialOrder L] in
theorem inflate_zero_base [PartialOrder L] (f : I ↪ J) (d : LegTwist I P S L) : d.inflate 0 f = d.extend f :=
  LegTwist.ext (Twist.inflate_zero_base ..) rfl


@[simp] theorem extend_zero : (0 : LegTwist I P S L).extend f = 0 :=
  map_zero (extendHom f)

@[simp] theorem extend_add : (d + e).extend f = d.extend f + e.extend f :=
  map_add (extendHom f) d e

@[simp] theorem extend_neg : (-d).extend f = -d.extend f :=
  map_neg (extendHom f) d

@[simp] theorem extend_sub : (d - e).extend f = d.extend f - e.extend f :=
  map_sub (extendHom f) d e

@[simp] theorem extend_sum (t : Finset K) (x : K → LegTwist I P S L) :
    (∑ i ∈ t, x i).extend f = ∑ i ∈ t, (x i).extend f :=
  map_sum (extendHom f) _ _

theorem inflate_sub : (d - e).inflate r f = d.inflate r f - e.extend f := by
  rw [sub_eq_add_neg, inflate_add, extend_neg, sub_eq_add_neg]

@[simp] theorem restrict_extend : (d.extend f).restrict f = d := by
  rw [← inflate_zero_base, restrict_inflate]

theorem extend_mono : Monotone (fun d : LegTwist I P S L => d.extend f) :=
  (extendHom f).monotone'

@[simp] theorem extend_le_extend_iff : d.extend f ≤ e.extend f ↔ d ≤ e := by
  rw [← inflate_zero_base, ← inflate_zero_base, inflate_le_inflate_iff]

theorem extend_injective : Function.Injective (fun d : LegTwist I P S L => d.extend f) :=
  fun _ _ h => by simpa using congrArg (restrictHom f) h

@[simp] theorem live_extend : (d.extend f).live 0 = f '' d.live 0 := by
  rw [← inflate_zero_base, live_inflate]

theorem live_extend_subset : (d.extend f).live 0 ⊆ Set.range f := by
  rw [live_extend]; exact Set.image_subset_range _ _


@[simp] theorem extend_restrict (h : x.live 0 ⊆ Set.range f) :
    (x.restrict f).extend f = x := by
  rw [← inflate_zero_base, inflate_restrict _ _ _ h]

theorem extend_eq_iff :
    d.extend f = x ↔ d = x.restrict f ∧ x.live 0 ⊆ Set.range f := by
  rw [← inflate_zero_base, inflate_eq_iff]

@[simp] theorem extend_refl : d.extend (.refl _) = d := by
  rw [← inflate_zero_base, inflate_refl]

@[simp] theorem extend_extend :
    (d.extend f).extend g = d.extend (f.trans g) := by
  simp only [← inflate_zero_base, inflate_inflate]

@[simp] theorem extend_plain (z : Twist I P S) :
    (plain (L := L) z).extend f = plain (z.extend f) :=
  LegTwist.ext rfl (map_zero (piExtend f))

@[simp] theorem extend_unary (i : I) (p : P) :
    (unary (S := S) (L := L) i p).extend f = unary (f i) p := by
  simp [unary_eq_plain]

@[simp] theorem extend_pair (i j : I) (s : S) :
    (pair (P := P) (L := L) i j s).extend f = pair (f i) (f j) s := by
  simp [pair_eq_plain]

@[simp] theorem extend_oneLeg (i : I) (l : L) :
    (oneLeg (P := P) (S := S) i l).extend f = oneLeg (f i) l :=
  (extend_eq_iff ..).mpr ⟨by simp, (live_oneLeg ..).trans (by simp)⟩

end LegTwist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
