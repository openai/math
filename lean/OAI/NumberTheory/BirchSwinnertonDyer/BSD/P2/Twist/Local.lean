module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Box
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]

namespace Twist

variable {D E : Twist I P S} (r : P)

omit [PartialOrder P] in
@[simp] theorem live_zero_base [PartialOrder P]
    {D : Twist I P S} : D.live 0 = D.support := by simp [live]

omit [PartialOrder P] in
@[simp] theorem support_sub_base [PartialOrder P] (r : P) (D : Twist I P S) :
    (D - base r).support = D.live r := rfl

theorem live_add_subset (D E : Twist I P S) : (D + E).live r ⊆ D.live r ∪ E.support := by
  rw [live, add_sub_right_comm]
  exact support_add _ _

theorem live_sub_subset (D E : Twist I P S) : (D - E).live r ⊆ D.live r ∪ E.support := by
  rw [live, sub_right_comm]
  exact support_sub _ _

theorem support_sub_subset_live (D E : Twist I P S) :
    (D - E).support ⊆ D.live r ∪ E.live r := by
  rw [show D - E = D - base r - (E - base r) by abel]
  exact support_sub _ _

theorem live_subset_of_interval [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    {F : Twist I P S} (h₁ : D ≤ E) (h₂ : E ≤ F) :
    E.live r ⊆ D.live r ∪ F.live r :=
  support_subset_of_interval (sub_le_sub h₁ le_rfl) (sub_le_sub h₂ le_rfl)

omit [AddCommGroup P] [PartialOrder P] in
@[simp] theorem restrict_base [AddCommGroup P] [PartialOrder P] (r : P) (f : J → I) :
    (base r : Twist I P S).restrict f = base r := rfl
omit [PartialOrder P] in
@[simp] theorem restrict_boxplus [PartialOrder P] (r : P) (D E : Twist I P S) (f : J → I) :
    (D.boxplus r E).restrict f = (D.restrict f).boxplus r (E.restrict f) := rfl

theorem live_restrict (D : Twist I P S) (f : J → I) :
    (D.restrict f).live r ⊆ f ⁻¹' D.live r :=
  by
    unfold live
    rw [show D.restrict f - base r = (D - base r).restrict f from rfl]
    exact support_restrict _ _

theorem restrict_eq_base (f : J → I) (h : Disjoint (Set.range f) (D.live r)) :
    D.restrict f = base r :=
  sub_eq_zero.mp (restrict_eq_zero (D - base r) f h)

variable (f : I ↪ J) (D E : Twist I P S)

omit [PartialOrder P] in
@[simp] theorem inflate_sub_base [PartialOrder P]
    (r : P) (f : I ↪ J) (D : Twist I P S) : D.inflate r f - base r = (D - base r).extend f :=
  add_sub_cancel_right _ _

@[simp] theorem inflate_base : (base r : Twist I P S).inflate r f = base r := by
  simp [inflate]

omit [PartialOrder P] in
theorem inflate_zero_base [PartialOrder P]
    (f : I ↪ J) (D : Twist I P S) : D.inflate 0 f = D.extend f := by simp [inflate]

@[simp] theorem pole_inflate (i) : (D.inflate r f).pole (f i) = D.pole i := by
  simp [inflate]

@[simp] theorem pole_inflate_outside {j} (hj : j ∉ Set.range f) :
    (D.inflate r f).pole j = r := by simp [inflate,hj]

@[simp] theorem seam_inflate : (D.inflate r f).seam = D.seam.extend f := by
  simp [inflate]

@[simp] theorem live_inflate : (D.inflate r f).live r = f '' D.live r := by
  simp only [live,inflate_sub_base,support_extend]
theorem live_inflate_subset : (D.inflate r f).live r ⊆ Set.range f := by
  rw [live_inflate]
  exact Set.image_subset_range _ _

@[simp] theorem restrict_inflate : (D.inflate r f).restrict f = D := by simp [inflate]

@[simp] theorem inflate_restrict {F : Twist J P S} (h : F.live r ⊆ Set.range f) :
    (F.restrict f).inflate r f = F := by
  apply sub_left_inj (a := base r) |>.mp
  rw [inflate_sub_base]
  exact extend_restrict f (E := F - base r) h

theorem range_inflate :
    Set.range (inflate r f : Twist I P S → _) = {F | F.live r ⊆ Set.range f} := by
  ext
  exact ⟨by rintro ⟨_,rfl⟩; exact live_inflate_subset _ _ _,
    fun h => ⟨_,inflate_restrict _ _ h⟩⟩

theorem inflate_eq_iff (F : Twist J P S) :
    D.inflate r f = F ↔ D = F.restrict f ∧ F.live r ⊆ Set.range f :=
  ⟨by rintro rfl; exact ⟨by simp,live_inflate_subset _ _ _⟩,
    by rintro ⟨rfl,h⟩; exact inflate_restrict _ _ h⟩

@[simp] theorem inflate_refl : D.inflate r (.refl _) = D := by simp [inflate]

@[simp] theorem inflate_inflate (g : J ↪ K) :
    (D.inflate r f).inflate r g = D.inflate r (f.trans g) := by
  simp [inflate]
theorem inflate_add : (D + E).inflate r f = D.inflate r f + E.extend f := by
  rw [inflate,inflate,add_sub_right_comm,extend_add,add_right_comm]

theorem inflate_sub : (D - E).inflate r f = D.inflate r f - E.extend f := by
  rw [sub_eq_add_neg, inflate_add, extend_neg, sub_eq_add_neg]

@[simp] theorem inflate_boxplus :
    (D.boxplus r E).inflate r f = (D.inflate r f).boxplus r (E.inflate r f) := by
  rw [boxplus, add_sub_assoc, inflate_add, ← inflate_sub_base,boxplus,add_sub_assoc]

@[simp] theorem inflate_sub_inflate : D.inflate r f - E.inflate r f = (D - E).extend f := by
  unfold inflate
  rw [add_sub_add_right_eq_sub, ← extend_sub]
  congr 1
  abel

theorem inflate_mono : Monotone (inflate r f : Twist I P S → _) := by
  intro _ _ h
  constructor
  · intro j
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩; simpa using h.1 _
    · simp [hj]
  · simpa using SeamTuple.extend_mono f h.2

@[simp] theorem inflate_le_inflate_iff : D.inflate r f ≤ E.inflate r f ↔ D ≤ E :=
  ⟨fun h => by simpa using restrict_mono f h, fun h => inflate_mono _ _ h⟩

theorem inflate_injective : Function.Injective (inflate r f : Twist I P S → _) :=
  fun _ _ h => by simpa using congrArg (restrictHom f) h
@[simp] theorem restrict_inflate_trans (g : J ↪ K) :
    (D.inflate r (f.trans g)).restrict g = D.inflate r f := by
  rw [← inflate_inflate, restrict_inflate]

@[simp] theorem restrict_trans_inflate (g : J ↪ K) (F : Twist J P S) :
    (F.inflate r g).restrict (f.trans g) = F.restrict f := by ext <;> simp

theorem restrict_inflate_disjoint (g : K → J) (h : Disjoint (Set.range f) (Set.range g)) :
    (D.inflate r f).restrict g = base r :=
  restrict_eq_base _ _ (h.symm.mono_right (live_inflate_subset _ _ _))

theorem boxplus_restrict_inflate (g : K ↪ J) (F : Twist K P S)
    (h : Disjoint (Set.range f) (Set.range g)) :
    ((D.inflate r f).boxplus r (F.inflate r g)).restrict f = D := by
  rw [restrict_boxplus,restrict_inflate,restrict_inflate_disjoint _ _ _ _ h.symm,boxplus_base]

theorem disjoint_live_inflate (g : K ↪ J) (F : Twist K P S)
    (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint ((D.inflate r f).live r) ((F.inflate r g).live r) :=
  h.mono (live_inflate_subset _ _ _) (live_inflate_subset _ _ _)

@[simp] theorem null_inflate_iff [Nulls S] : (D.inflate r f).Null ↔ D.Null := by
  simp [Null]

theorem Null.inflate [Nulls S] {D : Twist I P S} (h : D.Null) : (D.inflate r f).Null :=
  (null_inflate_iff _ _ _).mpr h
@[simp] theorem inflate_neg : (-D).inflate (-r) f = -D.inflate r f := by
  have eb : (base (-r) : Twist I P S) = -(base r) := Twist.ext rfl (by simp)
  have eb' : (base (-r) : Twist J P S) = -(base r) := Twist.ext rfl (by simp)
  rw [inflate, inflate, eb, eb', show -D - -base r = -(D - base r) by abel, extend_neg]
  abel

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

@[simp] theorem width_inflate (i) : (D.inflate r f).width (f i) = D.width i := by
  simp [width]

@[simp] theorem width_inflate_outside {j} (hj : j ∉ Set.range f) :
    (D.inflate r f).width j = mass r := by simp [width,hj]

variable [Apart S] [Nulls S] [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]

theorem bigOn_inflate_iff (V : Set J) (m : J → W) :
    (D.inflate r f).BigOn V m ↔ D.BigOn (f ⁻¹' V) (m ∘ f) ∧
      ∀ j ∈ V, j ∉ Set.range f → m j ≤ mass r := by
  rw [bigOn_iff_restrict f (fun k hk => by simp [hk])]
  simp +contextual

theorem wideWith_inflate_iff (m : J → W) :
    (D.inflate r f).WideWith m ↔ D.WideWith (m ∘ f) ∧ ∀ j ∉ Set.range f, m j ≤ mass r := by
  simp [WideWith,bigOn_inflate_iff]
theorem wide_inflate_iff (hr : 0 ≤ mass r) : (D.inflate r f).Wide ↔ D.Wide := by
  rw [Wide, wideWith_inflate_iff]
  exact and_iff_left (fun _ _ => hr)

theorem wide_base (hr : 0 ≤ mass r) : (base r : Twist I P S).Wide :=
  (wide_rectangle _).mpr (fun _ => hr)

variable {r D E}

theorem Wide.inflate (h : D.Wide) (hr : 0 ≤ mass r) : (D.inflate r f).Wide :=
  (wide_inflate_iff _ _ _ hr).mpr h

variable {U : Set I} {m : I → W}

private theorem box_left (h : D.BigOn U m) (ho : ∀ i ∈ U, i ∉ E.live r) :
    (D.boxplus r E).BigOn U m :=
  h.mono_width
    (fun _ hi _ _ => by rw [boxplus_seam_of_notMem_right (ho _ hi),sub_self]; simp)
    (fun _ hi => (boxplus_width_of_notMem_right (ho _ hi)).ge)

theorem BigOn.boxplus (h : D.BigOn U m) (h' : E.BigOn U m)
    (hd : Disjoint (D.live r) (E.live r)) : (D.boxplus r E).BigOn U m := by
  have h₁ : (D.boxplus r E).BigOn (U \ E.live r) m :=
    box_left (h.subset Set.sdiff_subset) (fun _ hi => hi.2)
  have h₂ : (D.boxplus r E).BigOn (U ∩ E.live r) m := by
    rw [boxplus_comm]
    exact box_left (h'.subset Set.inter_subset_left)
      (fun _ hi => Set.disjoint_right.mp hd hi.2)
  rw [← Set.sdiff_union_inter U (E.live r)]
  exact h₁.union h₂ (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
    (fun _ hi _ hj => by
      rw [boxplus_seam_of_notMem_right hi.2,
        seam_of_notMem_live' (Set.disjoint_right.mp hd hj.2)])

theorem WideWith.boxplus (h : D.WideWith m) (h' : E.WideWith m)
    (hd : Disjoint (D.live r) (E.live r)) : (D.boxplus r E).WideWith m :=
  h.big.boxplus h'.big hd

theorem Wide.join (h : D.Wide) (h' : E.Wide)
    (hd : Disjoint (D.live r) (E.live r)) : (D.boxplus r E).Wide :=
  h.big.boxplus h'.big hd

theorem Wide.of_boxplus_left (h : (D.boxplus r E).Wide)
    (hd : Disjoint (D.live r) (E.live r)) (hr : 0 ≤ mass r) : D.Wide := by
  have h₁ : D.BigOn (D.live r) 0 :=
    (h.bigOn _).mono_width
      (fun _ hi _ _ => by
        rw [boxplus_seam_of_notMem_right (Set.disjoint_left.mp hd hi),sub_self]
        simp)
      (fun _ hi => (boxplus_width_of_notMem_right (Set.disjoint_left.mp hd hi)).le)
  rw [wide_iff_fits]
  have h₂ : D.seam.Fits (D.live r) D.width := by simpa using h₁.fits
  exact h₂.enlarge_of_zero (Set.subset_univ _)
    (fun _ _ _ hj => seam_of_notMem_live' hj.2 _)
    (fun _ hi => by rw [width_of_notMem_live hi.2]; exact hr)
theorem wide_boxplus_iff (hd : Disjoint (D.live r) (E.live r)) (hr : 0 ≤ mass r) :
    (D.boxplus r E).Wide ↔ D.Wide ∧ E.Wide :=
  ⟨fun h => ⟨h.of_boxplus_left hd hr,
      Wide.of_boxplus_left (by rw [boxplus_comm]; exact h) hd.symm hr⟩,
    fun h => h.1.join h.2 hd⟩

theorem Wide.boxplus_inflate {F : Twist K P S} (g : K ↪ J)
    (h : D.Wide) (h' : F.Wide) (hr : 0 ≤ mass r)
    (hd : Disjoint (Set.range f) (Set.range g)) :
    ((D.inflate r f).boxplus r (F.inflate r g)).Wide :=
  (h.inflate f hr).join (h'.inflate g hr) (disjoint_live_inflate _ _ _ _ _ hd)

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
