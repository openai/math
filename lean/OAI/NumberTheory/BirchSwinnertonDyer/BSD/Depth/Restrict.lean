module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralCore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  {X Y Z W : DSeq C} {A B D : C}

namespace DSeq


/-! ### Restriction and masks -/

variable (X)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.LevelId.restrIn
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] (p : X.ι → Prop) :
    Mat.LevelId (Mat.of (X:=X.restr p) (Y:=X) fun y x => Mat.id X y x.1) :=
  fun y x => Mat.levelId_id X y x.1

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.LevelId.restrOut
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] (p : X.ι → Prop) :
    Mat.LevelId (Mat.of (X:=X) (Y:=X.restr p) fun y x => Mat.id X y.1 x) :=
  fun y x => Mat.levelId_id X y.1 x

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
variable (p q : X.ι → Prop)

def incl : X.restr p ⟶ X := ⟨_, (Mat.LevelId.restrIn X p).literal⟩

def proj : X ⟶ X.restr p := ⟨_, (Mat.LevelId.restrOut X p).literal⟩

theorem incl_level : (X.incl p).LevelId := Mat.LevelId.restrIn X p

theorem proj_level : (X.proj p).LevelId := Mat.LevelId.restrOut X p

theorem incl_drop : (X.incl p).Drop 0 := (incl_level X p).drop

theorem proj_drop : (X.proj p).Drop 0 := (proj_level X p).drop

@[simp] theorem incl_apply (y x) : X.incl p y x = Mat.id X y x.1 := rfl

@[simp] theorem proj_apply (y x) : X.proj p y x = Mat.id X y.1 x := rfl

@[simp] theorem incl_comp_apply (f : X ⟶ Y) (y x) : (X.incl p ≫ f) y x = f y x.1 := by
  rw [comp_eq_single _ _ x.1]
  · simp
  intro z h; simp [h]

@[simp] theorem comp_proj_apply (f : Y ⟶ X) (y x) : (f ≫ X.proj p) y x = f y.1 x := by
  rw [comp_eq_single _ _ y.1]
  · simp
  intro z h; simp [Ne.symm h]

@[reassoc (attr := simp)] theorem incl_proj : X.incl p ≫ X.proj p = 𝟙 _ := by
  apply hom_ext'; intro y x
  by_cases e : y = x
  · subst x; simp
  · have h : y.1 ≠ x.1 := fun g => e (Subtype.ext g)
    simp [e,h]

instance : Mono (X.incl p) :=
  ⟨fun f g h => by simpa using congrArg (· ≫ X.proj p) h⟩

instance : Epi (X.proj p) :=
  ⟨fun f g h => by simpa using congrArg (X.incl p ≫ ·) h⟩

@[reassoc (attr := simp)] theorem ιCore_incl (x) :
    (X.restr p).ιCore x ≫ X.incl p = X.ιCore x.1 :=
  col_ext (by simp)

@[reassoc (attr := simp)] theorem proj_πCore (x) :
    X.proj p ≫ (X.restr p).πCore x = X.πCore x.1 :=
  row_ext (by simp)

@[reassoc] theorem ιCore_proj {x} (h : p x) :
    X.ιCore x ≫ X.proj p = (X.restr p).ιCore ⟨x,h⟩ := by
  simpa using (ιCore_incl_assoc X p ⟨x,h⟩ (X.proj p)).symm

@[reassoc] theorem incl_πCore {x} (h : p x) :
    X.incl p ≫ X.πCore x = (X.restr p).πCore ⟨x,h⟩ := by
  change _ ≫ X.πCore (⟨x,h⟩ : Subtype p).1 = _
  rw [← proj_πCore X p ⟨x,h⟩, incl_proj_assoc]

@[reassoc] theorem ιCore_proj_zero {x} (h : ¬ p x) : X.ιCore x ≫ X.proj p = 0 :=
  col_ext fun y => by
    have e : y.1 ≠ x := fun g => h (g ▸ y.2)
    simp [e]

@[reassoc] theorem incl_πCore_zero {x} (h : ¬ p x) : X.incl p ≫ X.πCore x = 0 :=
  row_ext fun y => by
    have e : x ≠ y.1 := fun g => h (g ▸ y.2)
    simp [e]

theorem proj_comp_apply (f : X.restr p ⟶ Y) (y) {x} (h : p x) :
    (X.proj p ≫ f) y x = f y ⟨x,h⟩ :=
  by simpa only [ιCore_comp_apply] using ent_congr (ιCore_proj_assoc X p h f) y ()

theorem proj_comp_apply_zero (f : X.restr p ⟶ Y) (y) {x} (h : ¬ p x) :
    (X.proj p ≫ f) y x = 0 :=
  by simpa using ent_congr (ιCore_proj_zero_assoc X p h f) y ()

theorem comp_incl_apply (f : Y ⟶ X.restr p) {y} (x) (h : p y) :
    (f ≫ X.incl p) y x = f ⟨y,h⟩ x := by
  rw [← comp_πCore_apply _ _ () _, Category.assoc, incl_πCore X p h, comp_πCore_apply]

theorem comp_incl_apply_zero (f : Y ⟶ X.restr p) {y} (x) (h : ¬ p y) :
    (f ≫ X.incl p) y x = 0 := by
  rw [← comp_πCore_apply _ _ () _, Category.assoc, incl_πCore_zero X p h]
  simp

@[reassoc] theorem incl_proj_zero (h : ∀ x, p x → ¬ q x) : X.incl p ≫ X.proj q = 0 :=
  ιCore_ext fun x => by simp [ιCore_proj_zero X q (h _ x.2)]

/-- Coordinate mask. -/
def mask : X ⟶ X := X.proj p ≫ X.incl p

@[reassoc (attr := simp)] theorem proj_incl : X.proj p ≫ X.incl p = X.mask p := rfl

@[reassoc (attr := simp)] theorem ιCore_mask {x} (h : p x) :
    X.ιCore x ≫ X.mask p = X.ιCore x := by
  rw [mask, ιCore_proj_assoc X p h, ιCore_incl]

@[reassoc (attr := simp)] theorem ιCore_mask_zero {x} (h : ¬ p x) :
    X.ιCore x ≫ X.mask p = 0 := by
  rw [mask, ιCore_proj_zero_assoc X p h, Limits.zero_comp]

@[reassoc (attr := simp)] theorem mask_πCore {x} (h : p x) :
    X.mask p ≫ X.πCore x = X.πCore x := by
  rw [mask, Category.assoc, incl_πCore X p h, proj_πCore]

@[reassoc (attr := simp)] theorem mask_πCore_zero {x} (h : ¬ p x) :
    X.mask p ≫ X.πCore x = 0 := by
  rw [mask, Category.assoc, incl_πCore_zero X p h, Limits.comp_zero]

@[simp] theorem mask_apply (y) {x} (h : p x) : X.mask p y x = Mat.id X y x := by
  rw [mask, proj_comp_apply _ _ _ _ h, incl_apply]

@[simp] theorem mask_apply_zero (y) {x} (h : ¬ p x) : X.mask p y x = 0 :=
  proj_comp_apply_zero X p _ y h

theorem mask_level : (X.mask p).LevelId := by
  intro y x
  by_cases h : p x
  · rw [mask_apply _ _ _ h]
    exact Mat.levelId_id X y x
  · exact Or.inl (mask_apply_zero _ _ _ h)

theorem mask_drop : (X.mask p).Drop 0 := (mask_level X p).drop

@[simp] theorem mask_comp_apply (f : X ⟶ Y) (y) {x} (h : p x) :
    (X.mask p ≫ f) y x = f y x := by
  rw [mask, Category.assoc, proj_comp_apply _ _ _ _ h, incl_comp_apply]

@[simp] theorem mask_comp_apply_zero (f : X ⟶ Y) (y) {x} (h : ¬ p x) :
    (X.mask p ≫ f) y x = 0 := by
  rw [mask, Category.assoc, proj_comp_apply_zero _ _ _ _ h]

@[simp] theorem comp_mask_apply (f : Y ⟶ X) {y} (x) (h : p y) :
    (f ≫ X.mask p) y x = f y x := by
  rw [mask, ← Category.assoc, comp_incl_apply _ _ _ _ h, comp_proj_apply]

@[simp] theorem comp_mask_apply_zero (f : Y ⟶ X) {y} (x) (h : ¬ p y) :
    (f ≫ X.mask p) y x = 0 := by
  rw [mask, ← Category.assoc, comp_incl_apply_zero _ _ _ _ h]

theorem mask_comp_eq_self_iff (f : X ⟶ Y) :
    X.mask p ≫ f = f ↔ ∀ ⦃y x⦄, f y x ≠ 0 → p x :=
  ⟨fun h y x e => by_contra fun n =>
      e ((ent_congr h y x).symm.trans (mask_comp_apply_zero X p f y n)),
    fun h => hom_ext' fun y x => by
      by_cases n : p x
      · simp [n]
      · rw [mask_comp_apply_zero _ _ _ _ n]; exact (by_contra fun e => n (h e)).symm⟩

theorem comp_mask_eq_self_iff (f : Y ⟶ X) :
    f ≫ X.mask p = f ↔ ∀ ⦃y x⦄, f y x ≠ 0 → p y :=
  ⟨fun h y x e => by_contra fun n =>
      e ((ent_congr h y x).symm.trans (comp_mask_apply_zero X p f x n)),
    fun h => hom_ext' fun y x => by
      by_cases n : p y
      · simp [n]
      · rw [comp_mask_apply_zero _ _ _ _ n]; exact (by_contra fun e => n (h e)).symm⟩

@[reassoc] theorem incl_mask_of_le (h : ∀ x, p x → q x) :
    X.incl p ≫ X.mask q = X.incl p :=
  ιCore_ext fun x => by simp [h _ x.2]

@[reassoc] theorem mask_proj_of_le (h : ∀ x, p x → q x) :
    X.mask q ≫ X.proj p = X.proj p :=
  πCore_ext fun x => by simp [h _ x.2]

@[reassoc (attr := simp)] theorem incl_mask : X.incl p ≫ X.mask p = X.incl p :=
  incl_mask_of_le _ _ _ (fun _ => id)

@[reassoc (attr := simp)] theorem mask_proj : X.mask p ≫ X.proj p = X.proj p :=
  mask_proj_of_le _ _ _ (fun _ => id)

@[reassoc] theorem mask_comp : X.mask p ≫ X.mask q = X.mask (fun x => p x ∧ q x) :=
  ιCore_ext fun x => by
    by_cases e : p x <;> by_cases g : q x <;> simp [e,g]

@[reassoc] theorem mask_comp_of_le (h : ∀ x, p x → q x) :
    X.mask p ≫ X.mask q = X.mask p := by
  rw [mask, Category.assoc, incl_mask_of_le _ _ _ h]

@[reassoc] theorem mask_comp_of_ge (h : ∀ x, q x → p x) :
    X.mask p ≫ X.mask q = X.mask q := by
  rw [← proj_incl X q, mask_proj_of_le_assoc _ _ _ h]

@[reassoc (attr := simp)] theorem mask_idem : X.mask p ≫ X.mask p = X.mask p :=
  mask_comp_of_le _ _ _ (fun _ => id)

theorem mask_add_of_compl (h : ∀ x, q x ↔ ¬ p x) : X.mask p + X.mask q = 𝟙 _ :=
  ιCore_ext fun x => by
    rw [Preadditive.comp_add]
    by_cases e : p x <;> simp [h,e]

/-! ### Tails, heads, middles -/

abbrev ge (k : ℤ) (x : X.ι) := k ≤ X.d x
abbrev lt (k : ℤ) (x : X.ι) := X.d x < k
abbrev mid (k l : ℤ) (x : X.ι) := k ≤ X.d x ∧ X.d x < l

abbrev tail (k) := X.restr (X.ge k)
abbrev head (k) := X.restr (X.lt k)
abbrev middle (k l) := X.restr (X.mid k l)

omit [Preadditive C] [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem finite_middle [Preadditive C] (X : DSeq C)
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] (k l) : Finite (X.middle k l).ι := by
  obtain ⟨s,h⟩ := Mat.Nondec.exists_span X.toShape k l
  let f : (X.middle k l).ι → s := fun x => ⟨x.1,h _ x.2.1 x.2.2.le⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z : s => z.1) e))

theorem tail_head_add (k) : X.mask (X.ge k) + X.mask (X.lt k) = 𝟙 _ :=
  mask_add_of_compl _ _ _ fun _ => not_le.symm

theorem head_middle_add {k l} (h : k ≤ l) :
    X.mask (X.lt k) + X.mask (X.mid k l) = X.mask (X.lt l) :=
  ιCore_ext fun x => by
    rw [Preadditive.comp_add]
    rcases lt_or_ge (X.d x) k with a|a
    · simp [lt, mid, a, a.trans_le h, a.not_ge]
    rcases lt_or_ge (X.d x) l with b|b
    · simp [lt, mid, a, b, a.not_gt]
    · simp [lt, mid, a.not_gt, b.not_gt]

theorem middle_tail_add {k l} (h : k ≤ l) :
    X.mask (X.mid k l) + X.mask (X.ge l) = X.mask (X.ge k) := by
  rw [add_comm]
  apply add_right_cancel (b := X.mask (X.lt k))
  rw [tail_head_add, add_assoc, add_comm _ (X.mask (X.lt k)), head_middle_add X h, tail_head_add]

variable {X} {k l : ℤ}

theorem allows_iff_zero (f : X ⟶ Y) :
    f.Allows k l ↔ X.incl (X.ge k) ≫ f ≫ Y.proj (Y.lt l) = 0 :=
  ⟨fun h => hom_ext' fun y x => by simp [h.eq_zero x.2 y.2],
    fun h => Mat.Allows.of_zero fun y x i j => by
      simpa using ent_congr h ⟨y,j⟩ ⟨x,i⟩⟩

theorem allows_iff_mask_zero (f : X ⟶ Y) :
    f.Allows k l ↔ X.mask (X.ge k) ≫ f ≫ Y.mask (Y.lt l) = 0 := by
  rw [allows_iff_zero, ← cancel_mono (Y.incl (Y.lt l)), ← cancel_epi (X.proj (X.ge k))]
  simp

theorem allows_iff_tail (f : X ⟶ Y) :
    f.Allows k l ↔
      X.incl (X.ge k) ≫ f ≫ Y.mask (Y.ge l) = X.incl (X.ge k) ≫ f := by
  rw [← Category.assoc, comp_mask_eq_self_iff]
  simp only [incl_comp_apply]
  exact ⟨fun h _ x e => h e x.2, fun h y x e hx => @h y ⟨x,hx⟩ e⟩

theorem allows_iff_head (f : X ⟶ Y) :
    f.Allows k l ↔
      X.mask (X.lt k) ≫ f ≫ Y.proj (Y.lt l) = f ≫ Y.proj (Y.lt l) := by
  rw [mask_comp_eq_self_iff]
  simp only [comp_proj_apply]
  exact ⟨fun h y _ e => lt_of_not_ge fun hx => y.2.not_ge (h e hx),
    fun h y x e hx => le_of_not_gt fun hy => hx.not_gt (@h ⟨y,hy⟩ x e)⟩

namespace Hom.Allows

variable {f : X ⟶ Y}

@[reassoc] theorem zero_cut (h : f.Allows k l) :
    X.incl (X.ge k) ≫ f ≫ Y.proj (Y.lt l) = 0 :=
  (allows_iff_zero _).mp h

@[reassoc] theorem tail (h : f.Allows k l) :
    X.incl (X.ge k) ≫ f ≫ Y.mask (Y.ge l) = X.incl (X.ge k) ≫ f :=
  (allows_iff_tail _).mp h

@[reassoc] theorem head (h : f.Allows k l) :
    X.mask (X.lt k) ≫ f ≫ Y.proj (Y.lt l) = f ≫ Y.proj (Y.lt l) :=
  (allows_iff_head _).mp h

@[reassoc] theorem mask_zero_cut (h : f.Allows k l) :
    X.mask (X.ge k) ≫ f ≫ Y.mask (Y.lt l) = 0 :=
  (allows_iff_mask_zero _).mp h

@[reassoc] theorem mask_tail (h : f.Allows k l) :
    X.mask (X.ge k) ≫ f ≫ Y.mask (Y.ge l) = X.mask (X.ge k) ≫ f := by
  rw [mask, Category.assoc, h.tail, Category.assoc]

@[reassoc] theorem mask_head (h : f.Allows k l) :
    X.mask (X.lt k) ≫ f ≫ Y.mask (Y.lt l) = f ≫ Y.mask (Y.lt l) := by
  rw [← proj_incl Y, h.head_assoc]

end Hom.Allows

theorem col_allows_iff (f : core A ⟶ Y) :
    f.Allows 0 l ↔ f ≫ Y.mask (Y.ge l) = f := by
  rw [comp_mask_eq_self_iff]
  exact ⟨fun h _ _ e => h e le_rfl, fun h _ _ e _ => h e⟩

end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
