module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankSigma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] {r : Regime}


variable {X Y : RCat T r}

/-- Transfer a literal identity to rank depth. Use when both
sides have definitionally matching matrices. -/
theorem byLiteral {T : TameSys C} [T.Law] {r : Regime} {X Y : RCat T r}
    {f g : X ⟶ Y}
    {F G : X.seq ⟶ Y.seq} (e : F = G)
    (l : f.mat = F.mat := by rfl) (r : g.mat = G.mat := by rfl) :
    f = g := MatSystem.hom_ext (by rw [l,r,e])

theorem IsRMap.relax {A B : DSeq C} {F : Mat A B} (h : IsRMap T r F)
    {r' : Regime} (e : r ≤ r') : IsRMap T r' F :=
  ⟨_,h.choose_spec.relax e⟩

variable [T.RankComplete] {A B : C}

namespace RCat

abbrev coordObj (X : RCat T r) (x : X.ι) : RCat T r :=
  RCat.coreObj (X.obj x) (X.rseq.get (fun _ => x) (.const ..))

def ιCore (X : RCat T r) (x) : X.coordObj x ⟶ X :=
  (((DSeq.Tame.ιCore X.rseq (fun _ => x) (.const ..)).isRMap () (X.seq.ιCore_drop x)).relax
    (Regime.L_le r)).toHom

def πCore (Y : RCat T r) (y) : Y ⟶ Y.coordObj y :=
  (((DSeq.Tame.πCore Y.rseq (fun _ => y) (.const ..)).isRMap () (Y.seq.πCore_drop y)).relax
    (Regime.L_le r)).toHom

section

omit [T.RankComplete]

@[simp] theorem ιCore_apply [T.RankComplete] (X : RCat T r) (x y u) :
    X.ιCore x y u = Mat.id X.seq y x := rfl
@[simp] theorem πCore_apply [T.RankComplete] (Y : RCat T r) (y u x) :
    Y.πCore y u x = Mat.id Y.seq y x := rfl

@[simp] theorem ιCore_comp_apply [T.RankComplete] {Z : DSeq C} (x) (f : Mat X.seq Z) (y u) :
    (X.ιCore x).mat.comp f y u = f y x := by
  change (Mat.id X.seq).comp f y x = _; rw [Mat.id_comp]

@[simp] theorem comp_πCore_apply [T.RankComplete] {Z : DSeq C} (f : Mat Z Y.seq) (y u x) :
    f.comp (Y.πCore y).mat u x = f y x := by
  change f.comp (Mat.id Y.seq) y x = _; rw [Mat.comp_id]

end

@[reassoc (attr := simp)] theorem ιCore_πCore (x : X.ι) :
    X.ιCore x ≫ X.πCore x = 𝟙 _ :=
  byLiteral (DSeq.ιCore_πCore x)

@[reassoc] theorem ιCore_πCore_ne {x y : X.ι} (h : x ≠ y) :
    X.ιCore x ≫ X.πCore y = 0 :=
  byLiteral (DSeq.ιCore_πCore_ne h)

theorem sandwich_apply (x) (f : X ⟶ Y) (y) :
    (X.ιCore x ≫ f ≫ Y.πCore y) () () = f y x := by simp

@[reassoc] theorem sandwich [T.AllObj] [T.AllMap] (x) (f : X ⟶ Y) (y) :
    X.ιCore x ≫ f ≫ Y.πCore y = (RCat.core T r).map (f y x) :=
  RCat.hom_ext' (by rintro ⟨⟩ ⟨⟩; exact sandwich_apply ..)

theorem ιCore_ext {f g : X ⟶ Y} (h : ∀ x, X.ιCore x ≫ f = X.ιCore x ≫ g) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h x) y ()

theorem πCore_ext {f g : X ⟶ Y} (h : ∀ y, f ≫ Y.πCore y = g ≫ Y.πCore y) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h y) () x

variable (X)

abbrev restr (p : X.ι → Prop) : RCat T r := RCat.of _ (X.rseq.restr (fun _ => p))

def incl (p) : X.restr p ⟶ X :=
  ⟨_, IsRMap.level (X.restr p).rseq X.rseq (X.seq.incl_level p)⟩

def proj (p) : X ⟶ X.restr p :=
  ⟨_, IsRMap.level X.rseq (X.restr p).rseq (X.seq.proj_level p)⟩

open MatSystem
variable (p q : X.ι → Prop)

section

omit [T.RankComplete]

theorem incl_level [T.RankComplete] (p : X.ι → Prop) : (X.incl p).mat.LevelId := Mat.LevelId.restrIn X.seq p

theorem proj_level [T.RankComplete] (p : X.ι → Prop) : (X.proj p).mat.LevelId := Mat.LevelId.restrOut X.seq p

theorem incl_drop [T.RankComplete] (p : X.ι → Prop) : (X.incl p).mat.Drop 0 := X.seq.incl_drop p

theorem proj_drop [T.RankComplete] (p : X.ι → Prop) : (X.proj p).mat.Drop 0 := X.seq.proj_drop p

@[simp] theorem incl_apply [T.RankComplete] (p : X.ι → Prop) (y x) : X.incl p y x = Mat.id X.seq y x.1 := rfl

@[simp] theorem proj_apply [T.RankComplete] (p : X.ι → Prop) (y x) : X.proj p y x = Mat.id X.seq y.1 x := rfl

end

@[simp] theorem incl_comp_apply (f : X ⟶ Y) (y x) : (X.incl p ≫ f) y x = f y x.1 := by
  change (Mat.id X.seq).comp f.mat y x.1 = _; rw [Mat.id_comp]

@[simp] theorem comp_proj_apply (f : Y ⟶ X) (y x) : (f ≫ X.proj p) y x = f y.1 x := by
  change f.mat.comp (Mat.id X.seq) y.1 x = _; rw [Mat.comp_id]

section

omit [T.RankComplete]

@[simp] theorem incl_mat_comp [T.RankComplete] (p : X.ι → Prop) {Z : DSeq C} (f : Mat X.seq Z)
    (y x) :
    (X.incl p).mat.comp f y x = f y x.1 := by
  change (Mat.id X.seq).comp f y x.1 = _; rw [Mat.id_comp]

@[simp] theorem comp_proj_mat [T.RankComplete] (p : X.ι → Prop) {Z : DSeq C} (f : Mat Z X.seq)
    (y x) :
    f.comp (X.proj p).mat y x = f y.1 x := by
  change f.comp (Mat.id X.seq) y.1 x = _; rw [Mat.comp_id]

end

@[reassoc (attr := simp)] theorem incl_proj : X.incl p ≫ X.proj p = 𝟙 _ :=
  byLiteral (X.seq.incl_proj p)

instance : Mono (X.incl p) :=
  ⟨fun f g h => by simpa using congrArg (· ≫ X.proj p) h⟩

instance : Epi (X.proj p) :=
  ⟨fun f g h => by simpa using congrArg (X.incl p ≫ ·) h⟩

@[reassoc (attr := simp)] theorem ιCore_incl (x) :
    (X.restr p).ιCore x ≫ X.incl p = X.ιCore x.1 :=
  byLiteral (X.seq.ιCore_incl p x)

@[reassoc (attr := simp)] theorem proj_πCore (x) :
    X.proj p ≫ (X.restr p).πCore x = X.πCore x.1 :=
  byLiteral (X.seq.proj_πCore p x)

@[reassoc] theorem ιCore_proj {x} (h : p x) :
    X.ιCore x ≫ X.proj p = (X.restr p).ιCore ⟨x,h⟩ :=
  byLiteral (X.seq.ιCore_proj p h)

@[reassoc] theorem incl_πCore {x} (h : p x) :
    X.incl p ≫ X.πCore x = (X.restr p).πCore ⟨x,h⟩ :=
  byLiteral (X.seq.incl_πCore p h)

@[reassoc] theorem ιCore_proj_zero {x} (h : ¬ p x) : X.ιCore x ≫ X.proj p = 0 :=
  byLiteral (X.seq.ιCore_proj_zero p h)

@[reassoc] theorem incl_πCore_zero {x} (h : ¬ p x) : X.incl p ≫ X.πCore x = 0 :=
  byLiteral (X.seq.incl_πCore_zero p h)

theorem proj_comp_apply (f : X.restr p ⟶ Y) (y) {x} (h : p x) :
    (X.proj p ≫ f) y x = f y ⟨x,h⟩ :=
  by simpa only [mat_comp, ιCore_comp_apply] using ent_congr (ιCore_proj_assoc X p h f) y ()

theorem proj_comp_apply_zero (f : X.restr p ⟶ Y) (y) {x} (h : ¬ p x) :
    (X.proj p ≫ f) y x = 0 :=
  by simpa using ent_congr (ιCore_proj_zero_assoc X p h f) y ()

theorem comp_incl_apply (f : Y ⟶ X.restr p) {y} (x) (h : p y) :
    (f ≫ X.incl p) y x = f ⟨y,h⟩ x := by
  rw [← comp_πCore_apply _ _ () _, ← mat_comp, Category.assoc, incl_πCore X p h,mat_comp, comp_πCore_apply]

theorem comp_incl_apply_zero (f : Y ⟶ X.restr p) {y} (x) (h : ¬ p y) :
    (f ≫ X.incl p) y x = 0 := by
  rw [← comp_πCore_apply _ _ () _, ← mat_comp, Category.assoc, incl_πCore_zero X p h]
  simp

@[reassoc] theorem incl_proj_zero (h : ∀ x, p x → ¬ q x) : X.incl p ≫ X.proj q = 0 :=
  byLiteral (X.seq.incl_proj_zero p q h)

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

@[simp] theorem mask_apply (y) {x} (h : p x) : X.mask p y x = Mat.id X.seq y x := by
  rw [mask, proj_comp_apply _ _ _ _ h, incl_apply]

@[simp] theorem mask_apply_zero (y) {x} (h : ¬ p x) : X.mask p y x = 0 :=
  proj_comp_apply_zero X p _ y h

theorem mask_level : (X.mask p).mat.LevelId := X.seq.mask_level p

theorem mask_drop : (X.mask p).mat.Drop 0 := X.seq.mask_drop p

theorem mask_comp_apply (f : X ⟶ Y) (y) {x} (h : p x) :
    (X.mask p ≫ f) y x = f y x := by
  rw [mask, Category.assoc, proj_comp_apply _ _ _ _ h, incl_comp_apply]

theorem mask_comp_apply_zero (f : X ⟶ Y) (y) {x} (h : ¬ p x) :
    (X.mask p ≫ f) y x = 0 := by
  rw [mask, Category.assoc, proj_comp_apply_zero _ _ _ _ h]

theorem comp_mask_apply (f : Y ⟶ X) {y} (x) (h : p y) :
    (f ≫ X.mask p) y x = f y x := by
  rw [mask, ← Category.assoc, comp_incl_apply _ _ _ _ h, comp_proj_apply]

theorem comp_mask_apply_zero (f : Y ⟶ X) {y} (x) (h : ¬ p y) :
    (f ≫ X.mask p) y x = 0 := by
  rw [mask, ← Category.assoc, comp_incl_apply_zero _ _ _ _ h]

theorem mask_comp_eq_self_iff (f : X ⟶ Y) :
    X.mask p ≫ f = f ↔ ∀ ⦃y x⦄, f y x ≠ 0 → p x :=
  ⟨fun h y x e => by_contra fun n =>
      e ((ent_congr h y x).symm.trans (mask_comp_apply_zero X p f y n)),
    fun h => hom_ext' fun y x => by
      by_cases n : p x
      · exact mask_comp_apply _ _ _ _ n
      · rw [mask_comp_apply_zero _ _ _ _ n]; exact (by_contra fun e => n (h e)).symm⟩

theorem comp_mask_eq_self_iff (f : Y ⟶ X) :
    f ≫ X.mask p = f ↔ ∀ ⦃y x⦄, f y x ≠ 0 → p y :=
  ⟨fun h y x e => by_contra fun n =>
      e ((ent_congr h y x).symm.trans (comp_mask_apply_zero X p f x n)),
    fun h => hom_ext' fun y x => by
      by_cases n : p y
      · exact comp_mask_apply _ _ _ _ n
      · rw [comp_mask_apply_zero _ _ _ _ n]; exact (by_contra fun e => n (h e)).symm⟩

@[reassoc] theorem incl_mask_of_le (h : ∀ x, p x → q x) :
    X.incl p ≫ X.mask q = X.incl p :=
  byLiteral (X.seq.incl_mask_of_le p q h)

@[reassoc] theorem mask_proj_of_le (h : ∀ x, p x → q x) :
    X.mask q ≫ X.proj p = X.proj p :=
  byLiteral (X.seq.mask_proj_of_le p q h)

@[reassoc (attr := simp)] theorem incl_mask : X.incl p ≫ X.mask p = X.incl p :=
  incl_mask_of_le _ _ _ (fun _ => id)

@[reassoc (attr := simp)] theorem mask_proj : X.mask p ≫ X.proj p = X.proj p :=
  mask_proj_of_le _ _ _ (fun _ => id)

@[reassoc] theorem mask_comp : X.mask p ≫ X.mask q = X.mask (fun x => p x ∧ q x) :=
  byLiteral (X.seq.mask_comp p q)

@[reassoc] theorem mask_comp_of_le (h : ∀ x, p x → q x) :
    X.mask p ≫ X.mask q = X.mask p :=
  byLiteral (X.seq.mask_comp_of_le p q h)

@[reassoc] theorem mask_comp_of_ge (h : ∀ x, q x → p x) :
    X.mask p ≫ X.mask q = X.mask q :=
  byLiteral (X.seq.mask_comp_of_ge p q h)

@[reassoc (attr := simp)] theorem mask_idem : X.mask p ≫ X.mask p = X.mask p :=
  mask_comp_of_le _ _ _ (fun _ => id)

theorem mask_add_of_compl (h : ∀ x, q x ↔ ¬ p x) : X.mask p + X.mask q = 𝟙 _ :=
  byLiteral (X.seq.mask_add_of_compl p q h)

/-! ### Tails, heads, middles -/

abbrev ge (k : ℤ) (x : X.ι) := k ≤ X.d x
abbrev lt (k : ℤ) (x : X.ι) := X.d x < k
abbrev mid (k l : ℤ) (x : X.ι) := k ≤ X.d x ∧ X.d x < l

abbrev tail (k) := X.restr (X.ge k)
abbrev head (k) := X.restr (X.lt k)
abbrev middle (k l) := X.restr (X.mid k l)

omit [T.RankComplete] in
theorem finite_middle [T.RankComplete] (k l) : Finite (X.middle k l).ι := X.seq.finite_middle k l

theorem tail_head_add (k) : X.mask (X.ge k) + X.mask (X.lt k) = 𝟙 _ :=
  mask_add_of_compl _ _ _ fun _ => not_le.symm

theorem head_middle_add {k l} (h : k ≤ l) :
    X.mask (X.lt k) + X.mask (X.mid k l) = X.mask (X.lt l) :=
  byLiteral (X.seq.head_middle_add h)

theorem middle_tail_add {k l} (h : k ≤ l) :
    X.mask (X.mid k l) + X.mask (X.ge l) = X.mask (X.ge k) :=
  byLiteral (X.seq.middle_tail_add h)

variable {X} {k l : ℤ}

theorem allows_iff_zero (f : X ⟶ Y) :
    f.mat.Allows k l ↔ X.incl (X.ge k) ≫ f ≫ Y.proj (Y.lt l) = 0 :=
  ⟨fun h => hom_ext' fun y x => by simp [h.eq_zero x.2 y.2],
    fun h => Mat.Allows.of_zero fun y x i j => by
      simpa using ent_congr h ⟨y,j⟩ ⟨x,i⟩⟩

theorem allows_iff_mask_zero (f : X ⟶ Y) :
    f.mat.Allows k l ↔ X.mask (X.ge k) ≫ f ≫ Y.mask (Y.lt l) = 0 := by
  rw [allows_iff_zero, ← cancel_mono (Y.incl (Y.lt l)), ← cancel_epi (X.proj (X.ge k))]
  simp

theorem allows_iff_tail (f : X ⟶ Y) :
    f.mat.Allows k l ↔
      X.incl (X.ge k) ≫ f ≫ Y.mask (Y.ge l) = X.incl (X.ge k) ≫ f := by
  rw [← Category.assoc, comp_mask_eq_self_iff]
  simp only [incl_comp_apply]
  exact ⟨fun h _ x e => h e x.2, fun h y x e hx => @h y ⟨x,hx⟩ e⟩

theorem allows_iff_head (f : X ⟶ Y) :
    f.mat.Allows k l ↔
      X.mask (X.lt k) ≫ f ≫ Y.proj (Y.lt l) = f ≫ Y.proj (Y.lt l) := by
  rw [mask_comp_eq_self_iff]
  simp only [comp_proj_apply]
  exact ⟨fun h y _ e => lt_of_not_ge fun hx => y.2.not_ge (h e hx),
    fun h y x e hx => le_of_not_gt fun hy => hx.not_gt (@h ⟨y,hy⟩ x e)⟩

end RCat
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
