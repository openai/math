module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Tensorization
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

public import Mathlib.CategoryTheory.Abelian.Exact


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory

namespace BSD.H.Bundles.Cyl.Retains

open SharedCat

-- Keep a uniform context of array/monoidal assumptions for the piece calculus.

variable {R A : Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A]
  {F : R ⥤ A} [F.Additive]
  {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
  (h : c.Retains K)
  {X Y Z : R}

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding le_inf inf_le_left inf_le_right

section

lemma push_retraction
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    (h : c.Retains K) {X Y : R}
    {r : X ⟶ Y} {i : Y ⟶ X} (e : i ≫ r = 𝟙 _)
    {a} (ha : a ∈ K X) : a.push (F.map r) ∈ K Y := by
  rw [← pull_id (a.push (F.map r)), ← F.map_id, ← e, F.map_comp, pull_comp,
    pull_push, ← pull_bot]
  exact h.pull _ (h.sup (h.pull _ (h.bot _)) ha)

lemma push_section
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    (h : c.Retains K) {X Y : R}
    {i : X ⟶ Y} {r : Y ⟶ X} (e : i ≫ r = 𝟙 _)
    {a} (ha : a ∈ K X) : a.push (F.map i) ∈ K Y := by
  let d := 𝟙 _ - r ≫ i
  let b := kernelSubobject (F.map d)
  have s : a.push (F.map i) = a.pull (F.map r) ⊓ b := by
    let t := a.pull (F.map r) ⊓ b
    have he : i ≫ d = 0 := by simp [d, ← assoc, e]
    apply le_antisymm
    · apply le_inf
      · rw [← push_le_iff_le_pull, ← push_comp, ← F.map_comp, e, F.map_id, push_id]
      · rw [show b = (⊥ : Subobject _).pull (F.map d) from (pull_bot _).symm,
          ← push_le_iff_le_pull, ← push_comp, ← F.map_comp, he, Functor.map_zero]
        simp
    · refine le_trans ?_ (push_mono (F.map i) (push_le_iff_le_pull.mpr
        (show t ≤ a.pull (F.map r) from _root_.inf_le_left)))
      have : t.arrow = t.arrow ≫ F.map (r ≫ i) := by
        have := le_kernel_iff.mp (show t ≤ b from _root_.inf_le_right)
        simpa [d, sub_eq_zero] using this
      rw [← push_comp, ← F.map_comp]
      change t ≤ imageSubobject (t.arrow ≫ _)
      exact ((image_arrow t).symm.trans (congrArg (fun f ↦ imageSubobject f) this)).le
  rw [s]
  exact h.inf (h.pull _ ha) (by dsimp [b]; rw [← pull_bot]; exact h.pull _ (h.bot _))

include h

lemma push (f : X ⟶ Y) {a} (ha : a ∈ K X) : a.push (F.map f) ∈ K Y := by
  rw [← biprod.inl_desc f (𝟙 _), F.map_comp, push_comp]
  exact h.push_retraction (biprod.inr_desc ..) (h.push_section biprod.inl_fst ha)

lemma right (X) {b} (hb : b ∈ K Y) : c.right X b ∈ K _ :=
  h.push _ (h.left _ hb)

lemma rect {a b} (ha : a ∈ K X) (hb : b ∈ K Y) : c.rect a b ∈ K _ :=
  h.inf (h.left _ ha) (h.right _ hb)

end

/-- A piece is an array together with a retained subobject. -/
structure Piece (h : c.Retains K) where
  obj : R
  cut : Subobject (F.obj obj)
  mem : cut ∈ K obj

namespace Piece

variable {h} {S T U : Piece h}

def homGroup (S T : Piece h) : AddSubgroup ((S.cut : A) ⟶ (T.cut : A)) where
  carrier := {f | ∃ g, f ≫ T.cut.arrow = S.cut.arrow ≫ F.map g}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨r,u⟩ ⟨s,v⟩
    exact ⟨r+s, by simp [u,v]⟩
  neg_mem' := by
    rintro f ⟨r,u⟩
    exact ⟨-r, by simp [u]⟩

instance : Category (Piece h) where
  Hom S T := homGroup S T
  id _ := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    obtain ⟨r,u⟩ := f.property
    obtain ⟨s,v⟩ := g.property
    exact ⟨r ≫ s, by rw [F.map_comp, assoc, v, ← assoc, u, assoc]⟩⟩
  id_comp _ := Subtype.ext (id_comp _)
  comp_id _ := Subtype.ext (comp_id _)
  assoc _ _ _ := Subtype.ext (assoc ..)

instance : AddCommGroup (S ⟶ T) := inferInstanceAs (AddCommGroup (homGroup S T))

instance : Preadditive (Piece h) where
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

/-- Evaluation. -/
@[instance_reducible] def val (h : c.Retains K) : Piece h ⥤ A where
  obj S := S.cut
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (val h).Additive where
  map_add := by intros; rfl

instance : (val h).Faithful where
  map_injective := fun e ↦ Subtype.ext e

/-- Array arrow represents piece arrow. -/
def Rep (f : S ⟶ T) (r : S.obj ⟶ T.obj) : Prop :=
  (val h).map f ≫ T.cut.arrow = S.cut.arrow ≫ F.map r

lemma exists_rep
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K} {S T : Piece h}
    (f : S ⟶ T) : ∃ r, Rep f r := f.property

namespace Rep

variable {f g : S ⟶ T} {r s : S.obj ⟶ T.obj}

@[reassoc] lemma w
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K} {S T : Piece h} {f : S ⟶ T} {r : S.obj ⟶ T.obj}
    (p : Rep f r) :
    (val h).map f ≫ T.cut.arrow = S.cut.arrow ≫ F.map r := p

lemma eq (p : Rep f r) (q : Rep g s) (e : r = s) : f = g :=
  (val h).map_injective (by rw [← cancel_mono T.cut.arrow, p.w, q.w, e])

lemma id
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K}
    (S : Piece h) : Rep (𝟙 S) (𝟙 _) := by simp [Rep]

lemma zero
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K}
    (S T : Piece h) : Rep (0 : S ⟶ T) 0 := by simp [Rep]

lemma add (p : Rep f r) (q : Rep g s) : Rep (f+g) (r+s) := by simp [Rep,p.w,q.w]

lemma sub (p : Rep f r) (q : Rep g s) : Rep (f-g) (r-s) := by simp [Rep,p.w,q.w]

lemma comp (p : Rep f r) {g : T ⟶ U} {s} (q : Rep g s) : Rep (f ≫ g) (r ≫ s) := by
  rw [Rep, Functor.map_comp_assoc, q.w, p.w_assoc, F.map_comp]

lemma mapsTo (p : Rep f r) : MapsTo (F.map r) S.cut T.cut :=
  mapsTo_iff_zero.mpr (by rw [← assoc, ← p.w]; simp)

lemma zero_iff (p : Rep f r) : f = 0 ↔ MapsTo (F.map r) S.cut ⊥ := by
  rw [mapsTo_iff_le_pull, pull_bot, le_kernel_iff, ← p.w,
    ← (val h).map_injective.eq_iff, ← cancel_mono T.cut.arrow]
  simp

lemma eq_iff (p : Rep f r) (q : Rep g s) : f = g ↔ MapsTo (F.map (r-s)) S.cut ⊥ :=
  sub_eq_zero.symm.trans (p.sub q).zero_iff

end Rep

def restrict (r : S.obj ⟶ T.obj) (m : MapsTo (F.map r) S.cut T.cut) : S ⟶ T :=
  ⟨m.restrict, _, m.restrict_arrow⟩

lemma restrict_rep
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K} {S T : Piece h}
    (r : S.obj ⟶ T.obj) (m) :
    Rep (restrict r m : S ⟶ T) r := m.restrict_arrow

/-- Restrict isomorphism. -/
def iso (i : S.obj ≅ T.obj)
    (e : S.cut.push (F.map i.hom) = T.cut) : S ≅ T where
  hom := restrict i.hom e.le
  inv := restrict i.inv (by
    rw [MapsTo, ← e, ← push_comp, ← F.map_comp, i.hom_inv_id, F.map_id, push_id])
  hom_inv_id := ((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) i.hom_inv_id
  inv_hom_id := ((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) i.inv_hom_id

/-- Whole pieces. -/
@[instance_reducible] def whole (h : c.Retains K) : R ⥤ Piece h where
  obj X := ⟨X, ⊤, h.top X⟩
  map f := restrict f (.top ..)
  map_id _ := (restrict_rep ..).eq (.id _) rfl
  map_comp _ _ := (restrict_rep ..).eq ((restrict_rep ..).comp (restrict_rep ..)) rfl

lemma whole_rep (h : c.Retains K) (r : X ⟶ Y) : Rep ((whole h).map r) r :=
  restrict_rep ..

instance : (whole h).Additive where
  map_add := by intros; exact (whole_rep ..).eq ((whole_rep ..).add (whole_rep ..)) rfl

def ι (S : Piece h) : S ⟶ (whole h).obj S.obj := restrict (𝟙 _) (.top ..)

lemma ι_rep (S : Piece h) : Rep S.ι (𝟙 _) := restrict_rep ..

instance (S : Piece h) : Mono S.ι :=
  (val h).mono_of_mono_map (mono_of_mono_fac S.ι_rep.w)

abbrev ofCut (h : c.Retains K) {a : Subobject (F.obj X)} (ha : a ∈ K X) : Piece h :=
  ⟨X, a, ha⟩

/-- Inclusion of subpiece. -/
def incl {a : Subobject (F.obj S.obj)} (ha : a ∈ K _) (le : a ≤ S.cut) :
    ofCut h ha ⟶ S :=
  restrict (𝟙 _) (by rw [F.map_id]; exact .of_le le)

lemma incl_rep {a} (ha) (le : a ≤ S.cut) :
    Rep (incl ha le) (𝟙 _) := restrict_rep ..

instance : HasZeroObject (Piece h) :=
  ⟨ofCut h (h.bot (𝟙_ R)), (IsZero.iff_id_eq_zero _).mpr
    ((Rep.id _).zero_iff.mpr (.bot ..))⟩

instance : HasBinaryBiproducts (Piece h) := by
  constructor
  intro S T
  let s := BinSum.std S.obj T.obj
  refine BinSum.hasBinaryBiproduct {
    pt := ofCut h (h.sup (h.push s.inl S.mem) (h.push s.inr T.mem))
    fst := restrict s.fst ?_
    snd := restrict s.snd ?_
    inl := restrict s.inl le_sup_left
    inr := restrict s.inr le_sup_right
    inl_fst := ((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) s.inl_fst
    inl_snd := ((restrict_rep ..).comp (restrict_rep ..)).eq (.zero ..) s.inl_snd
    inr_fst := ((restrict_rep ..).comp (restrict_rep ..)).eq (.zero ..) s.inr_fst
    inr_snd := ((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) s.inr_snd
    total := (((restrict_rep ..).comp (restrict_rep ..)).add
      ((restrict_rep ..).comp (restrict_rep ..))).eq (.id _) s.total
  }
  all_goals
    rw [MapsTo.sup_left_iff, ← MapsTo.comp_push, ← MapsTo.comp_push]
    simp only [← F.map_comp]
    simp [MapsTo]

variable {f : S ⟶ T} {r : S.obj ⟶ T.obj}

lemma Rep.image (p : Rep f r) :
    (imageSubobject ((val h).map f)).push T.cut.arrow = S.cut.push (F.map r) := by
  rw [← image_comp, p.w]
  rfl

lemma Rep.kernel (p : Rep f r) :
    (kernelSubobject ((val h).map f)).push S.cut.arrow =
      S.cut ⊓ kernelSubobject (F.map r) := by
  have e := congrArg (fun x ↦ kernelSubobject x) p.w
  rw [kernel_comp, kernel_comp, kernel_eq_bot_iff.mpr (show Mono T.cut.arrow from inferInstance),
    pull_bot] at e
  rw [e, push_pull, image_arrow]

instance val_mono_incl {a} (ha) (le : a ≤ S.cut) :
    Mono ((val h).map (incl ha le)) :=
  mono_of_mono_fac (incl_rep ha le).w

instance {a} (ha) (le : a ≤ S.cut) : Mono (incl ha le) :=
  (val h).mono_of_mono_map inferInstance

lemma kerCut
    {R A : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory A] [Abelian A] [Length A] {F : R ⥤ A} [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
    {h : c.Retains K}
    (S : Piece h) {Y} (r : S.obj ⟶ Y) :
    S.cut ⊓ kernelSubobject (F.map r) ∈ K _ :=
  h.inf S.mem (by rw [← pull_bot]; exact h.pull _ (h.bot _))

abbrev kerIncl (S : Piece h) {Y} (r : S.obj ⟶ Y) : ofCut h (S.kerCut r) ⟶ S :=
  incl _ inf_le_left


lemma Rep.kerIncl_zero (p : Rep f r) : S.kerIncl r ≫ f = 0 := by
  rw [((incl_rep ..).comp p).zero_iff, id_comp, mapsTo_iff_le_pull, pull_bot]
  exact inf_le_right

def Rep.isKernel (p : Rep f r) : IsLimit (KernelFork.ofι _ p.kerIncl_zero) :=
  KernelFork.IsLimit.ofι' _ _ fun g hg ↦ Nonempty.some (by
    obtain ⟨s,q⟩ := exists_rep g
    have := (q.comp p).zero_iff.mp hg
    rw [F.map_comp, MapsTo.comp_pull, pull_bot] at this
    exact ⟨restrict s (MapsTo.inf_right_iff.mpr ⟨q.mapsTo,this⟩),
      ((restrict_rep ..).comp (incl_rep ..)).eq q (comp_id _)⟩)

instance : HasKernels (Piece h) where
  has_limit f := by obtain ⟨r,p⟩ := exists_rep f; exact ⟨_, p.isKernel⟩

instance : HasFiniteLimits (Piece h) :=
  have : HasFiniteProducts (Piece h) := hasFiniteProducts_of_has_binary_and_terminal
  have : HasEqualizers (Piece h) := Preadditive.hasEqualizers_of_hasKernels
  hasFiniteLimits_of_hasEqualizers_and_finite_products

instance : PreservesFiniteLimits (val h) := by
  have : ∀ {S T : Piece h} (f : S ⟶ T), PreservesLimit (parallelPair f 0) (val h) := by
    intro S T f
    obtain ⟨r,p⟩ := exists_rep f
    refine preservesLimit_of_preserves_limit_cone p.isKernel
      ((isLimitMapConeForkEquiv' (val h) _).symm ?_)
    let s := (ShortComplex.mk _ _ p.kerIncl_zero).map (val h)
    have : Mono s.f := inferInstanceAs (Mono ((val h).map (S.kerIncl r)))
    refine (s.exact_iff_image_eq_kernel.mpr (push_injective S.cut.arrow ?_)).fIsKernel
    change (imageSubobject ((val h).map (S.kerIncl r))).push _ =
      (kernelSubobject ((val h).map f)).push _
    rw [(incl_rep ..).image, p.kernel, F.map_id, push_id]
  exact Functor.preservesFiniteLimits_of_preservesKernels _

end Piece

end BSD.H.Bundles.Cyl.Retains

end OAI.NumberTheory.BirchSwinnertonDyer
