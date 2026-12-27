module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankCat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  {X Y Z W : DSeq C} {A B D : C}
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


namespace DSeq


variable {d : ℝ} {k l : ℤ}

/-! ### The core -/

def coreMap (f : A ⟶ B) : core A ⟶ core B :=
  ⟨.core f, (show Mat.Nondec _ from fun _ _ _ => le_rfl).drop.literal⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem coreMap_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : A ⟶ B) (u v) : coreMap f u v = f := rfl

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem coreMap_of_hom
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : core A ⟶ core B) : coreMap (f () ()) = f :=
  hom_ext' (by rintro ⟨⟩ ⟨⟩; rfl)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem coreMap_injective
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] : Function.Injective (coreMap (A:=A) (B:=B)) :=
  fun _ _ h => ent_congr h () ()

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem coreMap_drop
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : A ⟶ B) : (coreMap f).Drop 0 :=
  (show Mat.Nondec _ from fun _ _ _ => le_rfl).drop

abbrev coreFunctor (C : Type u₀) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] :
    C ⥤ DSeq C where
  obj := core
  map := coreMap
  map_id A := hom_ext' (by rintro ⟨⟩ ⟨⟩; simp)
  map_comp f g := hom_ext (Mat.comp_single 0 0 0 f g).symm

instance : (coreFunctor C).Faithful := ⟨fun h => coreMap_injective h⟩

instance : (coreFunctor C).Full where
  map_surjective f := ⟨_, coreMap_of_hom f⟩

instance : (coreFunctor C).Additive where
  map_add := by intros; rfl

@[simp] theorem coreMap_id : coreMap (𝟙 A) = 𝟙 _ :=
  (coreFunctor C).map_id A

@[reassoc (attr := simp)] theorem coreMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    coreMap f ≫ coreMap g = coreMap (f ≫ g) :=
  ((coreFunctor C).map_comp f g).symm

@[simp] theorem coreMap_zero : coreMap (0 : A ⟶ B) = 0 := rfl

theorem coreMap_add (f g : A ⟶ B) : coreMap (f + g) = coreMap f + coreMap g := rfl

theorem coreMap_neg (f : A ⟶ B) : coreMap (-f) = -(coreMap f) := rfl

theorem coreMap_sub (f g : A ⟶ B) : coreMap (f - g) = coreMap f - coreMap g := rfl

theorem coreMap_sum {I : Type*} (s : Finset I) (f : I → (A ⟶ B)) :
    coreMap (∑ i ∈ s, f i) = ∑ i ∈ s, coreMap (f i) :=
  map_sum (coreFunctor C).mapAddHom _ _

theorem comp_core_apply (f : X ⟶ core A) (g : core A ⟶ Y) (y x) :
    (f ≫ g) y x = f () x ≫ g y () :=
  comp_eq_single f g () (fun _ h => (h (Subsingleton.elim ..)).elim)

@[simp] theorem coreMap_comp_apply (f : A ⟶ B) (g : core B ⟶ Y) (y u) :
    (coreMap f ≫ g) y u = f ≫ g y () := comp_core_apply ..

@[simp] theorem comp_coreMap_apply (f : X ⟶ core A) (g : A ⟶ B) (u x) :
    (f ≫ coreMap g) u x = f () x ≫ g := comp_core_apply ..

/-! ### Columns and rows -/

variable (X)

def col (f : ∀ x, A ⟶ X.obj x)
    (h : ∃ k, ∀ x, f x ≠ 0 → k ≤ X.d x) : core A ⟶ X where
  mat := .of fun x _ => f x
  literal := {
    fwd := fun _ => h.imp (fun _ i x _ e _ => i x e)
    bwd := fun _ => ⟨1, fun _ _ _ g => (not_le_of_gt (by exact Int.one_pos) g).elim⟩ }

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem col_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : ∀ x, A ⟶ X.obj x) (h x u) :
    X.col f h x u = f x := rfl

def row (f : ∀ x, X.obj x ⟶ A)
    (h : ∃ k, ∀ x, f x ≠ 0 → X.d x < k) : X ⟶ core A where
  mat := .of fun _ x => f x
  literal := {
    fwd := fun _ => ⟨0, fun _ _ _ _ => le_rfl⟩
    bwd := fun _ => h.imp (fun _ i _ x e g => ((i x e).not_ge g).elim) }

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem row_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : ∀ x, X.obj x ⟶ A) (h u x) :
    X.row f h u x = f x := rfl

def ιCore (x) : core (X.obj x) ⟶ X :=
  X.col (fun y => Mat.id X y x) ⟨X.d x, fun _ e => Mat.Nondec.id X e⟩

def πCore (y) : X ⟶ core (X.obj y) :=
  X.row (fun x => Mat.id X y x) ⟨X.d y + 1, fun _ e => Int.lt_add_one_iff.mpr (Mat.Nondec.id X e)⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem ιCore_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (x y u) : X.ιCore x y u = Mat.id X y x := rfl
omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem πCore_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (y u x) : X.πCore y u x = Mat.id X y x := rfl

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem ιCore_drop
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (x) : (X.ιCore x).Drop (-(X.d x : ℝ)) := by
  intro y u h
  simpa using Mat.Nondec.id X (j := x) (i := y) h

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem πCore_drop
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (y) : (X.πCore y).Drop (X.d y : ℝ) := by
  intro u x h
  simpa using Mat.Nondec.id X (j := x) (i := y) h

variable {X}

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem col_ext
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {f g : core A ⟶ X} (h : ∀ x, f x () = g x ()) : f = g :=
  hom_ext' (by rintro x ⟨⟩; apply h)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem row_ext
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {f g : X ⟶ core A} (h : ∀ x, f () x = g () x) : f = g :=
  hom_ext' (by rintro ⟨⟩; exact h)

@[simp] theorem ιCore_comp_apply (x) (f : X ⟶ Y) (y u) :
    (X.ιCore x ≫ f) y u = f y x := by
  rw [comp_eq_single _ _ x]
  · simp
  intro z h
  simp [h]

@[simp] theorem comp_πCore_apply (f : X ⟶ Y) (y u x) :
    (f ≫ Y.πCore y) u x = f y x := by
  rw [comp_eq_single _ _ y]
  · simp
  intro z h
  simp [Ne.symm h]

@[reassoc (attr := simp)] theorem ιCore_πCore (x : X.ι) :
    X.ιCore x ≫ X.πCore x = 𝟙 _ :=
  col_ext (by rintro ⟨⟩; simp)

@[reassoc] theorem ιCore_πCore_ne {x y : X.ι} (h : x ≠ y) :
    X.ιCore x ≫ X.πCore y = 0 :=
  col_ext (by rintro ⟨⟩; simp [Ne.symm h])

@[reassoc] theorem ιCore_comp_row (x) (f : X ⟶ core A) :
    X.ιCore x ≫ f = coreMap (f () x) :=
  col_ext (by rintro ⟨⟩; simp)

@[reassoc] theorem col_comp_πCore (f : core A ⟶ Y) (y) :
    f ≫ Y.πCore y = coreMap (f y ()) :=
  col_ext (by rintro ⟨⟩; simp)

@[reassoc] theorem sandwich (x) (f : X ⟶ Y) (y) :
    X.ιCore x ≫ f ≫ Y.πCore y = coreMap (f y x) :=
  col_ext (by rintro ⟨⟩; simp)

theorem ιCore_ext {f g : X ⟶ Y} (h : ∀ x, X.ιCore x ≫ f = X.ιCore x ≫ g) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h x) y ()

theorem πCore_ext {f g : X ⟶ Y} (h : ∀ y, f ≫ Y.πCore y = g ≫ Y.πCore y) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h y) () x

theorem ιCore_allows (x) : (X.ιCore x).Allows 0 (X.d x) :=
  (X.ιCore_drop x).allows (by simp)

theorem allows_iff (f : X ⟶ Y) :
    f.Allows k l ↔ ∀ x, k ≤ X.d x → (X.ιCore x ≫ f).Allows 0 l :=
  ⟨fun h x hx => ((ιCore_allows x).mono le_rfl hx).comp h,
    fun h _ x e hx => h x hx (by simpa using e) (show 0 ≤ (core _).d () from le_rfl)⟩

/-- Construct a map by giving its columns, with continuity estimate. -/
def fromCols (f : ∀ x, core (X.obj x) ⟶ Y)
    (h : ∀ l, ∃ k, ∀ x, k ≤ X.d x → (f x).Allows 0 l) : X ⟶ Y where
  mat := .of fun y x => f x y ()
  literal := {
    bwd := fun l => (h l).imp fun _ a _ x e hx => a x hx e le_rfl
    fwd := by
      intro k
      obtain ⟨K,a⟩ := h 0
      obtain ⟨s,b⟩ := Mat.Nondec.exists_span X.toShape k K
      choose l hl using fun x => (f x).literal.fwd 0
      obtain ⟨L,bL⟩ := ((s.finite_toSet).image l).bddBelow
      refine ⟨min 0 L, fun y x e hx => ?_⟩
      rcases le_total K (X.d x) with g|g
      · exact min_le_of_left_le (a x g e le_rfl)
      · have q := @hl x y () e le_rfl
        exact min_le_of_right_le ((bL ⟨x,b x hx g,rfl⟩).trans q)
  }

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem fromCols_apply
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : ∀ x, core (X.obj x) ⟶ Y) (h y x) :
    fromCols f h y x = f x y () := rfl

@[reassoc (attr := simp)] theorem ιCore_fromCols (f : ∀ x, core (X.obj x) ⟶ Y) (h x) :
    X.ιCore x ≫ fromCols f h = f x :=
  col_ext (by simp)

/-! ### Diagonal maps -/

variable {S : Shape} {a b c : S.ι → C}

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Nondec.diag
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {S : Shape} {a b : S.ι → C}
    (f : ∀ i, a i ⟶ b i) :
    (Mat.diag f).Nondec := by
  intro i j h
  by_cases e : i = j
  · subst j; exact le_rfl
  · exact (h (Mat.diag_ne _ e)).elim

def diag (f : ∀ i, a i ⟶ b i) : (⟨S,a⟩ : DSeq C) ⟶ ⟨S,b⟩ :=
  ⟨.diag f, (Mat.Nondec.diag f).drop.literal⟩

theorem diag_drop (f : ∀ i, a i ⟶ b i) : (diag f).Drop 0 :=
  (Mat.Nondec.diag f).drop

@[simp] theorem diag_self (f : ∀ i, a i ⟶ b i) (i : S.ι) : diag f i i = f i :=
  Mat.diag_self ..

@[simp] theorem diag_ne (f : ∀ i, a i ⟶ b i) {i j : S.ι} (h : i ≠ j) : diag f i j = 0 :=
  Mat.diag_ne _ h

@[simp] theorem diag_comp_apply (f : ∀ i, a i ⟶ b i) (g : (⟨S,b⟩ : DSeq C) ⟶ Z) (i j) :
    (diag f ≫ g) i j = f j ≫ g i j :=
  Mat.diag_comp_apply ..

@[simp] theorem comp_diag_apply (f : X ⟶ ⟨S,a⟩) (g : ∀ i, a i ⟶ b i) (i j) :
    (f ≫ diag g) i j = f i j ≫ g i :=
  Mat.comp_diag_apply ..

@[reassoc (attr := simp)] theorem diag_comp (f : ∀ i, a i ⟶ b i) (g : ∀ i, b i ⟶ c i) :
    diag f ≫ diag g = diag (fun i => f i ≫ g i) :=
  hom_ext' fun i j => by
    by_cases e : i = j
    · subst j; simp
    · simp [e]

@[simp] theorem diag_id : diag (fun i => 𝟙 (a i)) = 𝟙 _ := rfl

@[reassoc (attr := simp)] theorem ιCore_diag (f : ∀ i, a i ⟶ b i) (i) :
    (mk S a).ιCore i ≫ diag f = coreMap (f i) ≫ (mk S b).ιCore i :=
  col_ext fun j => by
    by_cases e : j = i
    · subst j; simp
    · simp [e]

@[reassoc (attr := simp)] theorem diag_πCore (f : ∀ i, a i ⟶ b i) (i) :
    diag f ≫ (mk S b).πCore i = (mk S a).πCore i ≫ coreMap (f i) :=
  row_ext fun j => by
    by_cases e : i = j
    · subst j; simp
    · simp [e]

end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
