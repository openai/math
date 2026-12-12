import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Small.Set
import Mathlib.Order.Filter.Tendsto

/-!
The club filter selects small full subcategories in which diagrams on finitely many objects remain
connected by zigzags.
-/

/-! ## Strict homotopy equivalence of categories and small zigzag tests -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
universe v v' v'' v''' u u' u'' u''' w w' z z'

variable {C : Type u} {D : Type u'} {E : Type u''} {K : Type u'''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E] [Category.{v'''} K]

/-- Two-sided inverse up to zigzags. -/
def ZigzagEquivalence (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Zigzag (F ⋙ G) (𝟭 C) ∧ Zigzag (G ⋙ F) (𝟭 D)

structure DiagramConnected (C : Type u) [Category.{v} C] : Prop where
  nonempty : Nonempty C
  zigzag {K : Type} [SmallCategory K] (x y : K ⥤ C) : Zigzag x y

lemma zigzag_whiskerLeft (F : C ⥤ D) {G G' : D ⥤ E} (z : Zigzag G G') :
    Zigzag (F ⋙ G) (F ⋙ G') :=
  zigzag_obj_of_zigzag ((whiskeringLeft ..).obj F) z

lemma zigzag_whiskerRight {F F' : C ⥤ D} (z : Zigzag F F') (G : D ⥤ E) :
    Zigzag (F ⋙ G) (F' ⋙ G) :=
  zigzag_obj_of_zigzag ((whiskeringRight ..).obj G) z

lemma zigzag_obj {F F' : C ⥤ D} (z : Zigzag F F') (x : C) :
    Zigzag (F.obj x) (F'.obj x) :=
  zigzag_obj_of_zigzag ((evaluation ..).obj x) z

namespace ZigzagEquivalence
variable {F F' : C ⥤ D} {G : D ⥤ E}

lemma id : ZigzagEquivalence (𝟭 C) :=
  ⟨𝟭 C, .refl _, .refl _⟩

lemma equiv (e : C ≌ D) : ZigzagEquivalence e.functor :=
  ⟨e.inverse, .of_inv e.unitIso.hom, .of_hom e.counitIso.hom⟩

lemma equivalence (F : C ⥤ D) [F.IsEquivalence] : ZigzagEquivalence F :=
  equiv F.asEquivalence

lemma of_zigzag (z : Zigzag F F') (h : ZigzagEquivalence F') : ZigzagEquivalence F := by
  obtain ⟨G, η, ε⟩ := h
  exact ⟨G, (zigzag_whiskerRight z G).trans η, (zigzag_whiskerLeft G z).trans ε⟩

lemma zigzag_iff (z : Zigzag F F') : ZigzagEquivalence F ↔ ZigzagEquivalence F' :=
  ⟨of_zigzag z.symm, of_zigzag z⟩

lemma comp (h : ZigzagEquivalence F) (g : ZigzagEquivalence G) : ZigzagEquivalence (F ⋙ G) := by
  obtain ⟨f, i, e⟩ := h
  obtain ⟨g, a, b⟩ := g
  exact ⟨g ⋙ f, (zigzag_whiskerLeft F (zigzag_whiskerRight a f)).trans i,
      (zigzag_whiskerLeft g (zigzag_whiskerRight e G)).trans b⟩

lemma right_iff (h : ZigzagEquivalence F) : ZigzagEquivalence (F ⋙ G) ↔ ZigzagEquivalence G := by
  refine ⟨fun u => ?_, h.comp⟩
  obtain ⟨f, i, e⟩ := h
  exact of_zigzag (zigzag_whiskerRight e.symm G) ((show ZigzagEquivalence f from ⟨F, e, i⟩).comp u)

lemma mk' {g f : D ⥤ C} (i : Zigzag (F ⋙ f) (𝟭 C)) (e : Zigzag (g ⋙ F) (𝟭 D)) :
    ZigzagEquivalence F :=
  let z : Zigzag f g := (zigzag_whiskerRight e.symm f).trans (zigzag_whiskerLeft g i)
  ⟨f, i, (zigzag_whiskerRight z F).trans e⟩

lemma middle {L : E ⥤ K} (h : ZigzagEquivalence (F ⋙ G)) (g : ZigzagEquivalence (G ⋙ L)) :
    ZigzagEquivalence G := by
  obtain ⟨f, -, e⟩ := h
  obtain ⟨g, i, -⟩ := g
  exact mk' (f := L ⋙ g) (g := f ⋙ F) i e

lemma diagram (h : ZigzagEquivalence F) (K : Type u''') [Category.{v'''} K] :
    ZigzagEquivalence ((whiskeringRight K C D).obj F) := by
  obtain ⟨G, i, e⟩ := h
  exact ⟨(whiskeringRight K D C).obj G,
    zigzag_obj_of_zigzag (whiskeringRight K C C) i,
    zigzag_obj_of_zigzag (whiskeringRight K D D) e⟩

lemma obj_iff (h : ZigzagEquivalence F) {x y : C} :
    Zigzag (F.obj x) (F.obj y) ↔ Zigzag x y := by
  refine ⟨fun z => ?_, zigzag_obj_of_zigzag F⟩
  obtain ⟨G, i, _⟩ := h
  exact (zigzag_obj i.symm x).trans ((zigzag_obj_of_zigzag G z).trans (zigzag_obj i y))

lemma surj (h : ZigzagEquivalence F) (y : D) : ∃ x, Zigzag (F.obj x) y := by
  obtain ⟨G, _, e⟩ := h
  exact ⟨_, zigzag_obj e y⟩

lemma diagramConnected_of (h : ZigzagEquivalence F) (d : DiagramConnected D) :
    DiagramConnected C where
  nonempty := ⟨(h.surj d.nonempty.some).choose⟩
  zigzag _ _ := (h.diagram _).obj_iff.mp (d.zigzag _ _)

lemma diagramConnected (h : ZigzagEquivalence F) : DiagramConnected C ↔ DiagramConnected D := by
  refine ⟨?_, h.diagramConnected_of⟩
  obtain ⟨G, i, e⟩ := h
  exact (show ZigzagEquivalence G from ⟨F, e, i⟩).diagramConnected_of

end ZigzagEquivalence

lemma DiagramConnected.mk' (h : ∀ K : Type, ∀ [SmallCategory K], IsConnected (K ⥤ C)) :
    DiagramConnected C where
  nonempty :=
    have := h (Discrete Unit)
    ⟨(Classical.arbitrary (Discrete Unit ⥤ C)).obj ⟨()⟩⟩
  zigzag {K} _ := have := h K; isPreconnected_zigzag

end

end OAI.CategoryTheory.DG

/-! ## A filter for restricting to small subsets -/

namespace OAI.CategoryTheory.DG

noncomputable section

open Set Filter
variable {X Y I : Type*}

private def MemClubFilter (P : Set X → Prop) : Prop :=
  ∃ f : Set X → Set X, (∀ S : Set X, Small.{0} S → Small.{0} (f S)) ∧
    ∀ S : ℕ → Set X, Monotone S → (∀ n, Small.{0} (S n)) →
      (∀ n, f (S n) ⊆ S (n+1)) → P (⋃ n, S n)

def clubFilter (X : Type*) : Filter (Set X) where
  sets := {P | MemClubFilter P}
  univ_sets := ⟨id, fun _ h => h, fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f, s, u⟩ e
    exact ⟨f, s, fun S m h t => e (u S m h t)⟩

  inter_sets := by
    rintro _ _ ⟨f, d, u⟩ ⟨g, e, v⟩
    exact ⟨fun S => f S ∪ g S,
      fun S h => have := d S h; have := e S h; small_union _ _,
      fun S m h t => ⟨u S m h fun n => subset_union_left.trans (t n),
        v S m h fun n => subset_union_right.trans (t n)⟩⟩

instance : (clubFilter X).NeBot := by
  constructor
  intro e
  have : ∀ᶠ _ in clubFilter X, False := by simp [e]
  obtain ⟨f, d, u⟩ := this
  let S : ℕ → Set X := Nat.rec ∅ (fun _ s => s ∪ f s)
  have h (n : ℕ) : Small.{0} {x // x ∈ S n} := by
    induction n with
    | zero => exact (small_empty (α := X))
    | succ n ih =>
      exact @small_union X (S n) (f (S n)) ih (d (S n) ih)
  exact u S (monotone_nat_of_le_succ fun _ => subset_union_left) h
    fun _ => subset_union_right

namespace clubFilter

lemma small (X : Type*) : ∀ᶠ S : Set X in clubFilter X, Small.{0} S :=
  ⟨id, fun _ h => h, fun S _ _ _ => small_iUnion S⟩

lemma subset (A : Set X) [Small.{0} A] : ∀ᶠ S in clubFilter X, A ⊆ S :=
  ⟨fun _ => A, fun _ _ => inferInstance, fun S _ _ h =>
    (h 0).trans (subset_iUnion S _)⟩

lemma mem (x : X) : ∀ᶠ S in clubFilter X, x ∈ S :=
  (subset {x}).mono fun _ h => h rfl

lemma capture {S : ℕ → Set X} (m : Monotone S) {A : Set X} (a : A.Finite)
    (e : A ⊆ ⋃ n, S n) : ∃ n, A ⊆ S n := by
  induction A, a using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x A _ _ ih =>
    obtain ⟨n, h⟩ := ih ((subset_insert _ _).trans e)
    obtain ⟨k, u⟩ := mem_iUnion.mp (e (mem_insert x A))
    exact ⟨max n k, insert_subset (m (le_max_right ..) u)
      (h.trans (m (le_max_left ..)))⟩

/-- Diagonal intersection. Parameter `i` is available in `S` as soon as a finite subset, its
support, is in `S`. -/
lemma diagonal (supp : I → Set X) (fin : ∀ i, (supp i).Finite)
    (sml : ∀ S : Set X, Small.{0} S → Small.{0} {i // supp i ⊆ S})
    {P : Set X → I → Prop} (h : ∀ i, ∀ᶠ S in clubFilter X, P S i) :
    ∀ᶠ S in clubFilter X, ∀ i, supp i ⊆ S → P S i := by
  change ∀ i, MemClubFilter (P · i) at h
  choose f d u using h
  refine ⟨fun S => ⋃ i : {i // supp i ⊆ S}, f i S, fun S e => ?_, ?_⟩
  · have := sml S e
    have : ∀ i : {i // supp i ⊆ S}, Small.{0} (f i S) := fun i => d i S e
    exact small_iUnion _
  intro S m s t i sub
  obtain ⟨k, inc⟩ := capture m (fin i) sub
  have tail : (⋃ n, S n) = ⋃ n, S (k+n) :=
    Subset.antisymm (iUnion_subset fun n =>
      subset_trans (m (Nat.le_add_left n k)) (subset_iUnion (fun n => S (k+n)) n))
      (iUnion_subset fun _ => subset_iUnion S _)
  rw [tail]
  apply u i _ (fun _ _ e => m (Nat.add_le_add_left e k)) (fun _ => s _)

  intro n x hx
  exact t (k+n) (mem_iUnion.mpr
    ⟨⟨i, inc.trans (m (Nat.le_add_right k n))⟩, hx⟩)

lemma all {P : Set X → I → Prop} [Small.{0} I]
    (h : ∀ i, ∀ᶠ S in clubFilter X, P S i) :
    ∀ᶠ S in clubFilter X, ∀ i, P S i :=
  (diagonal (fun _ => ∅) (fun _ => finite_empty) (fun _ _ => inferInstance) h).mono
    fun _ t i => t i (empty_subset _)

/-- Diagonalize over elements already included. -/
lemma each {P : Set X → X → Prop} (h : ∀ x, ∀ᶠ S in clubFilter X, P S x) :
    ∀ᶠ S in clubFilter X, ∀ x ∈ S, P S x := by
  have s (S : Set X) (e : Small.{0} S) : Small.{0} {x // {x} ⊆ S} := by
    simpa only [singleton_subset_iff] using e
  exact (diagonal _ finite_singleton s h).mono
    fun _ t x hx => t x (singleton_subset_iff.mpr hx)

/-- Diagonalize over finite tuples. -/
lemma tuple [Finite I] {P : Set X → (I → X) → Prop}
    (h : ∀ x, ∀ᶠ S in clubFilter X, P S x) :
    ∀ᶠ S in clubFilter X, ∀ x, (∀ i, x i ∈ S) → P S x := by
  have : Small.{0} I :=
    let e := Finite.exists_equiv_fin I
    small_map e.choose_spec.some
  refine (diagonal range (fun _ => finite_range _) ?_ h).mono
    (fun _ t x hx => t x (range_subset_iff.mpr hx))

  intro S s
  apply small_of_injective (β := I → S)
    (f := fun x i => ⟨x.val i, x.property ⟨i, rfl⟩⟩)
  exact fun _ _ e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i))

lemma preimage (g : Y → X)
    (h : ∀ S : Set X, Small.{0} S → Small.{0} (g ⁻¹' S)) :
    Tendsto (fun S => g ⁻¹' S) (clubFilter X) (clubFilter Y) := by
  rintro P ⟨f, d, u⟩
  refine ⟨fun S => g '' f (g ⁻¹' S), fun S s => ?_, ?_⟩
  · have := d _ (h S s)
    exact small_image _ _
  intro S m s t
  change g ⁻¹' (⋃ n, S n) ∈ P
  rw [preimage_iUnion]
  exact u _ (fun _ _ q => preimage_mono (m q)) (fun _ => h _ (s _))
    (fun n y hy => t n ⟨y, hy, rfl⟩)

end clubFilter

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
universe v v' v'' v''' u u' u'' u''' w w' z z'

variable {C : Type u} {D : Type u'} {E : Type u''} {K : Type u'''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E] [Category.{v'''} K]

open Set Filter

structure FiniteDiagramConnected (C : Type u) [Category.{v} C] : Prop where
  nonempty : Nonempty C
  zigzag {I : Type} [SmallCategory I] [Finite I] (u v : I ⥤ C) : Zigzag u v

lemma ZigzagEquivalence.finiteDiagramConnectedOf {F : C ⥤ D} (h : ZigzagEquivalence F)
    (d : FiniteDiagramConnected D) :
    FiniteDiagramConnected C where
  nonempty := ⟨(h.surj d.nonempty.some).choose⟩
  zigzag _ _ := (h.diagram _).obj_iff.mp (d.zigzag _ _)

lemma ZigzagEquivalence.finiteDiagramConnected {F : C ⥤ D} (h : ZigzagEquivalence F) :
    FiniteDiagramConnected C ↔ FiniteDiagramConnected D := by
  refine ⟨?_, h.finiteDiagramConnectedOf⟩
  obtain ⟨G, i, e⟩ := h
  exact (show ZigzagEquivalence G from ⟨F, e, i⟩).finiteDiagramConnectedOf

lemma DiagramConnected.ess [EssentiallySmall.{0} K] (h : DiagramConnected C) (x y : K ⥤ C) :
    Zigzag x y :=
  let e := equivSmallModel.{0} K
  let i : Zigzag (𝟭 _) (e.functor ⋙ e.inverse) := .of_hom e.unitIso.hom
  (zigzag_whiskerRight i x).trans ((zigzag_whiskerLeft e.functor
    (h.zigzag (e.inverse ⋙ x) (e.inverse ⋙ y))).trans (zigzag_whiskerRight i.symm y))

namespace clubFilter

abbrev sub (A : Set C) : ObjectProperty C := fun x => x ∈ A

lemma small_sub (A : Set C) [h : Small.{0} A] : Small.{0} (sub A).FullSubcategory :=
  have : ObjectProperty.Small.{0} (sub A) := h
  inferInstance

lemma ess_sub (A : Set C) [h : Small.{0} A] [LocallySmall.{0} C] :
    EssentiallySmall.{0} (sub A).FullSubcategory :=
  have : ObjectProperty.Small.{0} (sub A) := h
  inferInstance

lemma lift_zz [Small.{0} K] {x y : K ⥤ C} (z : Zigzag x y) :
    ∀ᶠ S in clubFilter C, ∀ hx hy, Zigzag ((sub S).lift x hx) ((sub S).lift y hy) := by
  induction z with
  | refl => exact .of_forall fun _ _ _ => Zigzag.refl _
  | @tail y w _ s ih =>
    refine (ih.and (all fun i => mem (y.obj i))).mono fun S ⟨h, hy⟩ hx hw =>
      (h hx hy).trans (.of_zag ?_)
    apply zag_of_zag_obj ((whiskeringRight ..).obj (sub S).ι)
    exact s

omit [Category.{v} C] in
lemma on_finite {P : Set C → Set C → Prop}
    (h : ∀ (A : Set C), A.Finite → ∀ᶠ S in clubFilter C, P S A) :
    ∀ᶠ S in clubFilter C, ∀ A : Set C, A.Finite → A ⊆ S → P S A := by
  let f : {A : Set C // A.Finite} → Set C := Subtype.val
  refine (diagonal f Subtype.property ?_ (fun A => h (f A) A.2)).mono
    (fun _ g A a => g ⟨A, a⟩)
  intro S s
  exact small_of_injective (β := ↥(𝒫 S)) (f := fun A => ⟨f A.1, A.2⟩)
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(𝒫 S) => z.val) e)))

end clubFilter

open clubFilter

lemma DiagramConnected.finiteDiagramConnected [LocallySmall.{0} C] (h : DiagramConnected C) :
    ∀ᶠ S in clubFilter C, FiniteDiagramConnected (sub S).FullSubcategory := by
  obtain ⟨b⟩ := h.nonempty
  have collapse (A : Set C) (a : A.Finite) :
      ∀ᶠ S in clubFilter C, ∀ hi hc, Zigzag ((sub S).lift (sub A).ι hi)
        ((sub S).lift ((const _).obj b) hc) := by
    have : Finite A := a
    have : Small.{0} A := small_map (Finite.exists_equiv_fin A).choose_spec.some
    have := small_sub A
    have := ess_sub A
    exact lift_zz (h.ess _ _)

  refine ((on_finite collapse).and (clubFilter.mem b)).mono fun S ⟨col, hb⟩ => ?_
  let t : (sub S).FullSubcategory := ⟨b, hb⟩
  refine ⟨⟨t⟩, ?_⟩
  intro I _ _ u v
  have conn (w : I ⥤ (sub S).FullSubcategory) : Zigzag w ((const I).obj t) := by
    let w' := w ⋙ (sub S).ι
    let A := Set.range w'.obj
    have inc : A ⊆ S := range_subset_iff.mpr fun i => (w.obj i).property
    exact zigzag_whiskerLeft ((sub A).lift w' (fun _ => ⟨_, rfl⟩))
      (col A (finite_range _) inc (fun x => inc x.property) (fun _ => hb))
  exact (conn u).trans (conn v).symm

end

end OAI.CategoryTheory.DG
