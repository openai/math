import OAI.CategoryTheory.DG.HomotopyFinality

/-!
We characterize weak contractibility by extending maps from simplex boundaries in the homotopy
category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

theorem DerivedHom.comp_terminal {z : C} (t : IsTerminal z) {x y : C} (f : DerivedHom x y) :
    f ≫ ho (t.from _) = ho (t.from _) := by
  induction f using DerivedHom.induct with
  | arr a => rw [← ho_comp]; exact congrArg ho (t.hom_ext ..)
  | rev w =>
    rw [← cancel_epi w.isoHo.hom, Iso.hom_inv_id_assoc, WeakEq.isoHo_hom, ← ho_comp]
    exact congrArg ho (t.hom_ext ..)
  | comp f g ih jh => rw [assoc, jh, ih]

def terminalHo {z : C} (t : IsTerminal z) : IsTerminal (Ho.of z) :=
  IsTerminal.ofUniqueHom (fun _ => ho (t.from _))
    (fun x f => by
      have := DerivedHom.comp_terminal t f
      rwa [t.hom_ext (t.from z) (𝟙 z), ho_id, comp_id] at this)

namespace SimplicialHomotopy

open SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

theorem loc_extend {A H : Type*} [Category* A] [Category* H] [ModelCategory A]
    (L : A ⥤ H) [L.IsLocalization (_root_.HomotopicalAlgebra.weakEquivalences A)]
    {X Y Z : A} [IsCofibrant X] [IsFibrant Z]
    (i : X ⟶ Y) [Cofibration i] (a : X ⟶ Z) (b : L.obj Y ⟶ L.obj Z)
    (h : L.map i ≫ b = L.map a) :
    ∃ c : Y ⟶ Z, i ≫ c = a ∧ L.map c = b := by
  have := isCofibrant_of_cofibration i
  obtain ⟨b, rfl⟩ := map_surjective_of_isLocalization L Y Z b
  rw [← L.map_comp] at h
  obtain ⟨P, t, ⟨s⟩⟩ := ((RightHomotopyRel.iff_map_eq L X Z).mpr h).exists_good_pathObject
  obtain ⟨c, p, e⟩ := PathObject.RightHomotopy.homotopy_extension s i b rfl
  refine ⟨c, ?_, ((RightHomotopyRel.iff_map_eq L Y Z).mp
    (PathObject.RightHomotopy.rightHomotopyRel p)).symm⟩
  rw [← p.h₁, ← assoc, e, s.h₁]

universe u

local instance cofibrant (X : SSet.{u}) : IsCofibrant X :=
  ⟨show Mono (initial.to X) from inferInstance⟩

theorem ho_surj {X Y : SSet.{u}} [KanComplex Y] (f : DerivedHom X Y) :
    ∃ a : X ⟶ Y, ho a = f :=
  map_surjective_of_isLocalization (_root_.HomotopicalAlgebra.weakEquivalences _).Q X Y f

theorem ho_extend {X Y Z : SSet.{u}} [KanComplex Z] (i : X ⟶ Y) [m : Mono i]
    (a : X ⟶ Z) (b : DerivedHom Y Z) (h : ho i ≫ b = ho a) :
    ∃ c : Y ⟶ Z, i ≫ c = a ∧ ho c = b := by
  have : Cofibration i := ⟨m⟩
  exact loc_extend (_root_.HomotopicalAlgebra.weakEquivalences _).Q i a b h

instance (Z : SSet.{u}) : IsIso (ho (toKan.app Z)) :=
  WeakEq.isIso (toKan_trivial Z).2

/-- Boundary test for weak contractibility. -/
theorem contractible_of_extend (Z : SSet.{u})
    (h : ∀ n (a : DerivedHom (boundary n : SSet) Z),
      ∃ b, ho (boundary n).ι ≫ b = a) :
    WeakEq (terminal.from Z) := by
  have w : trivialFibrations _ (terminal.from (kan.obj Z)) := by
    rw [tf_eq]
    rintro _ _ i ⟨n⟩
    constructor
    intro a b s
    obtain ⟨d, t⟩ := h n (ho a ≫ inv (ho (toKan.app Z)))
    obtain ⟨c, m, -⟩ := ho_extend (boundary n).ι a (d ≫ ho (toKan.app Z))
      (by rw [← assoc, t, assoc, IsIso.inv_hom_id, comp_id])
    exact .mk' ⟨c, m, terminal.hom_ext ..⟩
  simpa only [terminal.comp_from] using!
    WeakEq.comp (f := toKan.app Z) (toKan_trivial Z).2 w.2

variable [IsFiltered J] {X : J ⥤ SmallSSet} {c : Cocone X}

theorem kan_filtered (t : IsColimit c) (k : ∀ j, KanComplex (X.obj j)) :
    KanComplex c.pt := by
  constructor
  rw [fibrations_eq]
  intro A B i hi
  have : IsFinitelyPresentable.{0} A := by
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨p⟩⟩ := hi
    infer_instance
  constructor
  intro a b s
  obtain ⟨j, a, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit t a
  obtain ⟨p⟩ := k j
  rw [fibrations_eq] at p
  have := p i hi
  have sq : CommSq a i (terminal.from _) b := ⟨terminal.hom_ext ..⟩
  exact .mk' ⟨sq.lift ≫ c.ι.app j, by rw [← assoc, sq.fac_left], terminal.hom_ext ..⟩

theorem filtered_factor (t : IsColimit c) {A : SmallSSet} [IsFinitelyPresentable.{0} A]
    (f : DerivedHom A c.pt) :
    ∃ (j : J) (g : DerivedHom A (X.obj j)), g ≫ ho (c.ι.app j) = f := by
  let Y := X ⋙ kan
  let e : X ⟶ Y := whiskerLeft X toKan
  let d := colimit.cocone Y
  let m : c.pt ⟶ d.pt := t.desc ⟨_, e ≫ d.ι⟩
  have w (j : J) : c.ι.app j ≫ m = toKan.app (X.obj j) ≫ d.ι.app j :=
    t.fac _ _
  have wm : WeakEq m :=
    weakEq_filtered.condition X Y c d t (colimit.isColimit Y) e
      (fun j => (toKan_trivial (X.obj j)).2) m w
  have := wm.isIso
  have : KanComplex d.pt := kan_filtered (colimit.isColimit Y) (fun _ => by
    change KanComplex (kan.obj _)
    infer_instance)
  obtain ⟨a, ha⟩ := ho_surj (f ≫ ho m)
  obtain ⟨j, b, hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Y) a
  refine ⟨j, ho b ≫ inv (ho (toKan.app _)), ?_⟩
  erw [← cancel_mono (ho m), assoc, ← ho_comp, w, ho_comp, assoc,
    IsIso.inv_hom_id_assoc, ← ho_comp, hb, ha]

theorem contractible_filtered (t : IsColimit c)
    (h : ∀ j, ∃ p : DerivedHom (⊤_ SmallSSet) c.pt, ho (c.ι.app j) = ho (terminal.from _) ≫ p) :
    WeakEq (terminal.from c.pt) := by
  apply contractible_of_extend
  intro n a
  obtain ⟨j, g, rfl⟩ := filtered_factor t a
  obtain ⟨p, e⟩ := h j
  refine ⟨ho (terminal.from _) ≫ p, ?_⟩
  rw [e, ← assoc, ← assoc]
  congr 1
  exact (terminalHo terminalIsTerminal).hom_ext ..

end SimplicialHomotopy

namespace FiniteParts

def pred (s : Finset I) : ObjectProperty I := fun i => i ∈ s

instance (s : Finset I) : Finite (pred s).FullSubcategory :=
  Finite.of_injective (fun x => (⟨x.obj, x.property⟩ : ↥s))
    (fun _ _ e => ObjectProperty.FullSubcategory.ext (congrArg Subtype.val e))

def pieces (I : Type) [SmallCategory I] : Finset I ⥤ SmallSSet where
  obj s := nerve (pred s).FullSubcategory
  map {s t} f := nerveMap (ObjectProperty.ιOfLE
    (show pred s ≤ pred t from fun _ h => (leOfHom f) h))
  map_id _ := rfl
  map_comp _ _ := rfl

def total (I : Type) [SmallCategory I] : Cocone (pieces I) where
  pt := nerve I
  ι :=
    { app := fun s => nerveMap (pred s).ι
      naturality := fun _ _ _ => (comp_id _).symm }

private theorem inj (p : ObjectProperty I) {F G : J ⥤ p.FullSubcategory}
    (h : F ⋙ p.ι = G ⋙ p.ι) : F = G := by
  change p.lift (F ⋙ p.ι) (fun x => (F.obj x).property) =
    p.lift (G ⋙ p.ι) (fun x => (G.obj x).property)
  congr 1

noncomputable def isColimit (I : Type) [SmallCategory I] :
    IsColimit (total I) := by
  classical
  apply evaluationJointlyReflectsColimits
  intro θ
  apply Types.FilteredColimit.isColimitOf
  · intro x
    change Fin (θ.unop.len + 1) ⥤ I at x
    let s := Finset.univ.image x.obj
    exact ⟨s, (pred s).lift x
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩
  · intro s t x y h
    refine ⟨s ∪ t, homOfLE (Finset.subset_union_left), homOfLE (Finset.subset_union_right),
      inj (pred (s ∪ t)) ?_⟩
    exact h

def point (i : I) : ⊤_ SmallSSet ⟶ nerve I where
  app _ := ↾fun _ => (const _).obj i
  naturality _ _ _ := rfl

end FiniteParts

open FiniteParts

theorem Aspheric.of_finset
    (h : ∀ s : Finset I, ∃ i : I, Zigzag (pred s).ι ((const _).obj i)) :
    Aspheric I := by
  apply SimplicialHomotopy.contractible_filtered (isColimit I)
  intro s
  obtain ⟨i, e⟩ := h s
  refine ⟨ho (point i), ?_⟩
  rw [← ho_comp]
  exact ho_nerveMap_zigzag e

/-- Asphericity test only using finite object sets. -/
theorem Aspheric.of_finite [Nonempty I]
    (h : ∀ (J : Type) [SmallCategory J] [Finite J] (u v : J ⥤ I), Zigzag u v) :
    Aspheric I :=
  of_finset fun _ => ⟨Classical.ofNonempty, h _ _ _⟩

end

end OAI.CategoryTheory.DG

/-! ## Finite connectivity of spaces -/

namespace OAI.CategoryTheory.DG.SimplicialHomotopy

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite
open SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

set_option backward.isDefEq.respectTransparency false

variable {X Y A B : SmallSSet} {n k : ℕ}

/-! ## Through degree n -/

def IsoThrough (n : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ k ≤ n, IsIso (f.app (op ⦋k⦌))

theorem low_iso_iff (n : ℕ) (f : X ⟶ Y) :
    IsoThrough n f ↔ IsIso ((truncation n).map f) := by
  constructor
  · intro h
    have aux (i) : IsIso (((truncation n).map f).app i) := h _ i.unop.property
    exact NatIso.isIso_of_isIso_app _
  · intro h k hk
    exact show IsIso (((truncation n).map f).app (op ⟨⦋k⦌, hk⟩)) from inferInstance

theorem low_cosk (n : ℕ) (X : SmallSSet) : IsoThrough n ((coskAdj n).unit.app X) :=
  (low_iso_iff _ _).mpr inferInstance

namespace IsoThrough

variable {f : X ⟶ Y}

theorem map_simplex (h : IsoThrough n f) (hk : k ≤ n) :
    Function.Bijective (fun g : Δ[k] ⟶ X => g ≫ f) := by
  obtain ⟨inj, surj⟩ := (isIso_iff_bijective _).mp (h k hk)
  constructor
  · intro x y e
    apply SSet.yonedaEquiv.injective
    apply inj
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    exact congrArg _ e
  · intro y
    obtain ⟨x, hx⟩ := surj (SSet.yonedaEquiv y)
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    change SSet.yonedaEquiv (_ ≫ _) = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx

theorem map_boundary_injectivelyFibrant (h : IsoThrough n f) (hk : k ≤ n + 1)
    {x y : (boundary k : SmallSSet) ⟶ X} (e : x ≫ f = y ≫ f) : x = y := by
  cases k with
  | zero => exact boundary.hom_ext₀
  | succ k =>
    apply boundary.hom_ext
    intro i
    apply (h.map_simplex (Nat.le_of_succ_le_succ hk)).1
    change (_ ≫ _) ≫ f = (_ ≫ _) ≫ f
    rw [assoc, assoc, e]

theorem lifts_boundary (h : IsoThrough n f) (hk : k ≤ n) :
    HasLiftingProperty (boundary k).ι f := by
  constructor
  intro x y sq
  obtain ⟨z, hz⟩ := (h.map_simplex hk).2 y
  change z ≫ f = y at hz
  exact .mk' ⟨z, h.map_boundary_injectivelyFibrant (by omega) (by rw [assoc, hz, sq.w]), hz⟩

theorem lifts (h : IsoThrough n f) (i : A ⟶ B) [Mono i] [B.HasDimensionLE n] :
    HasLiftingProperty i f := by

  let F := relativeCellComplexOfMono i
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk i ≅ Arrow.mk (F.incl.app ⊥) from Arrow.isoMk F.isoBot.symm (Iso.refl _)) f]
  apply HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
    (hc := F.isColimit) (fun d _ => ?_)
  change HasLiftingProperty (relativeCellComplexOfMono.r i d) f
  have aux (cell : relativeCellComplexOfMono.Cell i d) :
      HasLiftingProperty (boundary d).ι f :=
    h.lifts_boundary (Nat.lt_succ_iff.mp
      (dim_lt_of_nonDegenerate (X := B) ⟨_, cell.nonDegenerate⟩ (n + 1)))
  exact (relativeCellComplexOfMono.isPushout i d).hasLiftingProperty f

theorem map_surj (h : IsoThrough n f) (y : A ⟶ Y) [A.HasDimensionLE n] :
    ∃ x, x ≫ f = y := by
  have sq : CommSq (initial.to _) (initial.to _) f y := ⟨initial.hom_ext ..⟩
  have := h.lifts (initial.to A)
  exact ⟨sq.lift, sq.fac_right⟩

theorem inclusion {K : X.Subcomplex}
    (h : ∀ k ≤ n, K.obj (op ⦋k⦌) = Set.univ) : IsoThrough n K.ι :=
  fun k hk => (isIso_iff_bijective _).mpr ⟨
    fun _ _ e => Subtype.ext e,
    fun x => ⟨⟨x, (h k hk).symm ▸ Set.mem_univ x⟩, rfl⟩⟩

theorem boundary_high (h : n < k) : IsoThrough n (boundary.{0} k).ι :=
  inclusion fun _ _ => boundary_obj_eq_univ _ _

theorem horn_high (h : n + 1 < k) (i) : IsoThrough n (horn.{0} k i).ι :=
  inclusion fun _ _ => horn_obj_eq_univ _ _

/-- Any map into a coskeleton extends across a low iso by adjunction. -/
theorem cosk_extend (h : IsoThrough n f) (x : X ⟶ (cosk n).obj A) :
    ∃ y, f ≫ y = x := by
  have := (low_iso_iff _ _).mp h
  refine ⟨(coskAdj n).homEquiv _ _ (inv ((truncation n).map f) ≫
    ((coskAdj n).homEquiv _ _).symm x), ?_⟩
  rw [← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id_assoc,
    Equiv.apply_symm_apply]

theorem push (h : IsoThrough n f) {g : X ⟶ A} {a : Y ⟶ B} {b : A ⟶ B}
    (s : IsPushout f g a b) : IsoThrough n b := fun k hk =>
  ((s.map ((evaluation ..).obj (op ⦋k⦌))).isIso_inr_of_isIso (h k hk))

end IsoThrough

private theorem horn_cosk (X : SmallSSet) [KanComplex X] (n m : ℕ) (i)
    (x : (horn (m + 1) i : SmallSSet) ⟶ (cosk n).obj X) :
    ∃ y, (horn (m + 1) i).ι ≫ y = x := by
  by_cases h : m ≤ n
  · have : HasDimensionLE (horn.{0} (m + 1) i) n :=
      hasDimensionLT_of_le _ (m + 1) _
    obtain ⟨z, rfl⟩ := (low_cosk n X).map_surj x
    obtain ⟨b, rfl⟩ := KanComplex.hornFilling (S := X) z
    exact ⟨b ≫ _, (assoc ..).symm⟩
  · exact (IsoThrough.horn_high (by omega) i).cosk_extend x

theorem kan_cosk (n : ℕ) (X : SmallSSet) [KanComplex X] : KanComplex ((cosk n).obj X) := by
  constructor
  rw [fibrations_eq]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  constructor
  intro a b _
  obtain ⟨y, hy⟩ := horn_cosk _ _ _ _ a
  exact .mk' ⟨y, hy, terminal.hom_ext ..⟩

/-! ## Depth by the boundary test -/

def FillsBoundaries (n : ℕ) (X : SmallSSet) : Prop :=
  ∀ k ≤ n, ∀ a : DerivedHom (boundary k : SmallSSet) X, ∃ b, ho (boundary k).ι ≫ b = a

namespace FillsBoundaries

theorem of_iso (e : Ho.of X ≅ Ho.of Y) (h : FillsBoundaries n X) : FillsBoundaries n Y := by
  intro k hk a
  obtain ⟨b, hb⟩ := h k hk (a ≫ e.inv)
  exact ⟨b ≫ e.hom, by rw [← assoc, hb, assoc, e.inv_hom_id, comp_id]⟩

theorem iff_iso (n : ℕ) (e : Ho.of X ≅ Ho.of Y) :
    FillsBoundaries n X ↔ FillsBoundaries n Y :=
  ⟨of_iso e, of_iso e.symm⟩

theorem iff_weakEq (n : ℕ) {f : X ⟶ Y} (h : WeakEq f) : FillsBoundaries n X ↔ FillsBoundaries n Y :=
  iff_iso n h.isoHo

theorem contractible_iff :
    WeakEq (terminal.from X) ↔ ∀ n, FillsBoundaries n X := by
  constructor
  · intro h n
    rw [iff_weakEq n h]
    intro k _ a
    let t := terminalHo (terminalIsTerminal (C := SmallSSet))
    exact ⟨t.from _, t.hom_ext ..⟩
  · intro h
    exact contractible_of_extend X (fun k => h k k le_rfl)

/-- Actual boundary-filling, equivalent for Kan X, sufficient in general. -/
def Fills (n : ℕ) (X : SmallSSet) : Prop :=
  ∀ k ≤ n, ∀ a : (boundary k : SmallSSet) ⟶ X, ∃ b, (boundary k).ι ≫ b = a

theorem iff_fills [KanComplex X] :
    FillsBoundaries n X ↔ Fills n X := by
  constructor
  · intro h k hk a
    obtain ⟨b, hb⟩ := h k hk (ho a)
    obtain ⟨c, h, _⟩ := ho_extend (boundary k).ι a b hb
    exact ⟨c, h⟩
  · intro h k hk a
    obtain ⟨a, rfl⟩ := ho_surj a
    obtain ⟨b, rfl⟩ := h k hk a
    exact ⟨ho b, (ho_comp ..).symm⟩

theorem Fills.cosk_contractible (h : Fills n X) :
    WeakEq (terminal.from ((cosk n).obj X)) := by
  suffices t : trivialFibrations _ (terminal.from ((cosk n).obj X)) from t.2
  rw [tf_eq]
  rintro _ _ i ⟨m⟩
  constructor
  intro a _ _
  by_cases hm : m ≤ n
  · have : HasDimensionLE (boundary.{0} m) n := hasDimensionLT_of_le _ m _
    obtain ⟨a, rfl⟩ := (low_cosk n _).map_surj a
    obtain ⟨b, rfl⟩ := h m hm a
    exact .mk' ⟨b ≫ _, (assoc ..).symm, terminal.hom_ext ..⟩
  · obtain ⟨b, hb⟩ := (IsoThrough.boundary_high (lt_of_not_ge hm)).cosk_extend a
    exact .mk' ⟨b, hb, terminal.hom_ext ..⟩

end FillsBoundaries

/-- Depth can be pulled back over maps isomorphic through degree n. -/
theorem IsoThrough.fillsBoundaries {f : X ⟶ Y} (h : IsoThrough n f) (d : FillsBoundaries n Y) :
    FillsBoundaries n X := by

  -- Test on Kan replacement. Into its coskeleton, we have a map from Y extending the unit. Thus any
  -- boundary in the replacement can be filled in the coskeleton. In low degrees this suffices.
  let K := kan.obj X
  let i : X ⟶ K := toKan.app X
  have w : WeakEq i := (toKan_trivial _).2
  let u : K ⟶ (cosk n).obj K := (coskAdj n).unit.app K
  have := kan_cosk n K
  obtain ⟨g, hg⟩ := h.cosk_extend (i ≫ u)
  rw [FillsBoundaries.iff_weakEq n w, FillsBoundaries.iff_fills]
  intro k hk a
  let e := w.isoHo
  obtain ⟨b, hb⟩ := d k hk (ho a ≫ e.inv ≫ ho f)
  have t : ho (boundary k).ι ≫ b ≫ ho g = ho (a ≫ u) := by
    rw [← assoc, hb, assoc, assoc, ← ho_comp f, hg, ho_comp i, ho_comp a]
    erw [e.inv_hom_id_assoc]
  obtain ⟨z, hz, _⟩ := ho_extend _ _ _ t
  have low : IsoThrough n u := low_cosk n K
  obtain ⟨y, hy⟩ := (low.map_simplex hk).2 z
  change y ≫ u = z at hy
  exact ⟨y, low.map_boundary_injectivelyFibrant (by omega) (by rw [assoc, hy, hz])⟩

theorem FillsBoundaries.Fills.fillsBoundaries (h : FillsBoundaries.Fills n X) :
    FillsBoundaries n X :=
  (low_cosk n X).fillsBoundaries (FillsBoundaries.contractible_iff.mp h.cosk_contractible n)

theorem FillsBoundaries.zero (p : Δ[0] ⟶ X) : FillsBoundaries 0 X := by
  apply FillsBoundaries.Fills.fillsBoundaries
  rintro k hk a
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  exact ⟨p, boundary.hom_ext₀⟩

/-- Depth can be pushed forward over maps isomorphic in degrees strictly less than the depth. -/
theorem IsoThrough.fillsBoundaries_succ {f : X ⟶ Y} (h : IsoThrough n f)
    (d : FillsBoundaries (n + 1) X) :
    FillsBoundaries (n + 1) Y := by
  -- Push out Kan replacement. The resulting map is still low iso, so the resulting object fills by
  -- lifting boundaries.
  let K := kan.obj X
  let i : X ⟶ K := toKan.app X
  have w : WeakEq i := (toKan_trivial _).2
  have sq := IsPushout.of_hasPushout f i
  have w' : WeakEq (pushout.inl f i) :=
    ((trivialCofibrations _).of_isPushout sq (toKan_trivial _)).2
  rw [FillsBoundaries.iff_weakEq _ w, FillsBoundaries.iff_fills] at d
  rw [FillsBoundaries.iff_weakEq _ w']
  apply FillsBoundaries.Fills.fillsBoundaries
  intro k hk a
  have : HasDimensionLE (boundary.{0} k) n := hasDimensionLT_of_le _ k _
  obtain ⟨a, rfl⟩ := (h.push sq).map_surj a
  obtain ⟨b, rfl⟩ := d k hk a
  exact ⟨b ≫ _, (assoc ..).symm⟩

end

end OAI.CategoryTheory.DG.SimplicialHomotopy
