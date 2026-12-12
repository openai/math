import OAI.CategoryTheory.DG.PreserveHomotopyColimits

/-!
Successive factorizations over the marked arrows produce a diagram that inverts them up to weak
equivalence.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace DiagramLocalization

variable (W : MorphismProperty I)

def property : ObjectProperty (Arrow I) := fun x => W x.hom ∨ IsIso x.hom

/-- Full subcategory of arrow category retaining W and isos. -/
abbrev MarkedArrows := (property W).FullSubcategory

def source : MarkedArrows W ⥤ I := (property W).ι ⋙ Arrow.leftFunc

def target : MarkedArrows W ⥤ I := (property W).ι ⋙ Arrow.rightFunc

def identityArrow : I ⥤ MarkedArrows W where
  obj i := ⟨.mk (𝟙 i), Or.inr (inferInstanceAs (IsIso (𝟙 i)))⟩
  map f := ObjectProperty.homMk (Arrow.homMk f f ((comp_id f).trans (id_comp f).symm))
  map_id _ := rfl
  map_comp _ _ := rfl

def edge : source W ⟶ target W := whiskerLeft (property W).ι Arrow.leftToRight

theorem inverts_iff (X : I ⥤ C) :
    Inverts W X ↔ WeakEq (whiskerRight (edge W) X) := by
  constructor
  · intro h x
    change WeakEq (X.map x.obj.hom)
    rcases x.property with a|a
    · exact h _ a
    · exact WeakEq.iso _
  · exact fun h _ _ f hf => h ⟨.mk f, .inl hf⟩

def inward : source W ⋙ identityArrow W ⟶ 𝟭 _ where
  app x := ObjectProperty.homMk (Arrow.homMk (𝟙 _) x.obj.hom rfl)
  naturality _ _ f := ObjectProperty.hom_ext _ (by
    ext1
    · exact (comp_id f.hom.left).trans (id_comp _).symm
    · exact Arrow.w f.hom)

def outward : 𝟭 _ ⟶ target W ⋙ identityArrow W where
  app x := ObjectProperty.homMk (Arrow.homMk x.obj.hom (𝟙 _) rfl)
  naturality _ _ f := ObjectProperty.hom_ext _ (by
    ext1
    · exact Arrow.w f.hom
    · exact (comp_id f.hom.right).trans (id_comp _).symm)

section

omit [Relative C]
variable (C)

abbrev restrictSource := (whiskeringLeft _ I C).obj (source W)

abbrev restrictTarget := (whiskeringLeft _ I C).obj (target W)

abbrev restrictId := (whiskeringLeft I _ C).obj (identityArrow W)

def sourceAdj : restrictSource C W ⊣ restrictId C W where
  unit := 𝟙 _
  counit := (whiskeringLeft _ _ C).map (inward W)
  left_triangle_components X := by
    ext x
    exact (id_comp _).trans (X.map_id _)
  right_triangle_components Y := by
    ext i
    exact (id_comp _).trans (Y.map_id _)

def targetAdj : restrictId C W ⊣ restrictTarget C W where
  unit := (whiskeringLeft _ _ C).map (outward W)
  counit := 𝟙 _
  left_triangle_components Y := by
    ext i
    exact (comp_id _).trans (Y.map_id _)
  right_triangle_components X := by
    ext x
    exact (comp_id _).trans (X.map_id _)

def sourceFF : (restrictSource C W).FullyFaithful :=
  letI : IsIso (sourceAdj C W).unit := inferInstanceAs (IsIso (𝟙 _))
  (sourceAdj C W).fullyFaithfulLOfIsIsoUnit

end

variable [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C]

open MorphismProperty

section
omit [Relative C]

theorem preservesCof_source : PreservesCof (restrictSource C W) := by
  intro _ _ i hi _ _ p hp
  rw [(sourceAdj C W).hasLiftingProperty_iff]
  exact hi _ fun _ => hp _

local instance counitIso :
    IsIso ((source W).lanAdjunction C).counit :=
  letI := (sourceFF C W).full
  letI := (sourceFF C W).faithful
  ((source W).lanAdjunction C).counit_isIso_of_R_fully_faithful

def factorEdge (X : I ⥤ C) :=
  factorizationData (cof _) (trivialFib _) (whiskerRight (edge W) X)

def nextStage (X : I ⥤ C) : I ⥤ C :=
  (source W).lan.obj (factorEdge W X).Z

def stepMap (X : I ⥤ C) : X ⟶ nextStage W X :=
  inv (((source W).lanAdjunction C).counit.app X) ≫ (source W).lan.map (factorEdge W X).i

theorem factor_unit (X : I ⥤ C) :
    (factorEdge W X).i ≫ (source W).lanUnit.app (factorEdge W X).Z = whiskerLeft (source W)
      (stepMap W X) := by
  let adj := (source W).lanAdjunction C
  rw [← lanAdjunction_unit]
  change (𝟭 _).map (factorEdge W X).i ≫ adj.unit.app _ = (restrictSource C W).map (stepMap W X)
  rw [stepMap, (restrictSource C W).map_comp, adj.unit.naturality]
  have e : adj.unit.app ((restrictSource C W).obj X) =
      (restrictSource C W).map (inv (adj.counit.app X)) := by
    erw [← cancel_mono ((restrictSource C W).map (adj.counit.app X)), adj.right_triangle_components,
      ← map_comp, IsIso.inv_hom_id, (restrictSource C W).map_id]
    rfl
  erw [e]
  rfl

def level (X : I ⥤ C) : ℕ → (I ⥤ C)
  | 0 => X
  | n+1 => nextStage W (level X n)

def tower (X : I ⥤ C) : ℕ ⥤ I ⥤ C :=
  ofSequence (fun n => stepMap W (level W X n))

def localized (X : I ⥤ C) : I ⥤ C := colimit (tower W X)

def localizationMap (X : I ⥤ C) : X ⟶ localized W X := colimit.ι (tower W X) 0

theorem tower_map (X : I ⥤ C) (n : ℕ) :
    (tower W X).map (homOfLE (Nat.le_succ n)) = stepMap W (level W X n) :=
  ofSequence_map_homOfLE_succ ..

theorem localizationMap_prop {P : MorphismProperty (I ⥤ C)} (h : Cellular P)
    (ok : ∀ X, P (stepMap W X)) (X : I ⥤ C) :
    P (localizationMap W X) :=
  h.seq (colimit.isColimit (tower W X)) (fun n => by rw [tower_map]; exact ok _)

end

variable [CofCategory C]

theorem cof_stepMap (X : I ⥤ C) : cof _ (stepMap W X) :=
  (cof _).comp_mem _ _ (llp_of_isIso ..)
    ((preservesTrivialCof_lan _).preservesCof.map (factorEdge W X).hi)

theorem cof_localizationMap (X : I ⥤ C) : cof _ (localizationMap W X) :=
  localizationMap_prop W cellular_cof (cof_stepMap W) X

theorem interpose {A : Type*} [Category* A] (P : A → Prop)
    (seq : ∀ {Y : ℕ ⥤ A} {c : Cocone Y}, IsColimit c → (∀ n, P (Y.obj n)) → P c.pt)
    {X : ℕ ⥤ A} {c : Cocone X} (t : IsColimit c)
    (factor : ∀ n, ∃ Z, ∃ i : X.obj n ⟶ Z, ∃ p : Z ⟶ X.obj (n+1),
      i ≫ p = X.map (homOfLE (Nat.le_succ n)) ∧ P Z) : P c.pt := by
  choose Z i p w hZ using factor
  let Y := ofSequence fun n => p n ≫ i (n+1)
  let d : Cocone Y := ⟨c.pt, NatTrans.ofSequence (fun n => p n ≫ c.ι.app (n+1)) (fun n => by
    dsimp only [Y]
    rw [ofSequence_map_homOfLE_succ, assoc, ← assoc (i _), w, c.w]
    exact (comp_id _).symm)⟩
  have w' (n) : i n ≫ d.ι.app n = c.ι.app n := by
    change i n ≫ p n ≫ _ = _
    rw [← assoc, w, c.w]
  let α : X ⟶ Y := NatTrans.ofSequence i fun n => by
    dsimp only [Y]
    rw [ofSequence_map_homOfLE_succ, ← w, assoc]
  let r (s : Cocone Y) : Cocone X := ⟨s.pt, α ≫ s.ι⟩
  refine seq (c := d) ⟨fun s => t.desc (r s), ?_, ?_⟩ hZ
  · intro s n
    change (p n ≫ _) ≫ t.desc _ = _
    rw [assoc, t.fac]
    change p n ≫ i (n+1) ≫ s.ι.app (n+1) = _
    have e : Y.map (homOfLE (Nat.le_succ n)) = p n ≫ i (n+1) :=
      ofSequence_map_homOfLE_succ ..
    rw [← assoc, ← e, s.w]
  · intro s m e
    apply t.hom_ext
    intro n
    rw [t.fac, ← w', assoc, e]
    rfl

private def InvertsTarget (Y : MarkedArrows W ⥤ C) : Prop :=
  WeakEq (whiskerRight (outward W) Y)

private theorem seq_invertsTarget {Y : ℕ ⥤ MarkedArrows W ⥤ C} {c : Cocone Y}
    (t : IsColimit c) (h : ∀ n, InvertsTarget W (Y.obj n)) : InvertsTarget W c.pt := by
  intro x
  have : (equivs C).IsStableUnderColimitsOfShape ℕ := CofCategory.seq
  exact IsStableUnderColimitsOfShape.condition (W := equivs C) _ _ _ _
    (isColimitOfPreserves ((evaluation _ _).obj _) t)
    (isColimitOfPreserves ((evaluation _ _).obj _) t)
    (Y.flip.map ((outward W).app x)) (fun n => h n x) (c.pt.map ((outward W).app x))
    (fun n => (c.ι.app n).naturality ((outward W).app x) |>.symm)

theorem localized_local (X : I ⥤ C) : Inverts W (localized W X) := by
  apply (inverts_iff W _).mpr
  change InvertsTarget W ((restrictSource C W).obj (localized W X))
  refine interpose _ (seq_invertsTarget W)
    (isColimitOfPreserves (restrictSource C W) (colimit.isColimit (tower W X))) ?_
  intro n
  rw [Functor.comp_map, tower_map]
  let Z := level W X n
  let d := factorEdge W Z
  refine ⟨_, d.i, (source W).lanUnit.app _, factor_unit W Z, ?_⟩
  have wp : WeakEq d.p := trivialFib_weakEq d.hp
  intro x
  change WeakEq (d.Z.map ((outward W).app x))
  apply (wp _).left.mp
  rw [d.p.naturality]
  exact (wp x).comp (show WeakEq (Z.map (𝟙 _)) from Z.map_id _ ▸ WeakEq.id _)

universe v u

variable {A : Type u} [Category.{v} A] [Relative A] [HasCofFactorization A]
  [HasColimitsOfSize.{0, 0} A]
    [CofCategory A] {T : C ⥤ A} {d : Homotopical T} {X : I ⥤ C}

theorem post_stepMap (k : d.KeepsColimits) (h : Cofibrant X) (hx : Inverts W (X ⋙ T)) :
    WeakEq (whiskerRight (stepMap W X) T) := by
  have hN := (preservesCof_source W).cofibrant h
  let s := factorEdge W X
  have wi : WeakEq (whiskerRight s.i T) := by
    have wp : WeakEq (whiskerRight s.p T) :=
      fun _ => d ((trivialFib_weakEq s.hp).app _)
    apply wp.left.mp
    rw [← whiskerRight_comp, s.fac]
    exact (inverts_iff W _).mp hx
  have hl :
      IsLan (source W) (Y := X ⋙ T) (ho (whiskerRight (𝟙 ((restrictSource C W).obj X)) T)) := by
    rw [← d.post_ho]
    have : IsIso _ := counitIso (C := C) W
    exact k.lan <| hN.isLan _ _ ((isIso_lanAdjunction_counit_app_iff (source W) X).mp inferInstance)
  have hr := k.lan ((hN.target s.hi).lanUnit (source W))
  rw [Homotopical.post_ho] at hr
  apply CofCategory.sat
  apply (hl.post_iff _).mp
  erw [whiskerRight_id, ho_id, id_comp, res_ho]
  have := wi.isIso
  have := hr.pre (ho (whiskerRight s.i T))
  rw [← ho_comp, ← whiskerRight_comp, factor_unit W X] at this
  exact this

theorem stable_cocone [(equivs C).IsStableUnderColimitsOfShape I]
    {c : Cocone X} (hc : IsColimit c) :
    IsHocolim (ho c.ι) := by
  let f := augment.app X
  have hf : WeakEq f := weakEq_augment X
  let b := colimit.isColimit ((cofibrantReplacement _).obj X)
  let p := b.map c f
  have hp : WeakEq p :=
    IsStableUnderColimitsOfShape.condition
      (W := equivs C) _ X _ c b hc f hf p (b.ι_map c f)
  have := hf.isIso
  have := hp.isIso
  apply (UniversalArrow.pre_iso_iff (ho f)).mp
  have e : (colimit.cocone _).ι ≫ (const I).map p = f ≫ c.ι :=
    NatTrans.ext (funext (b.ι_map c f))
  rw [← ho_comp, ← e, ho_comp, ← hoConst_ho]
  exact (cofibrant_replacement X).colimit.post _

theorem first_derived {Y : ℕ ⥤ A} (h : ∀ n, WeakEq (Y.map (homOfLE (Nat.le_succ n))))
    {c : Cocone Y} (hc : IsHocolim (ho c.ι)) : WeakEq (c.ι.app 0) := by
  have : (equivs A).IsStableUnderColimitsOfShape ℕ := CofCategory.seq
  have hw : WeakEq (colimit.desc Y c) := by
    apply CofCategory.sat
    apply ((stable_cocone (colimit.isColimit Y)).post_iff _).mp
    have eqn : (colimit.cocone Y).ι ≫ (const ℕ).map (colimit.desc Y c) = c.ι :=
      NatTrans.ext (funext (colimit.ι_desc c))
    rw [hoConst_ho, ← ho_comp, eqn]
    exact hc
  rw [← colimit.ι_desc c 0]
  exact (CofCategory.weakEq_seq (colimit.isColimit Y) h).comp hw

theorem post_localizationMap (k : d.KeepsColimits) (h : Cofibrant X) (hx : Inverts W (X ⋙ T)) :
    WeakEq (whiskerRight (localizationMap W X) T) := by
  have aux (n : ℕ) : Cofibrant (level W X n) ∧ Inverts W (level W X n ⋙ T) := by
    induction n with
    | zero => exact ⟨h,hx⟩
    | succ n ih =>
      let Y := level W X n
      have := (post_stepMap W k ih.1 ih.2).isIso
      unfold level
      exact ⟨ih.1.target (cof_stepMap W _),
        (Inverts.iso_iff W (ho (whiskerRight (stepMap W Y) T))).mp ih.2⟩
  intro i
  let e := (evaluation I C).obj i
  let c := e.mapCocone (colimit.cocone (tower W X))
  have : (equivs C).IsStableUnderColimitsOfShape ℕ := CofCategory.seq
  have hs : IsHocolim (ho c.ι) :=
    stable_cocone (isColimitOfPreserves _ (colimit.isColimit _))
  refine first_derived (c := T.mapCocone c) ?_ ?_
  · intro n
    rw [Functor.comp_map, Functor.comp_map, tower_map]
    exact post_stepMap W k (aux n).1 (aux n).2 i
  · have := k hs
    rw [Homotopical.mapCocone, Homotopical.post_ho, ← ho_comp] at this
    have eqn : (T.mapCocone c).ι =
        whiskerRight c.ι T ≫ (constComp ℕ c.pt T).hom :=
      NatTrans.ext (funext fun _ => (comp_id _).symm)
    rw [eqn]
    exact this

end DiagramLocalization

end

end OAI.CategoryTheory.DG
