import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
We deduce preservation of homotopy colimits from cofibrant replacements and preservation of cellular
colimits.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
    {D : Type u'} [Category.{v'} D] [HasColimitsOfSize.{0, 0} D]
    {I : Type} [SmallCategory I] {T : C ⥤ D}

/-- The comparison on free diagrams. -/
@[simps]
def freeComparison (T : C ⥤ D) (i : I) :
    T ⋙ evaluationLeftAdjoint D i ⟶
      evaluationLeftAdjoint C i ⋙ (whiskeringRight I C D).obj T where
  app x := {
    app := fun j => sigmaComparison T (fun _ : i ⟶ j => x)
    naturality := by
      intro j k f
      apply Sigma.hom_ext
      intro r
      erw [Sigma.ι_comp_desc_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
        ← T.map_comp, Sigma.ι_comp_desc]
  }
  naturality _ _ f := by
    ext j
    apply Sigma.hom_ext
    intro r
    dsimp
    erw [Sigma.ι_comp_desc_assoc, assoc, ι_comp_sigmaComparison,
      ι_comp_sigmaComparison_assoc, ← T.map_comp, ← T.map_comp, Sigma.ι_comp_desc]

theorem PreservesConnectedColimits.free (h : PreservesConnectedColimits T) (i : I) {x y : C}
    (f : x ⟶ y) :
    IsPushout ((evaluationLeftAdjoint D i).map (T.map f))
      ((freeComparison T i).app x) ((freeComparison T i).app y)
      (whiskerRight ((evaluationLeftAdjoint C i).map f) T) := by
  apply IsPushout.of_forall_isPushout_app
  intro j
  let c (z : C) := Discrete.functor (fun _ : i ⟶ j => z)
  let e (z : C) : (c z ⋙ T) ≅ Discrete.functor (fun _ => T.obj z) :=
    Discrete.natIso (fun _ => Iso.refl _)
  let a (z : C) := colim.mapIso (e z)
  have k (z : C) (r : Discrete (i ⟶ j)) :
      colimit.ι (c z ⋙ T) r ≫ (a z).hom = Sigma.ι (fun _ => T.obj z) r.as :=
    (ι_colimMap (e z).hom r).trans (id_comp _)
  have K (z : C) :
      colimit.post (c z) T ≫ 𝟙 _ = (a z).hom ≫ ((freeComparison T i).app z).app j := by
    rw [comp_id]
    ext r
    erw [colimit.ι_post, ← assoc, k, ι_comp_sigmaComparison]
  let g : c x ⟶ c y := Discrete.natTrans (fun _ => f)
  refine (h.isPushout g).of_iso (a x) (a y) (.refl _) (.refl _) ?_ (K x) (K y) ?_
  · ext r
    erw [ι_colimMap_assoc, k, ← assoc (colimit.ι _ _) _ _, k, Sigma.ι_comp_desc]
    rfl
  · exact (comp_id _).trans (id_comp _).symm

omit [HasColimitsOfSize.{0, 0} D] in
theorem PreservesConnectedColimits.post (h : PreservesConnectedColimits T) :
    PreservesConnectedColimits ((whiskeringRight I C D).obj T) := by
  intro K _ _
  have := h K
  infer_instance

variable [HasCofFactorization C] [HasCofFactorization D]

theorem PreservesCof.post (p : PreservesCof T) (h : PreservesConnectedColimits T) :
    PreservesCof ((whiskeringRight I C D).obj T) :=
  preservesCof_hoDiagram h.post (fun i _ _ f hf =>
    IsStableUnderCobaseChange.of_isPushout (P := cof (I ⥤ D)) (h.free i f).flip
      ((preservesCof_free i).map (p.map hf)))

variable [Relative C] [Relative D] [CofCategory C] [CofCategory D]

namespace Homotopical

omit [HasColimitsOfSize.{0, 0} D] [HasCofFactorization D] [CofCategory D] in
/-- To check cocone preservation, enough on free diagrams. -/
theorem preservesHocolim_of_cofibrant (d : Homotopical T)
    (K : ∀ (Y : I ⥤ C), Cofibrant Y →
      IsHocolim (ho (T.mapCocone (colimit.cocone Y)).ι))
    {X : I ⥤ C} {x : C} {f : DerivedHom X ((const I).obj x)} (hf : IsHocolim f) :
    IsHocolim (d.mapCocone f) := by
  let g := ho (augment.app X)
  have gx : IsIso g := (weakEq_augment X).isIso
  have e : d.post g ≫ d.mapCocone f = d.mapCocone (g ≫ f) := by
    rw [mapCocone, mapCocone, HoAction.comp, assoc]
  have b := (cofibrant_replacement X).colimit
  have bx := b.isIso_desc (hf.pre g)
  apply (UniversalArrow.pre_iso_iff (d.post g)).mp
  rw [e, ← b.fac (g ≫ f), mapCocone_natural]
  have : IsIso (d.map (b.desc (g ≫ f))) :=
    inferInstanceAs (IsIso (d.hoAction (b.desc (g ≫ f))))
  rw [mapCocone, post_ho, ← ho_comp]
  have eq {Y : I ⥤ C} (c : Cocone Y) :
      whiskerRight c.ι T ≫ (constComp I c.pt T).hom = (T.mapCocone c).ι := by
    ext; exact comp_id _
  rw [eq]
  exact (K _ (cofibrant_replacement X)).post (d.map (b.desc (g ≫ f)))

theorem keeps_of_preserves (d : Homotopical T)
    (p : PreservesCof T) [PreservesColimitsOfSize.{0, 0} T] : d.KeepsColimits := by
  intro J _ _ _ _ hf
  refine preservesHocolim_of_cofibrant d ?_ hf
  intro Y h
  have w : Cofibrant (Y ⋙ T) := (p.post (PreservesConnectedColimits.of_preserves _)).cofibrant h
  exact w.isCocone (isColimitOfPreserves T (colimit.isColimit _))

end Homotopical

end

end OAI.CategoryTheory.DG

/-!
## A cellular criterion for preservation of homotopy colimits

For a functor preserving weak equivalences and cofibrations, it suffices that it strictly
preserve coproducts, pushouts along cofibrations and sequential composites of cofibrations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [HasCofFactorization C]
    {D : Type u'} [Category.{v'} D] {T : C ⥤ D}

structure PreservesCellColimits (T : C ⥤ D) : Prop where
  coproduct : ∀ ι : Type, PreservesColimitsOfShape (Discrete ι) T
  cobase : ∀ {x y z : C} (f : x ⟶ y) (g : x ⟶ z), cof C f →
    PreservesColimit (span f g) T
  seq : ∀ X : ℕ ⥤ C, (∀ n, cof C (X.map (homOfLE (Nat.le_succ n)))) →
    PreservesColimit X T

namespace PreservesCellColimits

theorem of_preserves (T : C ⥤ D) [PreservesColimitsOfSize.{0, 0} T] :
    PreservesCellColimits T := ⟨fun _ => inferInstance, fun _ _ _ => inferInstance,
      fun _ _ => inferInstance⟩

theorem cellular (h : PreservesCellColimits T)
    {M : MorphismProperty D} (m : Cellular M) :
    Cellular (cof C ⊓ M.inverseImage T) where
  retract := by
    have := m.retract
    exact ⟨fun r k => ⟨IsStableUnderRetracts.of_retract r k.1,
      IsStableUnderRetracts.of_retract (P := M) (r.map T) k.2⟩⟩
  coprod := by
    constructor
    intro ι
    have := m.coprod
    have := h.coproduct ι
    have := stable_preserved (M := M) (Discrete ι) T
    exact ⟨fun _ _ _ _ x y f k _ e =>
      ⟨IsStableUnderColimitsOfShape.condition _ _ _ _ x y f (fun j => (k j).1) _ e,
       IsStableUnderColimitsOfShape.condition _ _ _ _ x y f (fun j => (k j).2) _ e⟩⟩
  push := by
    constructor
    intro _ _ _ _ f g _ _ s k
    have := m.push
    have := h.cobase f g k.1
    exact ⟨IsStableUnderCobaseChange.of_isPushout s k.1,
      IsStableUnderCobaseChange.of_isPushout (P := M) (s.flip.map T).flip k.2⟩
  seq {X} _ x k := by
    have := h.seq X (fun i => (k i).1)
    exact ⟨cellular_cof.seq x (fun i => (k i).1),
      m.seq (isColimitOfPreserves T x) (fun i => (k i).2)⟩

theorem cobase' (h : PreservesCellColimits T) (K : WalkingSpan ⥤ C)
    (k : cof C (K.map WalkingSpan.Hom.fst)) :
    PreservesColimit K T := by
  have := h.cobase _ (K.map WalkingSpan.Hom.snd) k
  exact preservesColimit_of_iso_diagram T (diagramIsoSpan K).symm

theorem comp {E : Type u''} [Category.{v''} E] [HasCofFactorization D] {U : D ⥤ E}
    (h : PreservesCellColimits T) (p : PreservesCof T) (k : PreservesCellColimits U) :
    PreservesCellColimits (T ⋙ U) where
  coproduct i := by
    have := h.coproduct i
    have := k.coproduct i
    infer_instance
  cobase f g hf := by
    have := h.cobase f g hf
    have := k.cobase' (span f g ⋙ T) (p.map hf)
    infer_instance
  seq X s := by
    have := h.seq X s
    have := k.seq (X ⋙ T) (fun i => p.map (s i))
    infer_instance

variable {I : Type} [SmallCategory I] [HasColimitsOfSize.{0, 0} C]

theorem post (h : PreservesCellColimits T) :
    PreservesCellColimits ((whiskeringRight I C D).obj T) := by
  have k (i : I) :
      PreservesCellColimits ((whiskeringRight I C D).obj T ⋙ (evaluation I D).obj i) := by
    have : PreservesColimitsOfSize.{0, 0} ((evaluation I C).obj i) := by
      constructor
      intro K _
      infer_instance
    exact (of_preserves ((evaluation I C).obj i)).comp (preservesCof_eval i) h
  exact ⟨fun ι => ⟨preservesColimit_of_evaluation _ _ fun i =>
      ((k i).coproduct ι).preservesColimit⟩,
    fun f g hf => preservesColimit_of_evaluation _ _ fun i => (k i).cobase f g hf,
    fun X s => preservesColimit_of_evaluation _ _ fun i => (k i).seq X s⟩

/-- Cell generation test, via free diagrams. -/
theorem maps_cof {F : (I ⥤ C) ⥤ D} (h : PreservesCellColimits F)
    {M : MorphismProperty D} (m : Cellular M)
    (k : ∀ i, cof C ≤ M.inverseImage (evaluationLeftAdjoint C i ⋙ F)) :
    cof _ ≤ M.inverseImage F :=
  le_trans (hoDiagram_generated (h.cellular m)
    (fun i _ _ _ hf => ⟨(preservesCof_free i).map hf, k i _ hf⟩)) inf_le_right

variable [HasColimitsOfSize.{0, 0} D]

theorem free_iso (h : PreservesCellColimits T) (i : I) (x : C) :
    IsIso ((freeComparison T i).app x) := by
  have k (j : I) : IsIso (((freeComparison T i).app x).app j) := by
    have := h.coproduct (i ⟶ j)
    exact inferInstanceAs (IsIso (sigmaComparison T (fun _ : i ⟶ j => x)))
  apply NatIso.isIso_of_isIso_app

theorem post_push [HasCofFactorization D] (h : PreservesCellColimits T) (p : PreservesCof T) :
    PreservesCof ((whiskeringRight I C D).obj T) := by
  refine h.post.maps_cof cellular_cof ?_
  intro i x y f hf
  have := h.free_iso i x
  have := h.free_iso i y
  exact ((cof _).arrow_mk_iso_iff
    (Arrow.isoMk (asIso ((freeComparison T i).app x))
      (asIso ((freeComparison T i).app y)) ((freeComparison T i).naturality f).symm)).mp
    ((preservesCof_free i).map (p.map hf))

end PreservesCellColimits

namespace PreservesCellColimits

/- Cell induction for comparing functors. -/
private def vertical (D : Type u') [Category.{v'} D] : MorphismProperty (Arrow D) :=
  fun _ _ a => IsIso a.left

private theorem source {f g : Arrow D} (a : f ⟶ g)
    [IsIso f.hom] [IsIso g.hom] : (vertical D).llp a := by
  intro x y b (hb : IsIso b.left)
  constructor
  intro u v s
  let t := v.left ≫ inv b.left
  let k : g ⟶ x :=
    Arrow.homMk t (inv g.hom ≫ t ≫ x.hom) (by rw [IsIso.hom_inv_id_assoc])
  have e : k ≫ b = v := by
    have e₁ : (k ≫ b).left = v.left := (assoc ..).trans (by simp)
    ext
    · exact e₁
    rw [← cancel_epi g.hom, ← Arrow.w, ← Arrow.w, e₁]
  refine ⟨⟨k, ?_, e⟩⟩
  have ek : (a ≫ k).left = u.left := by
    apply (cancel_mono b.left).mp
    exact congrArg (fun z => z.left)
      (show (a ≫ k) ≫ b = u ≫ b by rw [assoc, e, s.w])
  ext
  · exact ek
  rw [← cancel_epi f.hom, ← Arrow.w, ← Arrow.w, ek]

private theorem target {f g : Arrow D} (a : f ⟶ g) (hf : IsInitial f)
    (h : (vertical D).llp a) : IsIso g.hom := by
  let b : Arrow.mk (𝟙 g.left) ⟶ g := Arrow.homMk (𝟙 _) g.hom rfl
  have := h b (inferInstanceAs (IsIso (𝟙 _)))
  let s : CommSq (hf.to _) a b (𝟙 _) := ⟨hf.hom_ext ..⟩
  exact ⟨s.lift.right,
    (Arrow.w s.lift).symm.trans (congrArg (fun z => z.left) s.fac_right),
    congrArg (fun z => z.right) s.fac_right⟩

variable {I : Type} [SmallCategory I] [HasColimitsOfSize.{0, 0} C]
    [HasColimitsOfSize.{0, 0} D]

omit [HasCofFactorization C] in
private theorem arrow_preserves (F : C ⥤ Arrow D) (K : I ⥤ C)
    (l : PreservesColimit K (F ⋙ Arrow.leftFunc))
    (r : PreservesColimit K (F ⋙ Arrow.rightFunc)) :
    PreservesColimit K F := by
  have p : IsIso (colimit.post K F).left := by
    apply (isIso_comp_left_iff (colimit.post (K ⋙ F) Arrow.leftFunc) _).mp
    erw [colimit.post_post]
    infer_instance
  have q : IsIso (colimit.post K F).right := by
    apply (isIso_comp_left_iff (colimit.post (K ⋙ F) Arrow.rightFunc) _).mp
    erw [colimit.post_post]
    infer_instance
  have : IsIso (colimit.post K F) := inferInstanceAs
    (IsIso (Arrow.isoMk (asIso _) (asIso _) (Arrow.w (colimit.post K F))).hom)
  exact preservesColimit_of_isIso_post F K

private theorem arrow (F : C ⥤ Arrow D)
    (l : PreservesCellColimits (F ⋙ Arrow.leftFunc)) (r : PreservesCellColimits
        (F ⋙ Arrow.rightFunc)) :
    PreservesCellColimits F where
  coproduct i := ⟨arrow_preserves _ _
    (l.coproduct i).preservesColimit (r.coproduct i).preservesColimit⟩
  cobase _ _ e := arrow_preserves _ _ (l.cobase _ _ e) (r.cobase _ _ e)
  seq _ s := arrow_preserves _ _ (l.seq _ s) (r.seq _ s)

theorem iso_of_iso_cells {F G : (I ⥤ C) ⥤ D} (α : F ⟶ G)
    (h : PreservesCellColimits F) (k : PreservesCellColimits G)
    (cells : ∀ i x, IsIso (α.app ((evaluationLeftAdjoint C i).obj x)))
    (X : I ⥤ C) (hx : Cofibrant X) : IsIso (α.app X) := by
  let A : (I ⥤ C) ⥤ Arrow D := {
    obj := fun x => Arrow.mk (α.app x)
    map := fun f => Arrow.homMk (F.map f) (G.map f) (α.naturality f)
    map_id := by intro x; ext; exact F.map_id _; exact G.map_id _
    map_comp := by intros; ext; exact F.map_comp ..; exact G.map_comp ..
  }
  have m := arrow A h k
  have := m.coproduct PEmpty
  apply target (A.map (initial.to X)) (initialIsInitial.isInitialObj A _)
  refine m.maps_cof (cellular_llp _) ?_ _ hx
  intro i x y f _
  exact @source _ _ _ _ _ (cells i x) (cells i y)

omit [HasCofFactorization C] in
private theorem eta (i : I) (x : C) :
    IsIso (Sigma.ι (fun _ => x) (𝟙 i) ≫
      colimit.ι ((evaluationLeftAdjoint C i).obj x) i) := by
  let k := (evaluationAdjunctionRight C i).comp colimConstAdj
  have e : k.unit.app x = Sigma.ι (fun _ => x) (𝟙 i) ≫
      colimit.ι ((evaluationLeftAdjoint C i).obj x) i := by
    unfold k
    rw [Adjunction.comp_unit_app, evaluationAdjunctionRight_unit_app]
    rfl
  rw [← e, isIso_iff_coyoneda_map_bijective]
  intro z
  exact (k.homEquiv x z).bijective

theorem colimit_cofibrant (h : PreservesCellColimits T) (i : I) (x : C) :
    IsIso (colimit.post ((evaluationLeftAdjoint C i).obj x) T) := by
  have a := eta i (T.obj x)
  have c := h.free_iso i x
  apply (isIso_comp_left_iff (colim.map ((freeComparison T i).app x)) _).mp
  apply (isIso_comp_left_iff
    (Sigma.ι (fun _ => T.obj x) (𝟙 i) ≫
      colimit.ι ((evaluationLeftAdjoint D i).obj (T.obj x)) i) _).mp
  erw [assoc, ι_colimMap_assoc, colimit.ι_post, ← assoc,
    ι_comp_sigmaComparison, ← T.map_comp]
  have := eta i x
  infer_instance

variable [HasCofFactorization D] [Relative C] [CofCategory C]

theorem colimit (h : PreservesCellColimits T) (p : PreservesCof T)
    (X : I ⥤ C) (hx : Cofibrant X) : PreservesColimit X T := by
  let α : (whiskeringRight I C D).obj T ⋙ colim ⟶ colim ⋙ T := {
    app Y := Limits.colimit.post Y T
    naturality := by
      intro X Y f
      apply Limits.colimit.hom_ext (F := X ⋙ T)
      intro i
      erw [ι_colimMap_assoc, Limits.colimit.ι_post, Limits.colimit.ι_post_assoc,
        ← T.map_comp, ← T.map_comp, ι_colimMap]
  }
  have : IsIso (Limits.colimit.post X T) :=
    iso_of_iso_cells α
      (h.post.comp (h.post_push p) (of_preserves _))
      ((of_preserves _).comp preservesTrivialCof_colim.preservesCof h)
      h.colimit_cofibrant X hx
  exact preservesColimit_of_isIso_post T X

end PreservesCellColimits

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    [HasCofFactorization D] [Relative C] [Relative D] [CofCategory C] [CofCategory D]

theorem Homotopical.keeps_of_cells (d : Homotopical T) (p : PreservesCof T)
    (h : PreservesCellColimits T) :
    d.KeepsColimits := by
  intro I _ _ _ _ hf
  refine d.preservesHocolim_of_cofibrant ?_ hf
  intro Y w
  have := h.colimit p Y w
  have := h.post (I := I) |>.coproduct PEmpty
  exact ((h.post_push p).cofibrant w).isCocone (isColimitOfPreserves T (colimit.isColimit Y))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace PreservesTrivialCof

universe w' z'
variable [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C] [CofCategory C]
variable {D : Type z'} [Category.{w'} D] [Relative D] [HasCofFactorization D]
variable {T : C ⥤ D}

def comparison (T : C ⥤ D) : cofibrantReplacement C ⋙ T ⟶ T where
  app x := T.map (augment.app x)
  naturality x y f := by
    change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
    rw [← T.map_comp, ← T.map_comp, augment.naturality]
    rfl

theorem weakEq_comparison (w : PreservesTrivialCof T) {x : C} (hx : Cofibrant x) :
    WeakEq ((comparison T).app x) :=
  w.brown (cofibrant_replacement _) hx (weakEq_augment x)

theorem homotopical_resolved (w : PreservesTrivialCof T) :
    Homotopical (cofibrantReplacement C ⋙ T) := by
  intro x y f hf
  apply w.brown (cofibrant_replacement _) (cofibrant_replacement _)
  apply (weakEq_augment y).left.mp
  rw [augment.naturality]
  exact (weakEq_augment x).comp hf

theorem keeps_resolved (w : PreservesTrivialCof T) [PreservesColimitsOfSize.{0, 0} T]
    [HasColimitsOfSize.{0, 0} D] [CofCategory D] :
    w.homotopical_resolved.KeepsColimits := by
  intro I _ X x f hf
  refine w.homotopical_resolved.preservesHocolim_of_cofibrant ?_ hf
  intro Y hY
  let c := colimit.cocone Y
  have hfree : Cofibrant (Y ⋙ T) :=
    (w.preservesCof.post (PreservesConnectedColimits.of_preserves T)).cofibrant hY
  have h : IsHocolim (ho (T.mapCocone c).ι) :=
    hfree.isCocone (isColimitOfPreserves T (colimit.isColimit _))

  let a := comparison T
  have hy : IsIso (ho (whiskerLeft Y a)) :=
    WeakEq.isIso (fun i => w.weakEq_comparison (hY.obj i))
  have hx : IsIso (ho (a.app c.pt)) :=
    (w.weakEq_comparison (preservesTrivialCof_colim.preservesCof.cofibrant hY)).isIso
  have eq : whiskerLeft Y a ≫ (T.mapCocone c).ι =
      ((cofibrantReplacement C ⋙ T).mapCocone c).ι ≫ (const I).map (a.app c.pt) := by
    ext i
    exact (a.naturality (c.ι.app i)).symm
  have h' := (h.pre (ho (whiskerLeft Y a))).post (inv (ho (a.app c.pt)))
  rw [← ho_comp, eq, ho_comp, ← hoConst_ho, assoc, ← HoAction.comp,
    IsIso.hom_inv_id, HoAction.id, comp_id] at h'
  exact h'

end PreservesTrivialCof

end

end OAI.CategoryTheory.DG
