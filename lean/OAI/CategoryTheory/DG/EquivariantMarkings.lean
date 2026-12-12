import OAI.CategoryTheory.DG.MarkingSystem
import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.CategoryTheory.DG.PresheafModels
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.SimplicialHomotopy.LocalSystems

/-!
Invariant labelled objects admit strict equivariant models under a factorization hypothesis.
-/

/-! ## Strictifying invariant labelled solutions -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace InvolutionData

lemma restrict_exists (s : InvolutionData D) (F : C ⥤ D) [F.Full] [F.Faithful]
    (h : ∀ X, ∃ Y, Nonempty (F.obj Y ≅ s.R.obj (F.obj X))) :
    ∃ r : InvolutionData C, Nonempty (r.Intertwiner s F) := by
  choose b i using h
  let e X := (i X).some
  let R : C ⥤ C :=
    { obj := b
      map := fun {X Y} f => F.preimage ((e X).hom ≫ s.R.map (F.map f) ≫ (e Y).inv)
      map_id := fun X => F.map_injective (by simp)
      map_comp := fun _ _ => F.map_injective (by simp) }
  have nat {X Y} (f : X ⟶ Y) :
      F.map (R.map f) ≫ (e Y).hom = (e X).hom ≫ s.R.map (F.map f) := by
    simp [R]
  let a (X : C) : X ≅ R.obj (R.obj X) :=
    F.preimageIso (asIso (s.step _) ≪≫ (e (R.obj X) ≪≫ s.R.mapIso (e X)).symm)
  have law (X : C) :
      F.map (a X).hom ≫ (e _).hom ≫ s.R.map (e X).hom = s.step _ := by
    simp [a, preimageIso]
  have natural {X Y} (f : X ⟶ Y) :
      f ≫ (a Y).hom = (a X).hom ≫ R.map (R.map f) := by
    apply F.map_injective
    rw [← cancel_mono ((e (R.obj Y)).hom ≫ s.R.map (e Y).hom),
      map_comp_assoc, law, s.natural, map_comp_assoc,
      (reassoc_of% nat), ← map_comp, nat, map_comp,
      (reassoc_of% law)]
  have step (X : C) : R.map (a X).hom = (a (R.obj X)).hom := by
    apply F.map_injective
    rw [← cancel_mono ((e (R.obj (R.obj X))).hom ≫
        s.R.map (e (R.obj X)).hom ≫ s.R.map (s.R.map (e X).hom)),
        (reassoc_of% law), (reassoc_of% nat),
        ← s.R.map_comp, ← s.R.map_comp, law, s.map_step, s.natural]
  let r : InvolutionData C :=
    { R := R
      step := fun X => (a X).hom
      natural := natural
      map_step := step }
  exact ⟨r, ⟨⟨fun X => (e X).hom, nat, law⟩⟩⟩

open clubFilter Filter

lemma small_diagram [LocallySmall.{0} C] (t : InvolutionData C) (h : DiagramConnected C) :
    ∃ (I : Type) (_ : SmallCategory I) (s : InvolutionData I) (F : I ⥤ C),
      Aspheric I ∧ Nonempty (s.Intertwiner t F) := by
  have cl := each (fun X => clubFilter.mem (t.R.obj X))
  obtain ⟨S, sm, m, k⟩ := ((clubFilter.small C).and (h.finiteDiagramConnected.and cl)).exists
  have := ess_sub S
  let e := equivSmallModel.{0} (sub S).FullSubcategory
  have m' := (ZigzagEquivalence.equiv e).finiteDiagramConnected.mp m
  let F := e.inverse ⋙ (sub S).ι
  have keep : ∀ X, ∃ Y, Nonempty (F.obj Y ≅ t.R.obj (F.obj X)) := by
    intro X
    let Z : (sub S).FullSubcategory := ⟨_, k _ (e.inverse.obj X).property⟩
    exact ⟨e.functor.obj Z, ⟨(sub S).ι.mapIso (e.unitIso.symm.app Z)⟩⟩
  obtain ⟨s, b⟩ := restrict_exists t F keep
  have := m'.nonempty
  exact ⟨_, inferInstance, s, F, Aspheric.of_finite (fun _ => m'.zigzag), b⟩

variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] {t : InvolutionData C}

lemma Preserves.factorization_track (h : t.Preserves (trivialFib C)) :
    t.FactorizationData (cof C) (trivialFib C) where
  cellular := cellular_llp _
  seqClosed := seqColimitClosed_arrow _
  preserves := h.llp
  factor := inferInstance

lemma Preserves.free (h : t.Preserves (trivialFib C)) {X : C} (x : t.Equivariant X) :
    ∃ Y : C, ∃ (y : t.Equivariant Y) (p : Y ⟶ X),
      Cofibrant Y ∧ trivialFib C p ∧ y.Intertwines x p := by
  obtain ⟨Y, y, i, p, a, b, -, k, -⟩ :=
    h.factorization_track.split (x.equivariant_initial initialIsInitial (initial.to X))
  rw [initial.hom_ext i (initial.to Y)] at a
  exact ⟨Y, y, p, a, b, k⟩

lemma Preserves.trivialFib_diagramInvolution (h : t.Preserves (trivialFib C))
    {I : Type} [SmallCategory I] (s : InvolutionData I) :
    (s.diagramInvolution t).Preserves (trivialFib (I ⥤ C)) :=
  fun _ _ f w => (trivialFib_iff_app _).mpr fun _ =>
    h _ ((trivialFib_iff_app f).mp w _)

end InvolutionData

namespace MarkingSystem

variable [Relative C] {P : ObjectProperty C} {L : MarkingSystem P}
variable {t : InvolutionData C} {h : ∀ {x}, P x → P (t.R.obj x)}

namespace Involution

variable {I : Type} [SmallCategory I] {s : InvolutionData I}

def forgetFixed (z : L.Involution t @h) (d : Homotopical t.R)
    {X : I ⥤ L.Space}
    (u : (s.diagramInvolution (z.twice d)).Equivariant X) :
    (s.diagramInvolution t).Equivariant (X ⋙ L.forget) where
  hom := whiskerRight u.hom L.forget
  law := NatTrans.ext <| funext fun i =>
    congrArg (fun k => k.base.val) (InvolutionData.law_app u i)

variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C]

lemma fixed_of_diagram (z : L.Involution t @h) (d : Homotopical t.R)
    (ht : t.Preserves (trivialFib C)) (m : FullSubcat.WeakEqInvariant P) (a : Aspheric I)
    {X : I ⥤ L.Space} (u : (s.diagramInvolution (z.twice d)).Equivariant X) :
    ∃ A : C, ∃ v : t.Equivariant A, ∃ hA : P A, ∃ b : L.Tag A hA,
      L.Preserved v.hom b (z.turn b) := by
  have := a.connected
  obtain ⟨Y, y, p, hY, hp, k⟩ := (ht.trivialFib_diagramInvolution s).free (z.forgetFixed d u)
  have w : WeakEq p := trivialFib_weakEq hp
  have invs : Inverts ⊤ Y := by
    intro i j f _
    refine (w j).left.mp ?_
    rw [p.naturality]
    exact (w i).comp (X.map f).base.prop
  have wc : WeakEq (colimit.cocone Y).ι := by
    exact CofCategory.sat _ ((a.isHocolim_iff invs _).mp (hY.isCocone (colimit.isColimit Y)))
  let hA : P (colimit Y) :=
    let i := Classical.arbitrary I
    (m (wc i)).mp ((m (w i)).mpr (X.obj i).base.prop)
  have prop (i) : P (Y.obj i) := (m (wc i)).mpr hA
  have eh (i) : ∃ b : L.Tag _ (prop i), L.Preserved (p.app i) b (X.obj i).val :=
    (L.src (w i) _ _).exists
  choose b bp using eh

  let i := Classical.arbitrary I
  obtain ⟨l, lι, -⟩ := L.tgt (wc i) (b i) hA
  have all_leg (j) : L.Preserved (colimit.ι Y j) (b j) l := by
    refine induct_on_objects {k | L.Preserved (colimit.ι Y k) (b k) l} (j₀ := i) lι ?_ j
    intro k m f
    change L.Preserved _ (b k) l ↔ L.Preserved _ (b m) l
    have ftag : L.Preserved (Y.map f) (b k) (b m) := by
      refine L.left_tag (invs f trivial) (w m) (bp m) ?_
      rw [p.naturality]
      exact L.comp_tag (w k) (X.map f).base.prop (bp k) (X.map f).val.down
    rw [← colimit.w Y f]
    exact ⟨L.right_tag (invs f trivial) (wc m) ftag, L.comp_tag (invs f trivial) (wc m) ftag⟩
  refine ⟨_, InvolutionData.sum y, hA, l, ?_⟩
  let r := s.R.obj i
  refine (z.square_iff d (WeakEq.iso (y.hom.app i)) (wc i) (wc r)
    (all_leg i) (all_leg r) (InvolutionData.sum_ι y i)).mp ?_
  exact (z.square_iff d (WeakEq.iso (y.hom.app i)) (w i) (w r)
    (bp i) (bp r) ((InvolutionData.equivariant_diagramInvolution_iff ..).mp k i)).mpr (u.hom.app i).val.down

theorem fixed [LocallySmall.{0} C] (z : L.Involution t @h) (d : Homotopical t.R)
    (ht : t.Preserves (trivialFib C)) (m : FullSubcat.WeakEqInvariant P)
      (l : DiagramConnected L.Space) :
    ∃ A : C, ∃ v : t.Equivariant A, ∃ hA : P A, ∃ b : L.Tag A hA,
      L.Preserved v.hom b (z.turn b) := by
  obtain ⟨I, _, s, F, a, ⟨g⟩⟩ := (z.twice d).small_diagram l
  exact z.fixed_of_diagram d ht m a g.asFixed

end Involution
end MarkingSystem

end

end OAI.CategoryTheory.DG
