import OAI.CategoryTheory.DG.GradedTruncation.Cone
import OAI.CategoryTheory.DG.PrismExtension

/-!
Truncation of a diagram to quantum degree zero detects the corresponding equivalences on its graded
cohomology.
-/

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

open _root_.CategoryTheory Category Functor

attribute [local instance] DGCat.relativeDK

local instance : Saturated DG.DGCat where
  sat f _ := DGCat.dk_sat f

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {X X' : I ⥤ DG.DGCat} {Y Y' : J ⥤ DG.DGCat}
variable {W : MorphismProperty J} {u : I ⥤ J}
variable {f : DerivedHom X (u ⋙ Y)}

namespace Cone

variable (h : Cone)

theorem homotopical : Homotopical h.truncate :=
  fun _ _ _ w => h.dk_map w

def derivedInclusion (A : I ⥤ DG.DGCat) : DerivedHom (A ⋙ h.truncate) A :=
  ho (whiskerLeft A h.inclusion)

theorem natural (a : DerivedHom X X') :
    h.homotopical.post a ≫ h.derivedInclusion X' = h.derivedInclusion X ≫ a :=
  HoAction.natural h.homotopical.post HoAction.refl h.derivedInclusion (by
    intro _ _ p
    unfold derivedInclusion
    have : HoAction.refl (ho p) = ho p := rfl
    rw [Homotopical.post_ho, this, ← ho_comp, ← ho_comp]
    congr 1) a

theorem square (a : DerivedHom X (u ⋙ Y)) :
    h.homotopical.post a ≫ res u (h.derivedInclusion Y) = h.derivedInclusion X ≫ a := by
  rw [derivedInclusion, res_ho]
  exact h.natural a

theorem derivedInclusion_iso_iff :
    IsIso (h.derivedInclusion X) ↔ ∀ i, h.Supported (X.obj i) := by
  rw [derivedInclusion, ← Saturated.weakEq_iff]
  exact forall_congr' fun i => (h.supported_iff (X.obj i)).symm

theorem supported_retract {s : DerivedHom Y (Y ⋙ h.truncate)} (e : s ≫ h.derivedInclusion Y = 𝟙 _) :
    ∀ j, h.Supported (Y.obj j) := by
  have := (h.derivedInclusion_iso_iff (X := Y ⋙ h.truncate)).mpr (fun j => h.supported_truncate _)
  apply h.derivedInclusion_iso_iff.mp
  refine ⟨s ≫ inv (h.derivedInclusion (Y ⋙ h.truncate)) ≫ h.homotopical.post (h.derivedInclusion Y),
      ?_, ?_⟩
  · rw [← assoc, ← h.natural, assoc, IsIso.hom_inv_id_assoc,
      ← HoAction.comp, e, HoAction.id]
  · rw [assoc, assoc, h.natural, IsIso.inv_hom_id_assoc, e]

theorem marked_supported (m : MarkedLan W u f)
    (hx : ∀ i, h.Supported (X.obj i)) :
    ∀ j, h.Supported (Y.obj j) := by
  have := h.derivedInclusion_iso_iff.mpr hx
  obtain ⟨s, hs⟩ := m.exists_desc (Z := Y ⋙ h.truncate)
    (fun _ _ _ b => h.dk_map (m.inverts _ b))
    (inv (h.derivedInclusion X) ≫ h.homotopical.post f)
  have e : s ≫ h.derivedInclusion Y = 𝟙 _ := by
    apply m.ext m.inverts
    rw [HoAction.comp, ← assoc, hs, assoc, square, IsIso.inv_hom_id_assoc, HoAction.id, comp_id]
  exact h.supported_retract e

theorem marked_truncate (m : MarkedLan W u f)
    (hx : ∀ i, h.Supported (X.obj i)) :
    MarkedLan W u (Y := Y ⋙ h.truncate) (h.homotopical.post f) := by
  have := h.derivedInclusion_iso_iff.mpr hx
  have := h.derivedInclusion_iso_iff.mpr (h.marked_supported m hx)
  have r := (m.pre (h.derivedInclusion X)).post (inv (h.derivedInclusion Y))
  erw [← square, assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id] at r
  exact r

end Cone

theorem marked_retract {f' : DerivedHom X' (u ⋙ Y')}
    (m' : MarkedLan W u f') (v : Inverts W Y)
    (i : DerivedHom X X') (j : DerivedHom Y Y')
    (p : DerivedHom X' X) (q : DerivedHom Y' Y)
    (ip : i ≫ p = 𝟙 _) (jq : j ≫ q = 𝟙 _)
    (sq : f ≫ res u j = i ≫ f')
    (sq' : f' ≫ res u q = p ≫ f) :
    MarkedLan W u f where
  inverts := v
  exists_desc h g := by
    obtain ⟨a, e⟩ := m'.exists_desc h (p ≫ g)
    exact ⟨j ≫ a, by rw [HoAction.comp, ← assoc, sq, assoc, e, ← assoc, ip, id_comp]⟩
  ext {_} h {a b} e := by
    have e' : q ≫ a = q ≫ b := by
      apply m'.ext h
      rw [HoAction.comp, HoAction.comp, ← assoc, sq', assoc, e, ← assoc f', sq', assoc]
    rw [← id_comp a, ← jq, assoc, e', ← assoc, jq, id_comp]

theorem marked_zeroQuantum (m : MarkedLan W u f)
    (hx : ∀ i, QuadrantSupported (X.obj i)) :
    MarkedLan W u (Y := Y ⋙ zeroQuantum.truncate) (zeroQuantum.homotopical.post f) := by
  have r := nonnegQuantum.marked_truncate m (fun i x y d z g nd =>
    hx i x y d z g (fun b => nd b.2))
  refine marked_retract r (fun _ _ _ b => zeroQuantum.dk_map (m.inverts _ b))
    (ho (whiskerLeft X Split.inc)) (ho (whiskerLeft Y Split.inc))
    (ho (whiskerLeft X Split.retraction)) (ho (whiskerLeft Y Split.retraction))
    ?_ ?_ ?_ ?_
  · rw [← ho_comp, ← whiskerLeft_comp, Split.retract]
    exact ho_id _
  · rw [← ho_comp, ← whiskerLeft_comp, Split.retract]
    exact ho_id _
  · rw [res_ho]
    exact zeroQuantum.homotopical.whisker_natural nonnegQuantum.homotopical Split.inc f
  · rw [res_ho]
    exact nonnegQuantum.homotopical.whisker_natural zeroQuantum.homotopical Split.retraction f

structure DerivedZeroQuantumEquiv (a : DerivedHom X X') : Prop where
  source (i : I) : QuadrantSupported (X.obj i)
  target (i : I) : QuadrantSupported (X'.obj i)
  iso : IsIso (zeroQuantum.homotopical.post a)

theorem derivedZeroQuantumEquiv_ho_iff (a : X ⟶ X') :
    DerivedZeroQuantumEquiv (ho a) ↔ ∀ i, ZeroQuantumEquiv (a.app i) := by
  have test : IsIso (zeroQuantum.homotopical.post (ho a)) ↔
      ∀ i, zeroQuantum.FullyFaithfulOn (a.app i) ∧ DGCat.EssSurjH₀ (a.app i) := by
    rw [Homotopical.post_ho, ← Saturated.weakEq_iff]
    exact forall_congr' fun i => zeroQuantum.dk_truncate (a.app i)
  constructor
  · exact fun h i => ⟨h.source i, h.target i, (test.mp h.iso i).1, (test.mp h.iso i).2⟩
  · exact fun h => ⟨fun i => (h i).source, fun i => (h i).target,
      test.mpr fun i => ⟨(h i).fullyFaithfulAtZero, (h i).essentiallySurjective⟩⟩

theorem DerivedZeroQuantumEquiv.marked {a : DerivedHom X X'} (ha : DerivedZeroQuantumEquiv a)
    {f' : DerivedHom X' (u ⋙ Y')}
    (m : MarkedLan W u f) (m' : MarkedLan W u f')
    (b : DerivedHom Y Y') (sq : f ≫ res u b = a ≫ f') :
    DerivedZeroQuantumEquiv b where
  source := quadrant.marked_supported m ha.source
  target := quadrant.marked_supported m' ha.target
  iso := by
    apply ((marked_zeroQuantum m ha.source).post_iff _).mp
    rw [Homotopical.res_post, ← HoAction.comp, sq, HoAction.comp]
    have := ha.iso
    exact (marked_zeroQuantum m' ha.target).pre _

end

end OAI.CategoryTheory.DG.GradedTruncation

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

open _root_.CategoryTheory SplitDiagram

attribute [local instance] DGCat.relativeDK

variable {I J : Type} [SmallCategory I] [SmallCategory J] [HasProjections I] [HasProjections J]
variable {u : I ⥤ J} {s : PreservesCuts u} {m : PrismAction (ActiveCat J)}

theorem zeroQuantumEquiv_copy_iff {X Y : SplitDiagram I DG.DGCat} (f : X ⟶ Y) :
    DerivedZeroQuantumEquiv (derivedForget (ho f)) ↔ ∀ i, ZeroQuantumEquiv (f.app i) := by
  rw [derivedForget_ho, derivedZeroQuantumEquiv_ho_iff]
  exact ⟨fun h i => h ⟨i⟩, fun h i => h i.underlying⟩

variable [Saturated DG.DGCat] [ExtendsLeft DG.DGCat] [PointwiseConservative DG.DGCat]
  [Finality DG.DGCat]

theorem zeroQuantumEquiv_prismExtension (e : PrismExtension DG.DGCat s m)
    {X Y : SplitDiagram I DG.DGCat} {f : X ⟶ Y} (h : ∀ i, ZeroQuantumEquiv (f.app i)) :
    ∀ j, ZeroQuantumEquiv ((e.E.map f).app j) := by
  rw [← zeroQuantumEquiv_copy_iff, ← e.homotopical_E.map_ho]
  apply ((zeroQuantumEquiv_copy_iff f).mpr h).marked
    ((e.reflectedLan_arrow X).marked e.real)
    ((e.reflectedLan_arrow Y).marked e.real)
  rw [← PreservesCuts.underlyingMap_post, ← e.arrow_naturality]
  exact HoAction.comp derivedForget _ _

end

end OAI.CategoryTheory.DG.GradedTruncation
