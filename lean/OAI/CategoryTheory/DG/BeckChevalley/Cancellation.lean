import OAI.CategoryTheory.DG.BaseChange.Mates
import OAI.CategoryTheory.DG.DGModule.Generators

/-!
Beck–Chevalley squares admit horizontal and vertical cancellation criteria and are closed under
tensor products.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Horizontal cancellation and tensor product of `BeckChevalley` squares. Fiber restriction
preserves extension along a vertical of the form u ▷ D (using strict kernel
`BeckChevalley`). Jointly these restrictions detect equivalences, so we can prove
`BeckChevalley` on a product by testing restrictions. -/

variable {A B C D X Y Z : DG.DGCat}
open Category DGModule MonoidalCategory

namespace BeckChevalley

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

/-- Cancel a square on the left given `BeckChevalley` and generation at bottom. -/
theorem cancel_horiz {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : BeckChevalley s t u v) (w' : CommSq s' u u' v')
    (p : BeckChevalley (s ≫ s') t u' (v ≫ v')) (d : DGCat.SplitGenerates v) :
    BeckChevalley s' u u' v' := by
  have := (DGCat.splitGenerates_iff v).mp d
  exact cancel_left w w' p

/-- Cancel a family on the left given joint generation. -/
theorem cancel_horiz_family {ι : Type*} {D E : ι → DG.DGCat}
    {s : (i : ι) → D i ⟶ X} {t : (i : ι) → D i ⟶ E i}
    {v : (i : ι) → E i ⟶ Z}
    {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : ∀ i, BeckChevalley (s i) (t i) u (v i)) (w' : CommSq s' u u' v')
    (p : ∀ i, BeckChevalley (s i ≫ s') (t i) u' (v i ≫ v'))
    (d : Z.bundled.Generates (fun x : (Σ i, (E i).Obj) => (v x.1).obj x.2)) :
    BeckChevalley s' u u' v' where
  sq := w'
  exact := by
    intro M N k hk
    refine detects w ((DGCat.generates_res_iff _).mp d) ?_
    intro i
    rw [← square_horiz (w i).sq w']
    exact (p i).exact hk

theorem of_tests (w : CommSq s t u v) (test : BaseChange.Tests w)
    (h : ∀ M, ProjectivelyCofibrant M → ProjectivelyCofibrant (restrict s M)) :
    BeckChevalley s t u v := by
  apply of_projCof w
  intro M hm
  rw [square_ho, ProjectivelyCofibrant.universalArrow_iff _ (h M hm)]
  have := BaseChange.tests_baseChange w M test
  exact WeakEq.iso _

open Grassmann

theorem column (t : A ⟶ B) (c : C.Obj) :
    BeckChevalley (alongA A c) t (t ▷ C) (alongA B c) :=
  of_tests _ (BaseChange.alongA_tests t c) (fun _ h => ProjectivelyCofibrant.column h c)

theorem row (c : C.Obj) (t : A ⟶ B) :
    BeckChevalley (alongB c A) t (C ◁ t) (alongB c B) :=
  of_tests _ (BaseChange.alongB_tests t c) (fun _ h => ProjectivelyCofibrant.row h c)

end BeckChevalley

namespace Grassmann

theorem alongA_eq (A : DG.DGCat) (b : B.Obj) : alongA A b = DGCat.rightPt A b := by
  apply GrassmannArrow.hom_ext
  rintro ⟨x, y, w⟩
  apply congrArg (@GrassmannArrow.mk (A ⊗ B) (x, b) (y, b))
  change via (alongA A b) w = via (DGCat.rightPt A b) w
  unfold DGCat.rightPt
  erw [via_alongA, via_comp, via_rightUnitor_inv, via_tensorHom, via_ident, via_id]
  rfl

theorem alongB_eq (a : A.Obj) (B : DG.DGCat) : alongB a B = DGCat.leftPt a B := by
  apply GrassmannArrow.hom_ext
  rintro ⟨x, y, w⟩
  apply congrArg (@GrassmannArrow.mk (A ⊗ B) (a, x) (a, y))
  change via (alongB a B) w = via (DGCat.leftPt a B) w
  unfold DGCat.leftPt
  erw [via_alongB, via_comp, via_leftUnitor_inv, via_tensorHom, via_ident, via_id]
  rfl

theorem alongA_tensor (f : A ⟶ B) (g : C ⟶ D) (c : C.Obj) :
    alongA A c ≫ (f ⊗ₘ g) = f ≫ alongA B (g.obj c) := by

  rw [alongA_eq, alongA_eq, DGCat.rightPt, DGCat.rightPt, Category.assoc, tensorHom_comp_tensorHom,
    DGCat.point_comp, id_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, id_comp, comp_id]

theorem alongB_tensor (f : A ⟶ B) (g : C ⟶ D) (a : A.Obj) :
    alongB a C ≫ (f ⊗ₘ g) = g ≫ alongB (f.obj a) D := by

  rw [alongB_eq, alongB_eq, DGCat.leftPt, DGCat.leftPt, Category.assoc, tensorHom_comp_tensorHom,
    DGCat.point_comp, id_comp, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, id_comp, comp_id]

end Grassmann

namespace BeckChevalley

open Grassmann

theorem rightPt (t : A ⟶ B) (c : C.Obj) :
    BeckChevalley (DGCat.rightPt A c) t (t ▷ C) (DGCat.rightPt B c) := by
  rw [← alongA_eq, ← alongA_eq]
  exact BeckChevalley.column t c

theorem leftPt (c : C.Obj) (t : A ⟶ B) :
    BeckChevalley (DGCat.leftPt c A) t (C ◁ t) (DGCat.leftPt c B) := by
  rw [← alongB_eq, ← alongB_eq]
  exact BeckChevalley.row c t

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem tensor_column (w : BeckChevalley s t u v) (g : C ⟶ D) :
    BeckChevalley (s ⊗ₘ g) (t ▷ C) (u ▷ D) (v ⊗ₘ g) := by
  refine cancel_horiz_family (fun c => BeckChevalley.column t (C := C) c) ?_ ?_ ?_
  · constructor
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, id_comp, comp_id, w.sq.w]
  · intro c
    rw [alongA_tensor, alongA_tensor]
    exact w.horiz (BeckChevalley.column u (g.obj c))
  · intro M h
    rintro ⟨y, c⟩
    exact h ⟨c, y⟩

theorem tensor_row (g : C ⟶ D) (w : BeckChevalley s t u v) :
    BeckChevalley (g ⊗ₘ s) (C ◁ t) (D ◁ u) (g ⊗ₘ v) := by
  refine cancel_horiz_family (fun c : C.Obj => BeckChevalley.row c t) ?_ ?_ ?_
  · constructor
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, w.sq.w]
  · intro c
    rw [alongB_tensor, alongB_tensor]
    exact w.horiz (BeckChevalley.row (g.obj c) u)
  · intro M h
    rintro ⟨c, y⟩
    exact h ⟨c, y⟩

/-- Objectwise tensor product is `BeckChevalley`. -/
theorem tensor {A' X' Y' Z' : DG.DGCat} {s' : A' ⟶ X'} {t' : A' ⟶ Y'}
    {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    (w : BeckChevalley s t u v) (w' : BeckChevalley s' t' u' v') :
    BeckChevalley (s ⊗ₘ s') (t ⊗ₘ t') (u ⊗ₘ u') (v ⊗ₘ v') := by
  simpa only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, id_comp, comp_id]
    using (w.tensor_column s').vert (w'.tensor_row v)

theorem whiskerRight (w : BeckChevalley s t u v) (C : DG.DGCat) :
    BeckChevalley (s ▷ C) (t ▷ C) (u ▷ C) (v ▷ C) := by
  simpa only [tensorHom_id] using w.tensor_column (𝟙 C)

end BeckChevalley

/-! ## Full faithfulness and change of square -/

namespace DGCat

/-- Pointwise full faithfulness iff all derived units are isomorphisms at that point. -/
theorem point_unit_iff (f : A ⟶ B) (y : A.Obj) :
    (∀ x, (f.map x y).QuasiIso) ↔
      ∀ {M : DGModule A} {N : DGModule B} {k : DerivedHom M (restrict f N)},
        UniversalArrow (derivedRestrict f) k → IsIso (derivedEval y k) := by
  constructor
  · intro h M N k hk
    let e := ho (augment.app M)
    have hu := (ProjectivelyCofibrant.universalArrow f (projCof_resolve M)).pre (inv e)
    have := hu.isIso_desc hk
    rw [← hu.fac k, HoAction.comp, HoAction.comp, derivedEval_ho]
    have := (ProjectivelyCofibrant.unit_at f y h (projCof_resolve M)).isIso
    infer_instance
  · intro h x
    exact (iso_derivedEval_ho y (corepMapOver f x)).mp (h (universalArrow_corep f x))

theorem qff_unit_iff (f : A ⟶ B) :
    QuasiFullyFaithful f ↔
      ∀ {M : DGModule A} {N : DGModule B} {k : DerivedHom M (restrict f N)},
        UniversalArrow (derivedRestrict f) k → IsIso k := by
  constructor
  · intro h M N k hk
    rw [iso_ev_iff]
    intro y
    exact (point_unit_iff f y).mp (fun x => h x y) hk
  · intro h x y
    exact (point_unit_iff f y).mpr (fun hk => (iso_ev_iff _).mp (h hk) y) x

theorem QuasiFullyFaithful.unit {f : A ⟶ B} (h : QuasiFullyFaithful f)
    {M : DGModule A} {N : DGModule B} {k : DerivedHom M (restrict f N)}
    (hk : UniversalArrow (derivedRestrict f) k) : IsIso k :=
  (qff_unit_iff f).mp h hk

theorem MoritaEquivalence.equivalence {f : A ⟶ B} (h : MoritaEquivalence f) :
    (derivedRestrict f).functor.IsEquivalence := by
  have := (splitGenerates_iff f).mp h.2
  exact equivalence_of_unit f (fun _ => h.1.unit)

/-- Restriction is an equivalence iff the map is Morita. -/
theorem morita_iff (f : A ⟶ B) :
    MoritaEquivalence f ↔ (derivedRestrict f).functor.IsEquivalence := by
  refine ⟨MoritaEquivalence.equivalence, fun h => ⟨?_, ?_⟩⟩
  · exact (qff_unit_iff f).mpr (fun hk => (universalArrow_equivalence f _).mp hk)
  · exact (splitGenerates_iff f).mpr inferInstance

end DGCat

namespace BeckChevalley

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

open _root_.OAI.CategoryTheory.DG.DGCat

theorem morita_horiz (w : CommSq s t u v) (hs : MoritaEquivalence s) (hv : MoritaEquivalence v) :
    BeckChevalley s t u v := by
  have := hs.equivalence
  have := hv.equivalence
  exact equiv_horiz w

theorem morita_vert (w : CommSq s t u v) (ht : MoritaEquivalence t) (hu : MoritaEquivalence u) :
    BeckChevalley s t u v := by
  have := ht.equivalence
  have := hu.equivalence
  exact equiv_vert w

theorem morita_iff {A' X' Y' Z' : DG.DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    (w : CommSq s t u v) (w' : CommSq s' t' u' v')
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (ha : MoritaEquivalence a) (hx : MoritaEquivalence x) (hy : MoritaEquivalence y)
      (hz : MoritaEquivalence z)
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    BeckChevalley s t u v ↔ BeckChevalley s' t' u' v' := by
  have := ha.equivalence
  have := hx.equivalence
  have := hy.equivalence
  have := hz.equivalence
  exact equiv_iff w w' a x y z hs ht hu hv

theorem diag_qff_iff (f : A ⟶ B) :
    BeckChevalley (𝟙 A) (𝟙 A) f f ↔ QuasiFullyFaithful f := by
  have := derivedRestrict_equiv_iso (𝟙 A)
  have sq (w : CommSq (𝟙 A) (𝟙 A) f f) {M : DGModule A} {N : DGModule B}
      (k : DerivedHom M (restrict f N)) : square w k = k := by
    unfold square; rw [derivedCast_rfl]
    exact (comp_id _).trans (derivedRestrict_id k)
  constructor
  · intro b
    rw [qff_unit_iff]
    intro M N k hk
    have := (universalArrow_equivalence _ _).mp (b.exact hk)
    rw [sq] at this
    exact this
  · intro h
    apply of_arrows ⟨rfl⟩
    intro M
    obtain ⟨N, k, hk⟩ := extendsDg f M
    refine ⟨N, k, hk, (universalArrow_equivalence _ _).mpr ?_⟩
    rw [sq]; exact h.unit hk

theorem diag_epi_iff (f : A ⟶ B) :
    BeckChevalley f f (𝟙 B) (𝟙 B) ↔ (derivedRestrict f).functor.Faithful ∧
      (derivedRestrict f).functor.Full := by
  have := derivedRestrict_equiv_iso (𝟙 B)
  constructor
  · intro b
    rw [full_iff]
    intro M
    have := b.exact (universalArrow_iso (𝟙 B) (𝟙 (Ho.of M)))
    unfold square at this
    erw [derivedCast_rfl, HoAction.id, comp_id] at this
    exact this
  · rintro ⟨_, _⟩
    exact equiv_vert ⟨rfl⟩

end BeckChevalley

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Category _root_.OAI.CategoryTheory.DG.DGCat Limits

variable {A B C X Y Z : DG.DGCat}

namespace BeckChevalley

/-- Cancel top square given `BeckChevalley` and generation on right. -/
theorem cancel_vert {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
    (w : BeckChevalley s t u v) (w' : CommSq v t' u' v')
    (p : BeckChevalley s (t ≫ t') (u ≫ u') v') (d : SplitGenerates u) :
    BeckChevalley v t' u' v' := by
  apply ofOpp
  apply w.toOpp.cancel_horiz (w'.flip.map opp) _ ((splitGenerates_opp u).mpr d)
  rw [← opp.map_comp, ← opp.map_comp]
  exact p.toOpp

/-- Cancel family on top given joint generation. -/
theorem cancel_vert_family {ι : Type*} {D E : ι → DG.DGCat}
    {s : (i : ι) → D i ⟶ E i} {t : (i : ι) → D i ⟶ Y}
    {u : (i : ι) → E i ⟶ Z} {v : Y ⟶ Z}
    {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
    (w : ∀ i, BeckChevalley (s i) (t i) (u i) v) (w' : CommSq v t' u' v')
    (p : ∀ i, BeckChevalley (s i) (t i ≫ t') (u i ≫ u') v')
    (d : Z.bundled.Generates (fun x : (Σ i, (E i).Obj) => (u x.1).obj x.2)) :
    BeckChevalley v t' u' v' := by
  apply ofOpp
  refine cancel_horiz_family (fun i => (w i).toOpp) (w'.flip.map opp) ?_ ?_
  · intro i
    rw [← opp.map_comp, ← opp.map_comp]
    exact (p i).toOpp
  · exact (generates_opp Z _).mpr d

end BeckChevalley

class BaseChangeAxioms [Relative DG.DGCat] : Prop where
  generates {I : Type} [SmallCategory I] {D : I ⥤ DG.DGCat}
    {x : DG.DGCat} {c : D ⟶ (Functor.const I).obj x} (hc : IsHocolim (ho c)) :
    x.bundled.Generates
      (fun x : (Σ i, (D.obj i).Obj) => (c.app x.1).obj x.2)
  colim {I : Type} [SmallCategory I] {D E : I ⥤ DG.DGCat}
    (p : D ⟶ E)
    (h : ∀ ⦃i j : I⦄ (a : i ⟶ j), BeckChevalley (D.map a) (p.app i) (p.app j) (E.map a))
    {x : DG.DGCat} {c : D ⟶ (Functor.const I).obj x} {y : DG.DGCat} {d : E ⟶ (Functor.const I).obj y}
    (hc : IsHocolim (ho c)) (hd : IsHocolim (ho d))
    (g : x ⟶ y)
    (w : ∀ i, CommSq (c.app i) (p.app i) g (d.app i))
    (i : I) :
    BeckChevalley (c.app i) (p.app i) g (d.app i)
  colim_flip {I : Type} [SmallCategory I] {D E : I ⥤ DG.DGCat}
    (p : D ⟶ E)
    (h : ∀ ⦃i j : I⦄ (a : i ⟶ j), BeckChevalley (p.app i) (D.map a) (E.map a) (p.app j))
    {x : DG.DGCat} {c : D ⟶ (Functor.const I).obj x} {y : DG.DGCat} {d : E ⟶ (Functor.const I).obj y}
    (hc : IsHocolim (ho c)) (hd : IsHocolim (ho d))
    (g : x ⟶ y)
    (w : ∀ i, CommSq (p.app i) (c.app i) (d.app i) g)
    (i : I) :
    BeckChevalley (p.app i) (c.app i) (d.app i) g

end

end OAI.CategoryTheory.DG
