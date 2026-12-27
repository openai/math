module

public import OAI.NumberTheory.BirchSwinnertonDyer.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.Probe

/-!
# Detecting inner constants in a pro-category

For X : Pro (Ind C), the comparison duplicating the inner Ind level
is an isomorphism precisely when X comes from Pro C. Under the assumption
it is an isomorphism we show that every map to an outer constant factors
through an object of C, then apply the general criterion from Range.
The same argument works when the inner level is again a Pro.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pro
open _root_.CategoryTheory CategoryTheory Limits

universe v u
variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]
    {E : Type*} [Category.{v} E]

theorem probe_injective (G : D ⥤ E) [G.Faithful] (X : Pro D) (A : D) :
    Function.Injective (probe (X := X) (A := A) G) := by
  intro f g h
  replace h : (Pro.map G).map f ≫ (mapConstIso G A).hom =
      (Pro.map G).map g ≫ (mapConstIso G A).hom := by simpa [probe] using h
  rw [cancel_mono] at h
  exact (Pro.map G).map_injective h

section

variable (F : C ⥤ D) [F.Full] [F.Faithful]
    {G H : D ⥤ E} (τ : G ⟶ H) (X : Pro D)

omit [F.Full] [F.Faithful] in
theorem mapNatTrans_isIso_of_range
    (h : ∀ A, IsIso (τ.app (F.obj A))) (x : (Pro.map F).essImage X) :
    IsIso ((mapNatTrans τ).app X) := by
  have : IsIso (Functor.whiskerLeft (Pro.map F) (mapNatTrans τ)) := by
    apply isIso_of_constants
    intro A
    change IsIso ((mapNatTrans τ).app ((Pro.map F).obj (Pro.const.obj A)))
    rw [(mapNatTrans τ).isIso_app_iff_of_iso (mapConstIso F A), mapNatTrans_const]
    infer_instance
  obtain ⟨Y, ⟨e⟩⟩ := x
  rw [← (mapNatTrans τ).isIso_app_iff_of_iso e]
  exact inferInstanceAs (IsIso ((Functor.whiskerLeft (Pro.map F) (mapNatTrans τ)).app Y))

/-- If the lift of τ is invertible, maps to constants locally admit
diagonal fillings against τ. -/
theorem probe_diagonal [IsIso ((mapNatTrans τ).app X)] {A}
    (f : X ⟶ Pro.const.obj A) :
    ∃ (B : D) (b : X ⟶ Pro.const.obj B) (k : H.obj B ⟶ G.obj A),
      probe H b ≫ Pro.const.map (k ≫ τ.app A) = probe H f ∧
      probe G b ≫ Pro.const.map (τ.app B ≫ k) = probe G f := by
  obtain ⟨B, b, k, e⟩ := factors_probe H (inv ((mapNatTrans τ).app X) ≫ probe G f)
  refine ⟨B, b, k, ?_, ?_⟩
  · rw [Pro.const.map_comp, ← Category.assoc, e, Category.assoc, ← mapNatTrans_probe,
      IsIso.inv_hom_id_assoc]
  · rw [Pro.const.map_comp, ← Category.assoc, ← mapNatTrans_probe, Category.assoc, e,
      IsIso.hom_inv_id_assoc]

theorem range_of_isIso_left [G.Full] [G.Faithful]
    (fac : ∀ {A B} (f : B ⟶ A) (k : H.obj B ⟶ G.obj A), τ.app B ≫ k = G.map f →
      ∃ (P : C) (i : B ⟶ F.obj P) (r : F.obj P ⟶ A), i ≫ r = f)
    (_ : IsIso ((mapNatTrans τ).app X)) : (Pro.map F).essImage X := by
  apply (essImage_map_iff _ _).mpr
  intro A f
  obtain ⟨B, b, k, -, e⟩ := probe_diagonal τ X f
  obtain ⟨g, h⟩ := G.map_surjective (τ.app B ≫ k)
  obtain ⟨P, i, r, w⟩ := fac g k h.symm
  refine ⟨P, b ≫ Pro.const.map i, Pro.const.map r, probe_injective G X A ?_⟩
  rw [Category.assoc, ← Pro.const.map_comp, w, ← probe_map, h, e]

theorem range_of_isIso_right [H.Full] [H.Faithful]
    (fac : ∀ {A B} (f : B ⟶ A) (k : H.obj B ⟶ G.obj A), k ≫ τ.app A = H.map f →
      ∃ (P : C) (i : B ⟶ F.obj P) (r : F.obj P ⟶ A), i ≫ r = f)
    (_ : IsIso ((mapNatTrans τ).app X)) : (Pro.map F).essImage X := by
  apply (essImage_map_iff _ _).mpr
  intro A f
  obtain ⟨B, b, k, e, -⟩ := probe_diagonal τ X f
  obtain ⟨g, h⟩ := H.map_surjective (k ≫ τ.app A)
  obtain ⟨P, i, r, w⟩ := fac g k h.symm
  refine ⟨P, b ≫ Pro.const.map i, Pro.const.map r, probe_injective H X A ?_⟩
  rw [Category.assoc, ← Pro.const.map_comp, w, ← probe_map, h, e]

end

theorem isIso_ind_dup_iff (X : Pro (Ind C)) :
    IsIso ((mapNatTrans Ind.dup).app X) ↔ (Pro.map Ind.yoneda).essImage X :=
  ⟨range_of_isIso_right _ _ _ Ind.factors_of_factors_dup,
   mapNatTrans_isIso_of_range _ _ _ (fun _ => inferInstance)⟩

theorem isIso_pro_dup_iff (X : Pro (Pro C)) :
    IsIso ((mapNatTrans dup).app X) ↔ (Pro.map Pro.const).essImage X :=
  ⟨range_of_isIso_left _ _ _ factors_of_factors_dup,
   mapNatTrans_isIso_of_range _ _ _ (fun _ => inferInstance)⟩

instance [Abelian C] :
    (Pro.map (Ind.yoneda (C := C))).essImage.IsClosedUnderExtensions :=
  extension_closed_of_isIso (mapNatTrans Ind.dup) _ isIso_ind_dup_iff

instance [Abelian C] :
    (Pro.map (Pro.const (C := C))).essImage.IsClosedUnderExtensions :=
  extension_closed_of_isIso (mapNatTrans dup) _ isIso_pro_dup_iff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pro
