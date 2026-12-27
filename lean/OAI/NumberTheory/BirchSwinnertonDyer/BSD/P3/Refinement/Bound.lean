module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# A preservation test for diagram-bound operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

/-- Inclusion of the wide twists. -/
abbrev wideTwists (p : Nat.Primes) (I : Type) [Finite I] [LinearOrder I] :
    {D : Twist I (RefinedPole p) Seam // D.Wide} ⥤ Twist I (RefinedPole p) Seam :=
  Monotone.functor (Subtype.mono_coe _)

/-- Given two diagrams with readouts and maps thereon, a compatibility criterion:
all arrows of diagrams-with-readout after applying the functors
intertwine the given maps. -/
def CompareAfter {C C' D J : Type*} [Category* C] [Category* C'] [Category* D] [Category* J]
    (F : C ⥤ D) (F' : C' ⥤ D) (V : J ⥤ C) (V' : J ⥤ C') (j : J) {Y : C} {Y' : C'}
    (q : V.obj j ⟶ Y) (q' : V'.obj j ⟶ Y') (a : Y ⟶ Y) (a' : Y' ⟶ Y') : Prop :=
  ∀ (g : V ⋙ F ⟶ V' ⋙ F') (t : F.obj Y ⟶ F'.obj Y'),
    F.map q ≫ t = g.app j ≫ F'.map q' → F.map a ≫ t = t ≫ F'.map a'

/-- On a readout Y from a diagram, a map is controlled after applying F
if endomorphisms of the resulting diagram-with-readout respect that map. -/
abbrev BoundAfter {C D J : Type*} [Category* C] [Category* D] [Category* J]
    (F : C ⥤ D) (V : J ⥤ C) (j : J) {Y : C} (q : V.obj j ⟶ Y) (a : Y ⟶ Y) : Prop :=
  CompareAfter F F V V j q q a a

namespace CompareAfter
universe h
variable {P : Type*} [Category.{h} P] [Preadditive P]

private abbrev viaTest (F : Obj P ⥤ AddCommGrpCat.{h}) [F.Additive] :=
  Obj.eval (P := P) ⟨reps P ⋙ F, show (reps P ⋙ F).Additive from inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private lemma compare (F : Obj P ⥤ AddCommGrpCat.{h}) [F.Additive] :
    ∃ e : ∀ X, (reps P).essImage X → (F.obj X ≅ (viaTest F).obj X),
      ∀ X Y hX hY (f : X ⟶ Y),
        F.map f ≫ (e Y hY).hom = (e X hX).hom ≫ (viaTest F).map f := by
  choose p t using fun X (h : (reps P).essImage X) => h
  let s X h := (t X h).some
  refine ⟨fun X h => F.mapIso (s X h).symm ≪≫ (viaTest F).mapIso (s X h), ?_⟩
  intro X Y hX hY f
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (F.map (s X hX).hom),
    ← cancel_mono ((viaTest F).map (s Y hY).inv)]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc _ (s X hX).inv, Iso.hom_inv_id, F.map_id, Category.id_comp]
  simp only [← Functor.map_comp, Iso.hom_inv_id]
  erw [(viaTest F).map_id, Category.comp_id, ← F.map_comp, ← F.map_comp]
  rw [← (reps P).map_preimage ((s X hX).hom ≫ f ≫ (s Y hY).inv)]
  rfl

variable {J : Type*} [Category* J] {V : J ⥤ Obj P} {j : J} {Y : Obj P}
  {q : V.obj j ⟶ Y} {a : Y ⟶ Y}
variable {P' : Type*} [Category.{h} P'] [Preadditive P']
  {V' : J ⥤ Obj P'} {Y' : Obj P'} {q' : V'.obj j ⟶ Y'} {a' : Y' ⟶ Y'}

set_option backward.isDefEq.respectTransparency false in
private lemma of_test (hV : ∀ i, (reps P).essImage (V.obj i))
    (hY : (reps P).essImage Y)
    (hV' : ∀ i, (reps P').essImage (V'.obj i))
    (hY' : (reps P').essImage Y')
    (h : ∀ r r', CompareAfter (Obj.eval r) (Obj.eval r') V V' j q q' a a')
    (F : Obj P ⥤ AddCommGrpCat.{h}) [F.Additive]
    (F' : Obj P' ⥤ AddCommGrpCat.{h}) [F'.Additive] :
    CompareAfter F F' V V' j q q' a a' := by
  intro g t sq
  obtain ⟨e, he⟩ := compare F
  let E : V ⋙ F ≅ V ⋙ viaTest F := NatIso.ofComponents
    (fun i => e _ (hV i)) (fun f => he _ _ _ _ (V.map f))
  let s := e _ hY
  have hq : F.map q ≫ s.hom = E.hom.app j ≫ (viaTest F).map q := he _ _ _ _ q
  have ha : F.map a ≫ s.hom = s.hom ≫ (viaTest F).map a := he _ _ _ _ a
  obtain ⟨e', he'⟩ := compare F'
  let E' : V' ⋙ F' ≅ V' ⋙ viaTest F' := NatIso.ofComponents
    (fun i => e' _ (hV' i)) (fun f => he' _ _ _ _ (V'.map f))
  let s' := e' _ hY'
  have hq' : F'.map q' ≫ s'.hom = E'.hom.app j ≫ (viaTest F').map q' := he' _ _ _ _ q'
  have ha' : F'.map a' ≫ s'.hom = s'.hom ≫ (viaTest F').map a' := he' _ _ _ _ a'
  have h' : (viaTest F).map a ≫ s.inv ≫ t ≫ s'.hom =
      (s.inv ≫ t ≫ s'.hom) ≫ (viaTest F').map a' := by
    apply (show CompareAfter (viaTest F) (viaTest F') V V' j q q' a a' from h _ _)
      (E.inv ≫ g ≫ E'.hom)
    simp only [NatTrans.comp_app, Category.assoc]
    rw [← cancel_epi (E.hom.app j), ← Category.assoc, ← hq, Category.assoc,
      s.hom_inv_id_assoc, ← Category.assoc, sq, Category.assoc, hq',
      E.hom_inv_id_app_assoc]
  rw [← cancel_mono s'.hom]
  have k := congrArg (s.hom ≫ ·) h'
  rw [Category.assoc, ← Category.assoc, ← ha, Category.assoc] at k
  simpa only [Category.assoc, ← ha', s.hom_inv_id_assoc] using k

/-- Control on evaluation tests implies control after any additive functor
(to a category with the same Hom universe), provided the diagram and readout
have represented values. -/
lemma of_eval (hV : ∀ i, (reps P).essImage (V.obj i))
    (hY : (reps P).essImage Y)
    (hV' : ∀ i, (reps P').essImage (V'.obj i))
    (hY' : (reps P').essImage Y')
    (h : ∀ r r', CompareAfter (Obj.eval r) (Obj.eval r') V V' j q q' a a')
    {C : Type*} [Category.{h} C] [Preadditive C]
    (F : Obj P ⥤ C) [F.Additive]
    (F' : Obj P' ⥤ C) [F'.Additive] :
    CompareAfter F F' V V' j q q' a a' := by
  intro g t sq
  let T := preadditiveCoyoneda.obj (.op (F.obj Y))
  have k : T.map (F.map a ≫ t) = T.map (t ≫ F'.map a') := by
    rw [T.map_comp, T.map_comp]
    exact of_test hV hY hV' hY' h (F ⋙ T) (F' ⋙ T) (Functor.whiskerRight g T) (T.map t) (by
      change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
      rw [← T.map_comp, ← T.map_comp, sq])
  have e : (𝟙 _) ≫ (F.map a ≫ t) = (𝟙 _) ≫ (t ≫ F'.map a') :=
    ConcreteCategory.congr_hom k (𝟙 (F.obj Y))
  simpa using e

end CompareAfter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
