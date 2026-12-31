module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.LabelView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Vessel

/-!
Cargo bridge for a lane of tests sent to a common ambient site.
Leg tuples realized in the common category give a presentation by ambient labels
on the bridge. Each stage maps by a dense view via LabelView: those realized
labels are locally just literal labels, with equality locally detected by
stage agreement. This commutes with translated diagonal substitutions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {B : Display l}

private lemma locally_pi {X : B.Test} {ι : Type} [Finite ι]
    {P : ι → ∀ {Y}, (Y ⟶ X) → Prop}
    (h : ∀ i, Locally X (fun _ f => P i f)) :
    Locally X (fun _ f => ∀ i, P i f) := by
  classical
  have (s : Finset ι) : Locally X (fun _ f => ∀ i ∈ s, P i f) := by
    induction s using Finset.induction_on with
    | empty => exact Locally.all (by simp)
    | @insert i s _ ih => simpa using (h i).and ih
  let inst := Fintype.ofFinite ι
  simpa using this Finset.univ

/-- Ambient-power labels. -/
abbrev cargo (r : B.Test ⥤ C) (A : C) (n : ℕ) : Presentation B where
  val X := Fin n → (r.obj X ⟶ A)
  map f s i := r.map f ≫ s i
  map_id _ := funext (fun _ => by simp)
  map_comp _ _ _ := funext (fun _ => by simp)
  rel _ := Eq
  equiv _ := eq_equivalence
  stable _ _ _ h := by cases h; rfl

variable {G : Type} [Group G] {F : Frame k G}
variable {e : Retag k l} {p : F.site.Sh ⥤ C}

/-- A leg realization in the common ambient category,
participating in a bridge over field relabeling e. -/
structure Lane (e : Retag k l) (S : Tower p) (sep : Bool) (r : B.Test ⥤ C) (A : C) where
  i : View e F.site B
  [dense : IsDenseView i]
  test (X) : r.obj (i.obj X) ≅ S.obj X
  natural {X Y} (f : X ⟶ Y) :
    r.map (i.map f) ≫ (test Y).hom = (test X).hom ≫ S.map f
  way : leg p sep ≅ A

namespace Lane

attribute [instance] dense

variable {S : Tower p} {sep : Bool} {r : B.Test ⥤ C} {A : C}
variable (b : Lane e S sep r A)
variable {X Y : F.site.Test} {n : ℕ}

def tag (s : Label (F.idx X)) : r.obj (b.i.obj X) ⟶ A :=
  (b.test X).hom ≫ S.legPt sep s.toOne ≫ b.way.hom

lemma tag_pull (s : Label (F.idx Y)) (f : X ⟶ Y) :
    b.tag ((F.subst f).pull s) = r.map (b.i.map f) ≫ b.tag s := by
  rw [tag,tag, ← Category.assoc (r.map _), b.natural,
    Category.assoc, ← Category.assoc (S.map _),S.leg_res]
  rfl

private lemma agree_iff (s t : F.idx X ⟶ free G n) :
    F.Agree sep X s t ↔ ∀ i, F.Agree sep X (s.label i).toOne (t.label i).toOne := by
  cases sep with
  | false =>
    simp only [F.agree_false]
    exact ⟨fun h => h ▸ fun _ => rfl,fun h => hom_ext (fun i =>
      congrArg (fun u : F.idx X ⟶ free G 1 => u.label 0) (h i))⟩
  | true => simp only [F.agree_true,Label.toOne_label,forall_const]

lemma tag_eq (s t : Label (F.idx X)) :
    b.tag s = b.tag t ↔
      Locally X (fun Z f => F.Agree sep Z ((F.subst f).pull s).toOne
                                       ((F.subst f).pull t).toOne) := by
  rw [tag,tag,cancel_epi,cancel_mono,Tower.legPt,Tower.legPt,S.into_bijective.1.eq_iff]
  exact (F.space sep _).η_eq_iff

lemma local_tag (v : r.obj (b.i.obj X) ⟶ A) :
    Locally X (fun _ f => ∃ s, b.tag s = r.map (b.i.map f) ≫ v) := by
  refine (S.leg_local sep ((b.test X).inv ≫ v ≫ b.way.inv)).mono ?_
  rintro Z f ⟨s,h⟩
  refine ⟨s.label 0,?_⟩
  rw [tag,show (s.label 0).toOne = s from hom_ext (by intro i; obtain rfl : i = 0 := Subsingleton.elim ..; rfl),
    h,Category.assoc, ← Category.assoc, ← b.natural]
  simp

abbrev codec (n) : LabelView b.i (F.space sep (free G n)) (cargo r A n) where
  atX x m := b.tag (x.down.label m)
  match' {X Y f} := by
    rintro ⟨s⟩ ⟨t⟩ h
    have ht := (agree_iff s (F.subst f ≫ t)).1 h
    refine funext (fun m => ?_)
    change b.tag (s.label m) = r.map _ ≫ b.tag (t.label m)
    rw [← b.tag_pull,b.tag_eq]
    exact Locally.all (fun _ p => F.agree_pull p (ht m))
  cover v := by
    refine (locally_pi (fun m => b.local_tag (v m))).mono ?_
    intro Z f hf
    choose s hs using hf
    exact ⟨.up (toFree s),funext hs⟩
  sep := by
    rintro X ⟨s⟩ ⟨t⟩ h
    exact (locally_pi (fun m => (b.tag_eq (s.label m) (t.label m)).1 (congrFun h m))).mono
      (fun _ _ hs => (agree_iff ..).2 hs)

abbrev load (n) : View e (F.stage sep (free G n)) (cargo r A n).site :=
  (b.codec n).view

end Lane

variable {r : B.Test ⥤ C} {A : C} {n : ℕ}

/-- Diagonal substitution on an ambient tuple test. -/
abbrev cargoDiag (m : Fin n → (A ⟶ A)) :
    DisplayMap (cargo r A 1).site (cargo r A n).site :=
  Presentation.Hom.siteMap
    { app := fun _ x i => x 0 ≫ m i
      resp := by
        intro _ _ f x y h
        change x = fun j => r.map f ≫ y j at h
        subst x
        exact funext (fun _ => Category.assoc ..) }

namespace Lane

variable {S : Tower p} {sep : Bool} (b : Lane e S sep r A)
variable (t : free G 1 ⟶ free G n) (m : Fin n → (A ⟶ A))
variable (h : ∀ i, action p sep (t.label i).z ≫ b.way.hom = b.way.hom ≫ m i)
include h

lemma tag_diag {X : F.site.Test} (s : F.idx X ⟶ free G 1) (i) :
    b.tag ((s ≫ t).label i) = b.tag (s.label 0) ≫ m i := by
  have e : ((s ≫ t).label i).toOne =
      (s.label 0).toOne ≫ shift _ (t.label i).z := by
    apply hom_ext
    intro j
    rw [comp_label,Label.toOne_label]
    simp [Subst.pull,show (t.label i).leg = 0 from Subsingleton.elim ..]
  rw [tag,tag,e, ← S.leg_shift]; simp only [Category.assoc,h]

lemma load_diag (X) :
    (b.load n).data ((F.sub sep t).obj X) =
      (cargoDiag m).data ((b.load 1).obj X) := by
  let s := F.label X
  exact congrArg (Presentation.Obj.mk _) (funext (b.tag_diag t m h s))

end Lane
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
