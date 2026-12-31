module

public import OAI.NumberTheory.Langlands.Cuts.TExact
public import OAI.NumberTheory.Langlands.Cuts.Coh
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Naturality of cohomology

For a `TExact` functor `F`, `t.atH X` is the ambient canonical iso,
from F applied to H, to H applied to F. It is natural also in F
(`atH_trans`). `coh` is the AI form.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts.TExact

open CategoryTheory

variable {C D : TriCat.{0}} {P : Cuts C} {Q : Cuts D} {p q : ℝ}
  {F G : C ⥤ D} (t : TExact P p Q q F)
  (s : TExact P p Q q G) {X Y : C}

include t

private lemma hasUp (X : C) : ∃ i : F.obj (P.upper p X) ≅ Q.upper q (F.obj X),
    i.hom ≫ Q.inc q _ = F.map (P.inc p X) := by
  have e := t.exact (P.cut_tri p X)
  have l := t.low (P.lower_low p X)
  have h := t.high (P.upper_high p X)
  obtain ⟨u,hu⟩ := Q.lift (Q.cut_tri q _) (Q.lower_low q _) h (F.map (P.inc p X))
  obtain ⟨v,hv⟩ := Q.lift e l (Q.upper_high q _) (Q.inc q _)
  exact ⟨⟨u,v,Q.lift_ext e (Q.low_mono l (by linarith)) h
    (by rw [Category.assoc,hv,hu,Category.id_comp]),
    Q.inc_ext q (Q.upper_high q _) (by rw [Category.assoc,hu,hv,Category.id_comp])⟩,hu⟩

def atUp (X : C) := (hasUp t X).choose

lemma atUp_inc (X : C) : (t.atUp X).hom ≫ Q.inc q _ = F.map (P.inc p X) :=
  (hasUp t X).choose_spec

lemma proj_ext {Z} (l : Q.Low (q+1) Z)
    {u v : F.obj (P.H p X).1 ⟶ Z}
    (e : F.map (P.Hproj p X) ≫ u = F.map (P.Hproj p X) ≫ v) : u = v :=
  Q.desc_ext (t.exact (P.cut_tri (p+1) (P.upper p X)))
    (t.high1 (P.upper_high (p+1) _)) (Q.low_mono l (by linarith)) e

private lemma hasH (X : C) : ∃ i : F.obj (P.H p X).1 ≅ (Q.H q (F.obj X)).1,
    F.map (P.Hproj p X) ≫ i.hom = (t.atUp X).hom ≫ Q.Hproj q _ := by
  have l := (Q.H q (F.obj X)).2.2
  have k := t.low1 (P.H p X).2.2
  obtain ⟨u, hu⟩ := Q.desc (t.exact (P.cut_tri (p+1) (P.upper p X)))
    (t.high1 (P.upper_high _ _)) l ((t.atUp X).hom ≫ Q.Hproj q _)
  change F.map (P.Hproj p X) ≫ u = _ at hu
  obtain ⟨v,hv⟩ := Q.desc (Q.cut_tri (q+1) _) (Q.upper_high _ _) k
    ((t.atUp X).inv ≫ F.map (P.Hproj p X))
  change Q.Hproj q _ ≫ v = _ at hv
  exact ⟨⟨u,v,t.proj_ext k (by erw [← Category.assoc,hu,Category.assoc,hv,
    Iso.hom_inv_id_assoc,Category.comp_id]), Q.Hproj_ext q l
    (by erw [← Category.assoc,hv,Category.assoc,hu,Iso.inv_hom_id_assoc,Category.comp_id])⟩,hu⟩

def atH (X : C) := (hasH t X).choose

lemma proj_atH (X : C) :
    F.map (P.Hproj p X) ≫ (t.atH X).hom = (t.atUp X).hom ≫ Q.Hproj q _ :=
  (hasH t X).choose_spec

lemma through (u : F.obj X ⟶ G.obj Y) (a : F.obj (P.upper p X) ⟶ G.obj (P.upper p Y))
    (b : F.obj (P.H p X).1 ⟶ G.obj (P.H p Y).1)
    (inc : F.map (P.inc p X) ≫ u = a ≫ G.map (P.inc p Y))
    (proj : F.map (P.Hproj p X) ≫ b = a ≫ G.map (P.Hproj p Y)) :
    b ≫ (s.atH Y).hom = (t.atH X).hom ≫ (Q.Hmap q u).unheart := by
  have e : a ≫ (s.atUp Y).hom = (t.atUp X).hom ≫ Q.upperMap q u := by
    apply Q.inc_ext q (t.high (P.upper_high p X))
    rw [Category.assoc, atUp_inc, Category.assoc, Q.upperMap_inc, ← Category.assoc,
        atUp_inc, inc]
  apply t.proj_ext (Q.H q (G.obj Y)).2.2
  rw [← Category.assoc, proj, Category.assoc, proj_atH,
      ← Category.assoc, e, Category.assoc, ← Q.Hproj_nat,
      ← Category.assoc (F.map _), proj_atH, Category.assoc]

lemma atH_trans (f : F ⟶ G) (X : C) :
    f.app (P.H p X).1 ≫ (s.atH X).hom =
      (t.atH X).hom ≫ (Q.Hmap q (f.app X)).unheart :=
  t.through s _ _ _ (f.naturality _) (f.naturality _)

lemma atH_nat (u : X ⟶ Y) :
    F.map (P.Hmap p u).unheart ≫ (t.atH Y).hom =
      (t.atH X).hom ≫ (Q.Hmap q (F.map u)).unheart :=
  t.through t _ (F.map (P.upperMap p u)) _
    (by rw [← F.map_comp, ← F.map_comp, P.upperMap_inc])
    (by rw [← F.map_comp, ← F.map_comp, P.Hproj_nat])

@[expose] def coh [F.Additive] :
    AI ((P.coh p).seq t.heart) ((TriCat.af F).seq (Q.coh q)) where
  app X := .heart (t.atH (C.unpack X))
  natural u := t.atH_nat u.untri

/-- The comparison on a heart object. -/
lemma atH_Hiso (X : P.heart p) :
    F.map (P.Hiso p X).hom.unheart ≫ (t.atH X.1).hom =
      (Q.Hiso q ⟨_, t.band X.2⟩).hom.unheart := by
  have := P.inc_iso p X.2.1
  rw [← cancel_epi (F.map (P.inc p X.1)), ← Category.assoc, ← F.map_comp,
      P.inc_Hiso, proj_atH, ← t.atUp_inc, Category.assoc]
  exact congrArg ((t.atUp X.1).hom ≫ ·) (Q.inc_Hiso q ⟨_, t.band X.2⟩).symm

end OAI.NumberTheory.Langlands.Cuts.TExact
