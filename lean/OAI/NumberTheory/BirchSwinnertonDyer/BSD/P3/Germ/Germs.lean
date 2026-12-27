module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Facts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Limits

/-!
# Analytic germ functor on a closed disk

We take the filtered colimit over enlarged disks of asymptotic jets:
an object at exponential precision (see `Precision`) modeled on
finite jet lists in normalized coordinates, of degree proportional
to the precision. Arrows (entire series) act by multiplication,
truncating in the relevant coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Vol Precision

variable {S : Probe} [S.Saturated]
  {P Q R : Idx} {B D E : Disk} {X Y : Entire (Ban ℂ S)}
  (i : Index)

/-- Asymptotic jet functor for a chart. -/
@[instance_reducible]
def asJet (P : Idx) : Entire (Ban ℂ S) ⥤ (i.site S).RAb where
  obj X := asObj i (fun N => JetObj (P.n N) X.base)
  map f := asMap i (good_jAt P f)
  map_id X := by
    rw [← asMap_id]
    exact asMap_congr (fun _ => jAt_id ..)
  map_comp f g := by
    rw [← asMap_comp]
    exact asMap_congr (fun _ => jAt_comp ..)

lemma asJet_obj (P : Idx) (X : Entire (Ban ℂ S)) :
    (asJet i P).obj X = asObj i (fun N => JetObj (P.n N) X.base) := rfl

lemma asJet_map (P : Idx) (f : X ⟶ Y) :
    (asJet i P).map f = asMap i (good_jAt P f) := rfl

instance (P : Idx) : (asJet (S := S) i P).Additive where
  map_add := by
    intro _ _ f g
    rw [asJet_map, asJet_map, asJet_map, ← asMap_add]
    exact asMap_congr (fun _ => jAt_add ..)

/-- Change of chart, under a quantitative condition on how the
second disk sits in the first. -/
def jumpJet (h : P.Over Q.disk) :
    asJet i P ⟶ asJet i Q (S := S) where
  app X := asMap i (good_jump h X.base)
  naturality X Y f := by
    rw [asJet_map, asJet_map, ← asMap_comp, ← asMap_comp]
    exact asMap_eq (tiny_jump_nat h f)

lemma jumpJet_app (h : P.Over Q.disk) (X : Entire (Ban ℂ S)) :
    (jumpJet i h).app X = asMap i (good_jump h X.base) := rfl

@[reassoc] lemma jumpJet_trans (h : P.Over Q.disk) (k : Q.Over R.disk) :
    jumpJet i h ≫ jumpJet i k = jumpJet (S := S) i (h.mono k.inside.le) := by
  ext X : 2
  rw [NatTrans.comp_app, jumpJet_app, jumpJet_app, jumpJet_app, ← asMap_comp]
  exact asMap_eq (tiny_jump_trans h k X.base)

@[instance_reducible]
def diagram : Entire (Ban ℂ S) ⥤ (Idx ⥤ (i.site S).RAb) :=
  (Idx.diagram (asJet i) (fun h => jumpJet i h.1)
    (fun h k => jumpJet_trans i h.1 k.1)).flip

lemma diagram_obj_obj (X : Entire (Ban ℂ S)) (P : Idx) :
    ((diagram i).obj X).obj P = (asJet i P).obj X := rfl

lemma diagram_obj_map (X : Entire (Ban ℂ S)) (h : P.Steps Q) :
    ((diagram i).obj X).map (homOfLE h.le) = (jumpJet i h.1).app X :=
  NatTrans.congr_app
    (Idx.diagram_map (asJet i) (fun h => jumpJet i h.1)
      (fun h k => jumpJet_trans i h.1 k.1) h) X

lemma diagram_map_app (f : X ⟶ Y) (P : Idx) :
    ((diagram i).map f).app P = (asJet i P).map f := rfl

instance : (diagram (S := S) i).Additive where
  map_add := by intro _ _ f g; ext P : 2; exact (asJet i P).map_add (f := f) (g := g)

/-- The functor of analytic germs over a closed disk. -/
@[instance_reducible]
def O (B : Disk) : Entire (Ban ℂ S) ⥤ (i.site S).RAb :=
  diagram i ⋙ Germs B

instance (B : Disk) : (O (S := S) i B).Additive := by
  unfold O
  infer_instance

lemma O_obj (B : Disk) (X : Entire (Ban ℂ S)) :
    (O i B).obj X = (Germs B).obj ((diagram i).obj X) := rfl

lemma O_map (B : Disk) (f : X ⟶ Y) :
    (O i B).map f = (Germs B).map ((diagram i).map f) := rfl

/-- Any jet in an enlarged chart gives a germ. -/
def ι (h : P.Over B) : asJet i P ⟶ O i B (S := S) where
  app X := Germs.ι h ((diagram i).obj X)
  naturality _ _ f := (Germs.ι_map h ((diagram i).map f)).symm

lemma ι_app (h : P.Over B) (X : Entire (Ban ℂ S)) :
    (ι i h).app X = Germs.ι h ((diagram i).obj X) := rfl

variable {i} in
lemma hom_ext {Z : (i.site S).RAb} {f g : (O i B).obj X ⟶ Z}
    (h : ∀ (P : Idx) (hp : P.Over B), (ι i hp).app X ≫ f = (ι i hp).app X ≫ g) :
    f = g :=
  Germs.hom_ext h

variable {i} in
lemma nat_ext {F : Entire (Ban ℂ S) ⥤ (i.site S).RAb} {f g : O i B ⟶ F}
    (h : ∀ (P : Idx) (hp : P.Over B), ι i hp ≫ f = ι i hp ≫ g) : f = g := by
  ext X : 2
  apply hom_ext
  exact fun P hp => NatTrans.congr_app (h P hp) X

private lemma jumpJet_ι_step (h : P.Steps Q) (k : Q.Over B) :
    jumpJet i h.1 ≫ ι i k = ι (S := S) i (h.1.mono k.inside.le) := by
  ext X : 2
  rw [NatTrans.comp_app, ← diagram_obj_map _ _ h]
  exact Germs.w _ (h.1.mono k.inside.le) k _

@[reassoc] lemma jumpJet_ι (h : P.Over Q.disk) (k : Q.Over B) :
    jumpJet i h ≫ ι i k = ι (S := S) i (h.mono k.inside.le) := by
  obtain ⟨s,-,-,hs⟩ := Charts.exists_cofinal B
  obtain ⟨n,hp,hq⟩ := ((hs P (h.mono k.inside.le)).and (hs Q k)).exists
  rw [← jumpJet_ι_step _ hq (s n).2, jumpJet_trans_assoc, jumpJet_ι_step _ hp]

/-- Restrict a germ to a smaller disk. -/
def res (h : B ≤ D) : O i D ⟶ O i B (S := S) :=
  Functor.whiskerLeft (diagram i) (Germs.res h)

@[reassoc] lemma ι_res (h : P.Over D) (k : B ≤ D) :
    ι i h ≫ res i k = ι (S := S) i (h.mono k) := by
  ext X : 2
  exact Germs.ι_res h k _

@[simp] lemma res_refl (B : Disk) : res i le_rfl = 𝟙 (O (S := S) i B) := by
  apply nat_ext
  simp [ι_res]

@[reassoc] lemma res_res (h : B ≤ D) (k : D ≤ E) :
    res i k ≫ res i h = res (S := S) i (h.trans k) := by
  apply nat_ext
  simp [ι_res_assoc, ι_res]

lemma extJet_compatible (P : Idx) (X : Entire (Ban ℂ S)) :
    ∀ (Q R : Idx) (hq : Q.Over P.disk) (hr : R.Over P.disk) (r : Q ⟶ R),
      ((diagram i).obj X).map r ≫ (jumpJet i hr).app X = (jumpJet i hq).app X := by
  intro Q R hq hr r
  rcases Idx.le_iff.mp r.le with rfl|s
  · rw [show r = 𝟙 Q from rfl]; simp
  · rw [show r = homOfLE s.le from rfl, diagram_obj_map _ _ s]
    exact NatTrans.congr_app (jumpJet_trans i s.1 hr) X

def extJet (P : Idx) (X : Entire (Ban ℂ S)) :
    (O i P.disk).obj X ⟶ (asJet i P).obj X :=
  Germs.desc (F := (diagram i).obj X)
    (fun _ h => (jumpJet i h).app X) (extJet_compatible i P X)

@[reassoc] lemma ι_extJet (h : P.Over Q.disk) (X : Entire (Ban ℂ S)) :
    (ι i h).app X ≫ extJet i Q X = (jumpJet i h).app X :=
  Germs.ι_desc (F := (diagram i).obj X) _ (extJet_compatible i Q X) h

/-- Extract from a germ a jet in a specified chart. -/
def extract (P : Idx) : O i P.disk ⟶ asJet i P (S := S) where
  app := extJet i P
  naturality X Y f := by
    apply hom_ext
    intro Q hq
    rw [← (ι i hq).naturality_assoc, ι_extJet, ι_extJet_assoc]
    exact (jumpJet i hq).naturality f

@[reassoc] lemma ι_extract (h : P.Over Q.disk) :
    ι i h ≫ extract i Q = jumpJet (S := S) i h := by
  ext X : 2
  exact ι_extJet ..

@[reassoc] lemma extract_ι (h : P.Over B) :
    extract i P ≫ ι i h = res (S := S) i h.inside.le := by
  apply nat_ext
  simp [ι_extract_assoc, jumpJet_ι, ι_res]

@[reassoc] lemma extract_jumpJet (h : P.Over Q.disk) :
    extract i P ≫ jumpJet (S := S) i h = res i h.inside.le ≫ extract i Q := by
  rw [← ι_extract, extract_ι_assoc]

/-! ## Including constants -/

lemma good_ι (P : Idx) (X : Ban ℂ S) :
    IsGood (fun N => Ban.ι (fun _ : Fin (P.n N) => X) 0) :=
  HasRate.of_bound 0 (by simp [Negl])

/-- Constant vectors as jets. -/
def constJet (P : Idx) (X : Entire (Ban ℂ S)) :
    (asFunctor i).obj X.base ⟶ (asJet i P).obj X :=
  asMap i (good_ι P X.base)

lemma constJet_def (P : Idx) (X : Entire (Ban ℂ S)) :
    constJet i P X = asMap i (good_ι P X.base) := rfl

@[reassoc] lemma constJet_nat (P : Idx) {U V : Ban ℂ S} {f : U ⟶ V} (hf : Tame f) :
    constJet i P (Entire.of U) ≫ (asJet i P).map (Entire.const hf) =
      (asFunctor i).map f ≫ constJet i P (Entire.of V) := by
  rw [constJet_def, asJet_map, ← asMap_comp, asFunctor_map, constJet_def, ← asMap_comp]
  apply asMap_congr
  intro
  rw [jAt_const, Ban.ι_mapPi]

@[reassoc] lemma constJet_jump (h : P.Over Q.disk) (X : Entire (Ban ℂ S)) :
    constJet i P X ≫ (jumpJet i h).app X = constJet i Q X := by
  rw [constJet_def, jumpJet_app, ← asMap_comp, constJet_def]
  exact asMap_congr (fun _ => ι_zero_jump ..)

/-- Constant vectors as germs. -/
def const (B : Disk) (X : Entire (Ban ℂ S)) :
    (asFunctor i).obj X.base ⟶ (O i B).obj X :=
  Germs.glue (F := (diagram i).obj X) B (fun P => constJet i P X)

@[reassoc] lemma constJet_ι (h : P.Over B) (X : Entire (Ban ℂ S)) :
    constJet i P X ≫ (ι i h).app X = const i B X := by
  symm
  apply Germs.glue_eq (F := (diagram i).obj X) h (fun P => constJet i P X)
  refine Idx.cases_hom (by simp) ?_
  intro Q R s
  rw [diagram_obj_map _ _ s]
  exact constJet_jump ..

@[reassoc] lemma const_nat (B : Disk) {U V : Ban ℂ S} {f : U ⟶ V} (hf : Tame f) :
    const i B (Entire.of U) ≫ (O i B).map (Entire.const hf) =
      (asFunctor i).map f ≫ const i B (Entire.of V) := by
  obtain ⟨P,h⟩ := Classical.arbitrary (Charts B)
  rw [← constJet_ι _ h, Category.assoc, ← NatTrans.naturality,
    constJet_nat_assoc, constJet_ι]

@[reassoc] lemma const_res (h : B ≤ D) (X : Entire (Ban ℂ S)) :
    const i D X ≫ (res i h).app X = const i B X := by
  obtain ⟨P,k⟩ := Classical.arbitrary (Charts D)
  rw [← constJet_ι _ k, Category.assoc, ← NatTrans.comp_app, ι_res, constJet_ι]

@[reassoc] lemma const_extract (P : Idx) (X : Entire (Ban ℂ S)) :
    const i P.disk X ≫ (extract i P).app X = constJet i P X := by
  obtain ⟨Q,h⟩ := Classical.arbitrary (Charts P.disk)
  rw [← constJet_ι _ h, Category.assoc, ← NatTrans.comp_app, ι_extract, constJet_jump]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
