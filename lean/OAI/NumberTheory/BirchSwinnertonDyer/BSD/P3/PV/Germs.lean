module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Column
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Residual

/-! # Germ functor on Arc morphisms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open Precision

variable {A B : ArcCat U S} {P Q R : Idx} {D : Disk}

/-- Jet action at common truncation order. -/
def aj (P : Idx) (hp : P.disk.set ⊆ U) (f : A ⟶ B) (N : ℕ) :
    JetObj (P.n N) A.base ⟶ JetObj (P.n N) B.base :=
  (Jensen.jet _).map ((expands _ hp).map f)

theorem aj_good (P : Idx) (hp : P.disk.set ⊆ U) (f : A ⟶ B) :
    IsGood (aj P hp f) := by
  exact Germ.Impl.arc_good hp f

theorem aj_tiny (h : P.Over Q.disk) (hp : P.disk.set ⊆ U)
    (hq : Q.disk.set ⊆ U) (f : A ⟶ B) :
    IsTiny (fun N =>
      (aj P hp f N ≫ jump P Q _ (Q.n N) _) -
      (jump P Q _ _ _ ≫ aj Q hq f N)) := by
  exact Germ.Impl.arc_tiny h hp hq f

variable (i : Index)

/-- Chart action on the precision jet object. -/
@[instance_reducible]
def chart (P : Idx) (hp : P.disk.set ⊆ U) :
    ArcCat U S ⥤ (i.site S).RAb where
  obj A := asObj i (fun N => JetObj (P.n N) A.base)
  map f := asMap i (aj_good P hp f)
  map_comp _ _ := by rw [← asMap_comp]; exact asMap_congr (fun _ => by simp [aj])
  map_id _ := by rw [← asMap_id]; exact asMap_congr (fun _ => by simp [aj]; rfl)

instance (P : Idx) (hp : P.disk.set ⊆ U) : (chart (S:=S) i P hp).Additive where
  map_add := by
    intro A B f g
    unfold chart
    dsimp
    rw [← asMap_add]
    exact asMap_congr (fun _ => by simp [aj])

lemma chart_map (hp : P.disk.set ⊆ U) (f : A ⟶ B) :
    (chart i P hp).map f = asMap i (aj_good P hp f) := rfl

@[reassoc]
lemma chart_jump (h : P.Over Q.disk) (hp : P.disk.set ⊆ U)
    (hq : Q.disk.set ⊆ U) (f : A ⟶ B) :
    (chart i P hp).map f ≫ (jumpJet i h).app (Entire.of B.base) =
      (jumpJet i h).app (Entire.of A.base) ≫ (chart i Q hq).map f := by
  erw [chart_map, chart_map, jumpJet_app, jumpJet_app, ← asMap_comp, ← asMap_comp]
  exact asMap_eq (aj_tiny h hp hq f)

lemma common (hD : D.set ⊆ U) (hp : P.Over D) (hq : Q.Over D) :
    ∃ R : Idx, R.Over D ∧ R.disk.set ⊆ U ∧ P.Steps R ∧ Q.Steps R := by
  obtain ⟨r,h,h'⟩ := enlarge_radius hD
  obtain ⟨s,c,lim,hs⟩ := Charts.exists_cofinal D
  obtain ⟨n,hn,a,b⟩ := ((lim.eventually (ge_mem_nhds h)).and ((hs P hp).and (hs Q hq))).exists
  exact ⟨_,(s n).2,(by rw [Disk.set, c]; exact (Metric.closedBall_subset_closedBall hn).trans h'),
    a,b⟩

omit [S.Saturated] in
lemma extension (hD : D.set ⊆ U) {F : Idx ⥤ (i.site S).RAb}
    {Z : (i.site S).RAb} (f : ∀ P : Idx, P.Over D → P.disk.set ⊆ U → (F.obj P ⟶ Z))
    (he : ∀ P Q a b c d (h : P.Steps Q),
      F.map (homOfLE h.le) ≫ f Q b d = f P a c) :
    ∃ g : (Germs D).obj F ⟶ Z, ∀ P a c, Germs.ι a F ≫ g = f P a c := by
  have prem (P : Idx) (a : P.Over D) :
      ∃ t, ∀ Q b d (h : P ⟶ Q), F.map h ≫ f Q b d = t := by
    obtain ⟨R,b,d,h,-⟩ := common hD a a
    refine ⟨F.map (homOfLE h.le) ≫ f R b d, fun Q b' d' h' => ?_⟩
    obtain ⟨T,c,e,k,l⟩ := common hD b' b
    rw [← he _ T b' c d' e k, ← he _ T b c d e l, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    congr 2
  choose t ht using prem
  refine ⟨Germs.desc (F := F) t ?_, ?_⟩
  · intro P Q a b h
    obtain ⟨R,c,d,k,-⟩ := common hD b b
    rw [← ht Q b R c d (homOfLE k.le), ← Functor.map_comp_assoc, ht P a]
  · intro P a c
    rw [Germs.ι_desc, ← ht P a P a c (𝟙 P), F.map_id, Category.id_comp]

abbrev glob (D : Disk) (A : ArcCat U S) := (O i D).obj (Entire.of A.base)

/-- Jet chart gives a germ. -/
def leg (a : P.Over D) (c : P.disk.set ⊆ U) (A : ArcCat U S) :
    (chart i P c).obj A ⟶ glob i D A := (ι i a).app (Entire.of A.base)

lemma glob_ext (hD : D.set ⊆ U) {Z} {f g : glob i D A ⟶ Z}
    (h : ∀ P (a : Idx.Over P D) c, leg i a c A ≫ f = leg i a c A ≫ g) :
    f = g := by
  apply hom_ext
  intro P a
  obtain ⟨Q,b,c,k,-⟩ := common hD a a
  rw [← jumpJet_ι _ k.1 b, NatTrans.comp_app, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (h Q b c)

lemma glob_exists (hD : D.set ⊆ U) (f : A ⟶ B) :
    ∃ g : glob i D A ⟶ glob i D B, ∀ P (a : Idx.Over P D) c,
      leg i a c A ≫ g = (chart i P c).map f ≫ leg i a c B := by
  refine extension i hD (F := (diagram i).obj (Entire.of A.base))
    (Z := glob i D B) (fun P a c => (chart i P c).map f ≫ leg i a c B) ?_
  intro P Q a b c d h
  unfold leg
  erw [diagram_obj_map _ _ h, ← chart_jump_assoc _ h.1 c d,
    ← NatTrans.comp_app, jumpJet_ι]

def globMap (hD : D.set ⊆ U) (f : A ⟶ B) :=
  (glob_exists i hD f).choose

@[reassoc] lemma leg_globMap (hD : D.set ⊆ U) (a : P.Over D)
    (c : P.disk.set ⊆ U) (f : A ⟶ B) :
    leg i a c A ≫ globMap i hD f = (chart i P c).map f ≫ leg i a c B :=
  (glob_exists i hD f).choose_spec P a c

/-- Germs over a disk in the open set. -/
@[instance_reducible]
def sheaf (D : Disk) (hD : D.set ⊆ U) :
    ArcCat U S ⥤ (i.site S).RAb where
  obj := glob i D
  map := globMap i hD
  map_id _ := glob_ext i hD (by intros; simp [leg_globMap])
  map_comp _ _ := glob_ext i hD (by intros; simp [leg_globMap, leg_globMap_assoc])

instance (hD : D.set ⊆ U) : (sheaf (S:=S) i D hD).Additive where
  map_add := by
    intro A B f g
    change globMap i hD _ = globMap i hD f + globMap i hD g
    exact glob_ext i hD (by intros; simp [leg_globMap, Preadditive.comp_add,
      Preadditive.add_comp])

lemma sheaf_obj (hD : D.set ⊆ U) (A : ArcCat U S) :
    (sheaf i D hD).obj A = (O i D).obj (Entire.of A.base) := rfl

@[reassoc] lemma ι_sheaf (hD : D.set ⊆ U) (a : P.Over D)
    (c : P.disk.set ⊆ U) (f : A ⟶ B) :
    (ι i a).app (Entire.of A.base) ≫ (sheaf i D hD).map f =
      (chart i P c).map f ≫ (ι i a).app (Entire.of B.base) :=
  leg_globMap i hD a c f

lemma chart_ofEntire (c : P.disk.set ⊆ U) {X Y : Entire (Ban ℂ S)} (f : X ⟶ Y) :
    (chart i P c).map ((ofEntire U).map f) = (asJet i P).map f := by
  exact asMap_congr (hf := aj_good P c ((ofEntire U).map f)) (hf' := good_jAt P f)
    (fun _ => by rw [aj, expands_ofEntire]; rfl)

lemma sheaf_ofEntire (hD : D.set ⊆ U) {X Y : Entire (Ban ℂ S)} (f : X ⟶ Y) :
    (sheaf i D hD).map ((ofEntire U).map f) = (O i D).map f := by
  refine glob_ext (A := (ofEntire U).obj X) i hD ?_
  intro P a c
  unfold leg
  erw [ι_sheaf _ _ _ c, chart_ofEntire]
  exact (ι i a).naturality f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
