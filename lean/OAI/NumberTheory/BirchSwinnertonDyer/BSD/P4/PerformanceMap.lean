module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Performance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient

/-!
# Coefficient maps of arithmetic Frames

Maps on *all* quiver arrows. The uniform price schedule is important.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Wide
open _root_.CategoryTheory CategoryTheory
variable {C : Type*} [Category* C] [Preadditive C] {V : Type}
    {W X Y Z : Wide V C} {f : W ⟶ X} {g : X ⟶ Z} {f' : W ⟶ Y} {g' : Y ⟶ Z}

lemma onE_square [Nonempty V] (h : f ≫ g = f' ≫ g')
    {a b c d} {ha : W.High a} {hb : X.High b} {hc : Y.High c} {hd : Z.High d}
    {i : f.Allows a b} {j : g.Allows b d} {i' : f'.Allows a c} {j' : g'.Allows c d} :
    f.onE ha hb i ≫ g.onE hb hd j = f'.onE ha hc i' ≫ g'.onE hc hd j' := by
  rw [Hom.onE_onE,Hom.onE_onE,Hom.congr_onE h]

lemma localMap_square (h : f ≫ g = f' ≫ g') {v : V} {a b c d A B C₁ D}
    {i : (f.localMap v).Allows a b} {I : (f.localMap v).Allows A B}
    {j : (g.localMap v).Allows b d} {J : (g.localMap v).Allows B D}
    {i' : (f'.localMap v).Allows a c} {I' : (f'.localMap v).Allows A C₁}
    {j' : (g'.localMap v).Allows c d} {J' : (g'.localMap v).Allows C₁ D} :
    (f.localMap v).app i I ≫ (g.localMap v).app j J =
    (f'.localMap v).app i' I' ≫ (g'.localMap v).app j' J' := by
  rw [Band.Hom.app_app,Band.Hom.app_app]
  exact Band.Hom.congr_app (congrArg (fun m => m.localMap v) h) _ _

end BSD.P4.Wide

namespace BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits P3.Stars Wide

variable {C : Context} (D : Backdrop C) {Y Z W : Primary} {p : Site}


section Scene
variable {s t : Scene} {c d : ℝ}

/-- Integral coefficient map (physical interpretation). -/
abbrev wArrow (j : Y ⟶ Z) (s c) : D.w Y s c ⟶ D.w Z s c :=
  Ribbon.arrow C _ _ j.hom.matrix

lemma wArrow_fits (j : Y ⟶ Z) (hs : Here C s.face) (c) :
    (D.wArrow j s c).Fits 1 :=
  Ribbon.primary_arrow_fits (D.ribbon_valid (s:=D.star s) hs) j.hom _

lemma wArrow_has (j : Y ⟶ Z) (hs : Here C s.face) (c) :
    Ribbon.Has C (D.play Y s c) (D.play Z s c) j.hom.matrix :=
  Ribbon.primary_has (D.ribbon_valid (s:=D.star s) hs) j.hom _

lemma shift_wArrow (st : s ≤ t) (can : s.CanSwitch t c d) (ht : Here C t.face)
    (j : Y ⟶ Z) :
    D.shift Y s t c d ≫ D.wArrow j t d = D.wArrow j s c ≫ D.shift Z s t c d :=
  (D.shiftLink Y st can ht).naturality (D.shiftLink Z st can ht)
    (D.wArrow_has j (fun _ h => ht (st.1 h)) _) (D.wArrow_has j ht _) HEq.rfl

lemma wArrow_id (hs : Here C s.face) (c) :
    D.wArrow (𝟙 Y) s c = 𝟙 _ :=
  Ribbon.Has.arrow_id (D.play_valid Y hs _)

lemma wArrow_comp (j : Y ⟶ Z) (g : Z ⟶ W) (hs : Here C s.face) (c) :
    D.wArrow j s c ≫ D.wArrow g s c = D.wArrow (j ≫ g) s c :=
  (D.wArrow_has j hs _).comp (D.wArrow_has g hs _)

lemma wArrow_add (j g : Y ⟶ Z) (hs : Here C s.face) (c) :
    D.wArrow (j + g) s c = D.wArrow j s c + D.wArrow g s c :=
  (D.wArrow_has j hs _).arrow_add (D.wArrow_has g hs _)
end Scene

variable {s t : p.cfg.Plays} {a b : PVec p.cfg} {c d : ℝ} {v : p.cfg.V}
  {k l k' l' : ℝ}

abbrev bArrow (j : Y ⟶ Z) (hs : Here C s.val.face) (c v k l) :
    D.bZ Y s c v k l ⟶ D.bZ Z s c v k l :=
  ((D.wArrow j s c).localMap v.val).app ((D.wArrow_fits j hs c _).refl _)
    ((D.wArrow_fits j hs c _).refl _)

variable (y : p.Admits Y) (z : p.Admits Z) (w : p.Admits W)

abbrev eArrow (j : Y ⟶ Z) (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    D.eZ Y s c a ⟶ D.eZ Z s c a :=
  (D.wArrow j s c).onE (D.wideHigh y ha) (D.wideHigh z ha)
    ((D.wArrow_fits j hs c).refl _)

@[reassoc]
theorem eMap_eArrow (j : Y ⟶ Z) (q : (D.rate p).Trip s t c a d b)
    (hs : Here C s.val.face) (ht : Here C t.val.face) :
    D.eMap y q ht ≫ D.eArrow y z j ht q.dst =
    D.eArrow y z j hs q.src ≫ D.eMap z q ht := by
  unfold eMap eArrow
  exact onE_square (D.shift_wArrow q.le q.cut ht j)

@[reassoc]
theorem bMap_bArrow (j : Y ⟶ Z) (q : (D.rate p).Cost s t v k l k' l')
    (hs : Here C s.val.face) (ht : Here C t.val.face)
    (can : s.val.CanSwitch t.val c d) :
    D.bMap y q ht can ≫ D.bArrow j ht d v k' l' =
    D.bArrow j hs c v k l ≫ D.bMap z q ht can := by
  unfold bMap bArrow
  exact localMap_square (D.shift_wArrow q.le can ht j)

@[reassoc]
theorem ebMap_bArrow (j : Y ⟶ Z) (hs : Here C s.val.face) (ha : (D.rate p).High s c a)
    (h : k ≤ -a v) (l) :
    D.ebMap y ha h l ≫ D.bArrow j hs c v k l =
    D.eArrow y z j hs ha ≫ D.ebMap z ha h l :=
  (D.wArrow j s c).read_app' _ _ _ _ _ _ _ _

@[reassoc]
theorem tune_bArrow (j : Y ⟶ Z) (hs : Here C s.val.face) (v k l)
    (le : c ≤ d) :
    D.tune y hs v k l le ≫ (payQ C).map (D.bArrow j hs d v k l) =
    (payQ C).map (D.bArrow j hs c v k l) ≫ D.tune z hs v k l le := by
  rw [tune,tune,← Functor.map_comp,← Functor.map_comp,bMap_bArrow D y z j _ hs]

@[reassoc]
theorem tuneOut_bArrow (j : Y ⟶ Z) (hs : Here C s.val.face) (v k l c) :
    D.tuneOut y hs v k l c ≫ (payQ C).map (D.bArrow j hs 0 v k l) =
    (payQ C).map (D.bArrow j hs c v k l) ≫ D.tuneOut z hs v k l c := by
  rw [← cancel_mono (D.tune z hs v k l (le_max_right c _)),
    Category.assoc,Category.assoc,← tune_bArrow D y,← Category.assoc,
    D.tuneOut_tune y _ _ _ _ _ (le_max_left ..),D.tuneOut_tune z _ _ _ _ _ (le_max_left ..),
    tune_bArrow D y z]

open Classical

def stageMap (j : Y ⟶ Z) :
    ∀ i : Frame p.cfg, (D.perform y).obj i ⟶ (D.perform z).obj i
  | .eye i => D.send j (D.item i)
  | .high s c a =>
    if h : Here C s.val.face ∧ (D.rate p).High s c a then
      (D.hatch y h.1 h.2).inv ≫ (payQ C).map (D.eArrow y z j h.1 h.2) ≫
        (D.hatch z h.1 h.2).hom
    else 0
  | .band s v k l =>
    if h : Here C s.val.face then
      (gate h _).inv ≫ (payQ C).map (D.bArrow j h 0 v k l) ≫ (gate h _).hom
    else 0

@[reassoc] private theorem hatch_stageMap (j : Y ⟶ Z) (hs : Here C s.val.face)
    (ha : (D.rate p).High s c a) :
    (D.hatch y hs ha).hom ≫ D.stageMap y z j (.high s c a) =
      (payQ C).map (D.eArrow y z j hs ha) ≫ (D.hatch z hs ha).hom := by
  rw [stageMap, dite_eq_left (And.intro hs ha), Iso.hom_inv_id_assoc]

@[reassoc] private theorem porch_stageMap (j : Y ⟶ Z) (hs : Here C s.val.face)
    (c v k l) :
    (D.porch y hs c v k l).hom ≫ D.stageMap y z j (.band s v k l) =
      (payQ C).map (D.bArrow j hs c v k l) ≫ (D.porch z hs c v k l).hom := by
  rw [stageMap,dite_eq_left hs]
  unfold porch enterB
  erw [Iso.trans_hom, Category.assoc,Iso.hom_inv_id_assoc,asIso_hom,tuneOut_bArrow_assoc D y z]
  rfl

@[reassoc] private theorem carry_stageMap (j : Y ⟶ Z) (st : s ≤ t) (c a d b) :
    (D.perform y).carry st c a d b ≫ D.stageMap y z j (.high t d b) =
    D.stageMap y z j (.high s c a) ≫ (D.perform z).carry st c a d b := by
  by_cases q : (D.rate p).Trip s t c a d b
  · by_cases ht : Here C t.val.face
    · have hs : Here C s.val.face := fun _ h => ht (st.1 h)
      rw [← cancel_epi (D.hatch y hs q.src).hom,
        carry_perform_assoc D y q hs ht,hatch_stageMap,hatch_stageMap_assoc,
        carry_perform D z q hs ht,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        eMap_eArrow D y z j _ hs]
    exact (D.perform_high_zero z fun h => ht h.1).eq_of_tgt ..
  · rw [carry_zero D y _ q, carry_zero D z _ q, zero_comp, comp_zero]

@[reassoc] private theorem scroll_stageMap (j : Y ⟶ Z) (st : s ≤ t) (v k l k' l') :
    (D.perform y).scroll st v k l k' l' ≫ D.stageMap y z j (.band t v k' l') =
    D.stageMap y z j (.band s v k l) ≫ (D.perform z).scroll st v k l k' l' := by
  by_cases q : (D.rate p).Cost s t v k l k' l'
  · by_cases ht : Here C t.val.face
    · have hs : Here C s.val.face := fun _ h => ht (st.1 h)
      obtain ⟨d,can⟩ := (eventually_switch s t 0).exists

      rw [← cancel_epi (D.porch y hs 0 v k l).hom,
        scroll_perform_assoc D y q hs ht can,porch_stageMap,porch_stageMap_assoc,
        scroll_perform D z q hs ht can,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        bMap_bArrow D y z j _ hs]
    exact (D.perform_band_zero z ht ..).eq_of_tgt ..
  · rw [scroll_zero D y _ q, scroll_zero D z _ q, zero_comp, comp_zero]

@[reassoc] private theorem expand_stageMap (j : Y ⟶ Z) (h : k ≤ -a v) (l) :
    (D.perform y).expand s c a v k l h ≫ D.stageMap y z j (.band s v k l) =
    D.stageMap y z j (.high s c a) ≫ (D.perform z).expand s c a v k l h := by
  by_cases g : Here C s.val.face ∧ (D.rate p).High s c a
  · rw [← cancel_epi (D.hatch y g.1 g.2).hom,
      expand_perform_assoc,porch_stageMap,hatch_stageMap_assoc,
      expand_perform,← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ebMap_bArrow D y z]
  · exact (D.perform_high_zero y g).eq_of_src ..

@[reassoc] private theorem see_stageMap (j : Y ⟶ Z) (s c a I) :
    (D.perform y).see s c a I ≫ D.stageMap y z j (.eye (.step s I)) =
    D.stageMap y z j (.high s c a) ≫ (D.perform z).see s c a I := by
  by_cases g : Here C s.val.face ∧ (D.rate p).High s c a
  · rw [← cancel_epi (D.hatch y g.1 g.2).hom,see_perform_assoc,hatch_stageMap_assoc,see_perform]
    exact D.see_send j _ _ _ _ _ _
  · exact (D.perform_high_zero y g).eq_of_src ..

/-- Natural map on admitted coefficient changes. -/
@[instance_reducible]
def performMap (j : Y ⟶ Z) : D.perform y ⟶ D.perform z where
  app := D.stageMap y z j
  naturality e := by
    cases e with
    | eyeEdge f => exact (D.send_go j (D.contactY y f) (D.contactY z f)).symm
    | carry st => exact D.carry_stageMap y z j st ..
    | scroll st => exact D.scroll_stageMap y z j st ..
    | expand => exact D.expand_stageMap y z j ..
    | see => exact D.see_stageMap y z j ..

lemma performMap_eye (j : Y ⟶ Z) (i) :
    (D.performMap y z j).app (.eye i) = D.send j (D.item i) := rfl

@[reassoc] theorem hatch_performMap (j : Y ⟶ Z) (hs : Here C s.val.face)
    (ha : (D.rate p).High s c a) :
    (D.hatch y hs ha).hom ≫ (D.performMap y z j).app (.high s c a) =
      (payQ C).map (D.eArrow y z j hs ha) ≫ (D.hatch z hs ha).hom :=
  D.hatch_stageMap y z j hs ha

@[reassoc] theorem porch_performMap (j : Y ⟶ Z) (hs : Here C s.val.face)
    (c v k l) :
    (D.porch y hs c v k l).hom ≫ (D.performMap y z j).app (.band s v k l) =
      (payQ C).map (D.bArrow j hs c v k l) ≫ (D.porch z hs c v k l).hom :=
  D.porch_stageMap y z j hs c v k l

lemma eArrow_id (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    D.eArrow y y (𝟙 Y) hs ha = 𝟙 _ := by
  unfold eArrow
  rw [Hom.congr_onE (D.wArrow_id hs _), Hom.onE_id_self]

lemma bArrow_id (hs : Here C s.val.face) (c v k l) :
    D.bArrow (𝟙 Y) hs c v k l = 𝟙 _ := by
  unfold bArrow
  have h : (D.wArrow (𝟙 Y) s c).localMap v.val = 𝟙 _ :=
    by rw [D.wArrow_id hs]; rfl
  rw [Band.Hom.congr_app h, Band.Hom.app_id_self]

@[reassoc] lemma eArrow_comp (j : Y ⟶ Z) (g : Z ⟶ W)
    (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    D.eArrow y z j hs ha ≫ D.eArrow z w g hs ha = D.eArrow y w (j ≫ g) hs ha := by
  unfold eArrow
  rw [Hom.onE_onE, Hom.congr_onE (D.wArrow_comp j g hs _)]

@[reassoc] lemma bArrow_comp (j : Y ⟶ Z) (g : Z ⟶ W)
    (hs : Here C s.val.face) (c v k l) :
    D.bArrow j hs c v k l ≫ D.bArrow g hs c v k l = D.bArrow (j ≫ g) hs c v k l := by
  unfold bArrow
  rw [Band.Hom.app_app]
  exact Band.Hom.congr_app (congrArg (fun m => m.localMap v.val) (D.wArrow_comp j g hs _)) _ _

lemma eArrow_add (j g : Y ⟶ Z)
    (hs : Here C s.val.face) (ha : (D.rate p).High s c a) :
    D.eArrow y z (j + g) hs ha = D.eArrow y z j hs ha + D.eArrow y z g hs ha := by
  unfold eArrow
  rw [Hom.congr_onE (D.wArrow_add j g hs _)]
  exact Hom.onE_add _ _ ((D.wArrow_fits j hs _).refl _) ((D.wArrow_fits g hs _).refl _)

lemma bArrow_add (j g : Y ⟶ Z)
    (hs : Here C s.val.face) (c v k l) :
    D.bArrow (j + g) hs c v k l = D.bArrow j hs c v k l + D.bArrow g hs c v k l := by
  unfold bArrow
  have h : (D.wArrow (j + g) s c).localMap v.val =
      (D.wArrow j s c).localMap v.val + (D.wArrow g s c).localMap v.val := by
    rw [D.wArrow_add j g hs]; rfl
  rw [Band.Hom.congr_app h]
  exact Band.Hom.app_add ((D.wArrow_fits j hs c _).refl _) ((D.wArrow_fits j hs c _).refl _)
    ((D.wArrow_fits g hs c _).refl _) ((D.wArrow_fits g hs c _).refl _)

theorem performMap_id : D.performMap y y (𝟙 Y) = 𝟙 _ := by
  refine View.hom_ext fun i => ?_
  rw [View.id_app]
  cases i with
  | eye i => exact D.send_id Y _
  | high s c a =>
    by_cases g : Here C s.val.face ∧ (D.rate p).High s c a
    · rw [← cancel_epi (D.hatch y g.1 g.2).hom, hatch_performMap, eArrow_id,
        (payQ C).map_id, Category.id_comp, Category.comp_id]
    · exact (D.perform_high_zero y g).eq_of_src ..
  | band s v k l =>
    by_cases g : Here C s.val.face
    · rw [← cancel_epi (D.porch y g 0 v k l).hom, porch_performMap, bArrow_id,
        (payQ C).map_id, Category.id_comp, Category.comp_id]
    · exact (D.perform_band_zero y g ..).eq_of_src ..

@[reassoc] theorem performMap_comp (j : Y ⟶ Z) (f : Z ⟶ W) :
    D.performMap y z j ≫ D.performMap z w f = D.performMap y w (j ≫ f) := by
  refine View.hom_ext fun i => ?_
  rw [View.comp_app]
  cases i with
  | eye i => exact D.send_send j f _
  | high s c a =>
    by_cases g : Here C s.val.face ∧ (D.rate p).High s c a
    · rw [← cancel_epi (D.hatch y g.1 g.2).hom, hatch_performMap_assoc, hatch_performMap,
        hatch_performMap, ← Functor.map_comp_assoc,eArrow_comp]
    · exact (D.perform_high_zero y g).eq_of_src ..
  | band s v k l =>
    by_cases g : Here C s.val.face
    · rw [← cancel_epi (D.porch y g 0 v k l).hom, porch_performMap_assoc, porch_performMap,
        porch_performMap, ← Functor.map_comp_assoc,bArrow_comp]
    · exact (D.perform_band_zero y g ..).eq_of_src ..

theorem performMap_add (j f : Y ⟶ Z) (i) :
    (D.performMap y z (j + f)).app i =
    (D.performMap y z j).app i + (D.performMap y z f).app i := by
  cases i with
  | eye i => exact D.send_add j f (D.item i)
  | high s c a =>
    by_cases g : Here C s.val.face ∧ (D.rate p).High s c a
    · rw [← cancel_epi (D.hatch y g.1 g.2).hom, Preadditive.comp_add,
        hatch_performMap,hatch_performMap,hatch_performMap,eArrow_add,
        Functor.map_add,Preadditive.add_comp]
    · exact (D.perform_high_zero y g).eq_of_src ..
  | band s v k l =>
    by_cases g : Here C s.val.face
    · rw [← cancel_epi (D.porch y g 0 v k l).hom, Preadditive.comp_add,
        porch_performMap,porch_performMap,porch_performMap,bArrow_add,
        Functor.map_add,Preadditive.add_comp]
    · exact (D.perform_band_zero y g ..).eq_of_src ..

theorem performMap_zero (i) : (D.performMap y z 0).app i = 0 := by
  apply add_left_cancel (a := (D.performMap y z 0).app i)
  rw [← D.performMap_add, add_zero, add_zero]

theorem perform_unit_eye (u : p.Admits Primary.unit) (i) :
    IsZero ((D.perform u).sight.obj i) := D.K_unit _

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
