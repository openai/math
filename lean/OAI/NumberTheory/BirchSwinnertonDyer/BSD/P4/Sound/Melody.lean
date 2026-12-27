module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Hom.AtlanticMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Atlantic specialization

Apply the acoustic model realization results of `Music` to Atlantic
arrows. Transport the local arrows to the intrinsic Laurent objects;
the finite ones have the prescribed Band action. The preservation of Γ
makes these compatible with expansions, so the meromorphic objects are
functorial too.

Also identify Γ with the window in a larger meromorphic object, via
common factorization of expansions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.Depth BSD.SharedCat
namespace BSD.P4.Sound
open scoped ERankMetric
open Wide

variable {C : Type*} [Category* C] [Abelian C]
  [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]
  {V : Type} {s : Finset V} {a : Pole V}

open Subobject in
private lemma song_exists {X : Wide V C} {c : X.Coords} (M : Laurent.Model c s a)
    {S : Set V} (hs : (s : Set V) ⊆ S) (ha : Supported S a) :
    ∃ f : tape M.Γ ⟶ X.M S, ∀ v, f ≫ X.loc S v = song M v := by
  obtain ⟨w,_⟩ := M.nonempty
  obtain ⟨f,hw⟩ : ∃ f, f ≫ X.loc S w = song M w := by
    change (MonoOver.mk (X.loc S w)).Factors (song M w)
    rw [← mk_factors_iff, ← image_le_iff, song_window M w hs ha, ← imageSubobject_mono]
    exact (push_mono _ le_top).trans (push_top _).le
  refine ⟨f, fun v => embed_ext M fun {b} hb p => ?_⟩
  have g : Allowed S b := fun z hz =>
    le_trans (p (show z ∉ s from fun h => hz (hs h))) (ha z hz).le
  have u : beat (M.embed hb p) ≫ f = X.ofE S hb g := by
    rw [← cancel_mono (X.loc S w), Category.assoc, hw, embed_song, loc, ofE_arrow_assoc]
  rw [← Category.assoc, u, embed_song, loc, ofE_arrow_assoc]

namespace Acoustic

open Depth.RankCat

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D]
  {F F' : D ⥤ C} [F.Additive] [F'.Additive]
  {T : TameSys D} [T.Law] [T.RankComplete]
  {E E' : RCat T .L ⥤ C} (A : Acoustic F E) (A' : Acoustic F' E')

variable {o : V} {h : V → ℝ} {P : Pack D} [T.Packs P]
  (X Y Z : Atlantic o h T P)
  (xf : X.wide.CanPush F) (yf : Y.wide.CanPush F) (zf : Z.wide.CanPush F)
  (v : V)

abbrev tune : E.obj (X.LA v) ≅ ((X.wide.push F xf).band v).L :=
  A.lead (X.coords.band v) _ (xf.band v)

variable {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z)

def melody :
    ((X.wide.push F xf).band v).L ⟶ ((Y.wide.push F yf).band v).L :=
  (A.tune X xf v).inv ≫ E.map (f.localMap v) ≫ (A.tune Y yf v).hom

@[reassoc] lemma tune_melody :
    (A.tune X xf v).hom ≫ A.melody xf yf v f =
      E.map (f.localMap v) ≫ (A.tune Y yf v).hom := by
  rw [melody, Iso.hom_inv_id_assoc]

lemma melody_id : A.melody xf xf v (𝟙 X) = 𝟙 _ := by
  rw [melody, Atlantic.Hom.localMap_id, E.map_id, Category.id_comp, Iso.inv_hom_id]

@[reassoc] lemma melody_comp :
    A.melody xf zf v (f ≫ g) = A.melody xf yf v f ≫ A.melody yf zf v g := by
  rw [← cancel_epi (A.tune X xf v).hom, tune_melody, tune_melody_assoc, tune_melody,
    Atlantic.Hom.localMap_comp, E.map_comp, Category.assoc]

lemma melody_add [E.Additive] (g : X ⟶ Y) :
    A.melody xf yf v (f + g) = A.melody xf yf v f + A.melody xf yf v g := by
  simp only [melody, Atlantic.Hom.localMap_add, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

lemma melody_band (m : X.wide.band v ⟶ Y.wide.band v)
    (e : (f.localMap v).mat = (m.laurent (X.coords.band v) (Y.coords.band v)).mat) :
    A.melody xf yf v f = (m.push F (xf.band v) (yf.band v)).mapL := by
  rw [← cancel_epi (A.tune X xf v).hom, tune_melody]
  exact A.map_lead _ _ _ _ _ _ m _ e

lemma melody_finite (hv : v ≠ o) :
    A.melody xf yf v f = ((f.finiteMap v hv).push F (xf.band v) (yf.band v)).mapL :=
  A.melody_band xf yf v f _ (f.match_local ..)

variable {A A'} {u : F ⟶ F'} {z : E ⟶ E'} (squ : A.Square A' u z)
  (xf' : X.wide.CanPush F') (yf' : Y.wide.CanPush F')

include squ in
@[reassoc] lemma Square.tune :
    z.app (X.LA v) ≫ (A'.tune X xf' v).hom =
      (A.tune X xf v).hom ≫ ((Wide.pushNat u xf xf').localMap v).mapL :=
  squ.lead _ _ _ _

include squ in
@[reassoc] lemma Square.melody :
    A.melody xf yf v f ≫ ((Wide.pushNat u yf yf').localMap v).mapL =
      ((Wide.pushNat u xf xf').localMap v).mapL ≫ A'.melody xf' yf' v f := by
  rw [← cancel_epi (A.tune X xf v).hom, tune_melody_assoc, ← squ.tune,
    ← squ.tune_assoc, tune_melody, z.naturality_assoc]

variable (A) (os : o ∈ s)

variable (X) in
abbrev score : E.obj (X.Γ s 0 os) ≅ (X.wide.push F xf).M s :=
  A.choir (X.model s 0 os) _ xf

@[reassoc] lemma score_loc :
    (A.score X xf os).hom ≫ (X.wide.push F xf).loc s v =
      E.map (X.exp s 0 os v) ≫ (A.tune X xf v).hom :=
  A.choir_loc _ _ _ _ _ _ (by rfl)

include os in
lemma rhyme [T.AllObj] [T.AllMap] (hf : f.AllowsOff s 0 0) :
    ∃ m : (X.wide.push F xf).M s ⟶ (Y.wide.push F yf).M s, ∀ w,
      m ≫ (Y.wide.push F yf).loc s w =
        (X.wide.push F xf).loc s w ≫ A.melody xf yf w f := by
  refine ⟨(A.score X xf os).inv ≫ E.map (f.actΓ s 0 0 os) ≫ (A.score Y yf os).hom, fun w => ?_⟩
  rw [← cancel_epi (A.score X xf os).hom, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, score_loc, score_loc_assoc, tune_melody, ← E.map_comp_assoc,
    ← E.map_comp_assoc, Atlantic.Hom.actΓ_exp os hf]

variable (X) {S : Set V}
  (hs : (s : Set V) ⊆ S) (ha : Supported S a)

include hs ha in
private lemma exists_hearth :
    ∃ f : E.obj (X.Γ s a os) ⟶ (X.wide.push F xf).M S, ∀ v,
      f ≫ (X.wide.push F xf).loc S v =
        E.map (X.exp s a os v) ≫ (A.tune X xf v).hom := by
  obtain ⟨f,h⟩ := song_exists ((X.model s a os).push F xf) hs ha
  refine ⟨(A.listen (X.Γ s a os)).inv ≫ f, fun w => ?_⟩
  rw [Category.assoc, h]
  exact (A.exp_lead _ _ _ _ _ _ (by rfl)).symm

def hearth : E.obj (X.Γ s a os) ⟶ (X.wide.push F xf).M S :=
  (A.exists_hearth X xf os hs ha).choose

@[reassoc] lemma hearth_loc :
    A.hearth X xf os hs ha ≫ (X.wide.push F xf).loc S v =
      E.map (X.exp s a os v) ≫ (A.tune X xf v).hom :=
  (A.exists_hearth X xf os hs ha).choose_spec _

include A xf in
lemma exp_mono' : Mono (E.map (X.exp s a os v)) :=
  A.exp_mono (X.model s a os) _ xf v _ _ (by rfl)

open Subobject in
lemma hearth_image :
    imageSubobject (A.hearth X xf os hs ha) =
      (X.wide.push F xf).window S (S \ s) (depths _ a) := by
  apply push_injective ((X.wide.push F xf).loc S o)
  rw [← image_comp, ← push_top, hearth_loc, push_top]
  exact A.exp_window (X.model s a os) _ xf o _ _ (by rfl) hs ha

open Subobject in
lemma exp_depth (hv : v ∉ s) :
    imageSubobject (E.map (X.exp s a os v) ≫ (A.tune X xf v).hom) ≤
      ((X.wide.push F xf).band v).depth (-a v) := by
  have h : Supported Set.univ a := fun _ h => (h trivial).elim
  rw [← push_top, ← hearth_loc _ _ _ _ _ (Set.subset_univ _) h, push_top, image_comp,
    hearth_image, push_le_iff_le_pull]
  exact iInf_le _ (⟨v,trivial,hv⟩ : (Set.univ \ s : Set V))

@[reassoc] lemma core_tune [T.AllObj] [T.AllMap] {U : D} (x : (X.wide.band v).Local U)
    (f : (RCat.core T .L).obj U ⟶ X.LA v)
    (h : f.mat = ((X.coords.band v).col x).mat) :
    A.core.hom.app U ≫ E.map f ≫ (A.tune X xf v).hom =
      (x.push F (xf.band v)).toLaurent :=
  A.core_lead _ _ _ x f h

@[reassoc] lemma embed_tune [T.AllObj] [T.AllMap]
    {b} (hb : X.wide.High b) (p : Covers s a b) :
    A.core.hom.app (X.wide.E b) ≫ E.map (X.embed s a os hb p) ≫
      E.map (X.exp s a os v) ≫ (A.tune X xf v).hom =
      (X.wide.push F xf).intoTotal hb ≫ (X.wide.push F xf).expand v := by
  erw [← E.map_comp_assoc, core_tune _ _ _ _ (atBand hb (𝟙 _) v),
    atBand_push, atBand_toLaurent, F.map_id, Category.id_comp]
  rw [X.embed_exp]
  rfl

def stage :
    tape ((X.LA v).seq.map F.obj) ≅ ((X.wide.push F xf).band v).L :=
  A.listen (X.LA v) ≪≫ A.tune X xf v

lemma above_stage (k : ℤ) :
    imageSubobject (above ((X.LA v).seq.map F.obj) k ≫
      (A.stage X xf v).hom) = ((X.wide.push F xf).band v).depth k :=
  A.above_lead _ _ _ _

variable {X} in
lemma melody_play :
    Plays (X := (X.LA v).seq.map F.obj) (Y := (Y.LA v).seq.map F.obj)
      (Mat.of fun i j => F.map (f.localMap v i j))
      ((A.stage X xf v).hom ≫ A.melody xf yf v f ≫ (A.stage Y yf v).inv) := by
  rw [stage, Iso.trans_hom, Category.assoc, tune_melody_assoc, stage, Iso.trans_inv,
    Iso.hom_inv_id_assoc]
  exact A.plays (f.localMap v)

end Acoustic
end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
