module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Acoustic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Evaluating Laurent models

The Γ term of a model in the abelian category realizes the intrinsic meromorphic locus.
Then we instantiate on acoustic evaluation of arithmetic depth.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.Depth DSeq BSD.SharedCat
open scoped ERankMetric
namespace BSD.P4.Sound
open Wide

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]
  {U U' : C}

lemma drum_mono {X Y : DSeq C} (f : X ⟶ Y) [Mono f] : Mono (drum f) := by
  refine beat_mono _ ?_
  intro _ _ _ h
  rw [beat_drum, beat_drum] at h
  exact (cancel_mono f).mp (beat_injective h)

variable {V : Type} {s : Finset V} {a : Pole V}
open Laurent

section
variable {X : Wide V C} {c : X.Coords}

@[reassoc] lemma expand_la {b} (hb : X.High b) (v : V) :
    beat (c.expand v hb) ≫ (la (c.band v)).hom = X.intoTotal hb ≫ X.expand v := by
  rw [Coords.expand, col_la, atBand_toLaurent, Category.id_comp]

variable (M : Model c s a)

lemma embed_ext {f g : tape M.Γ ⟶ U}
    (h : ∀ {b} (hb : X.High b) (p : Covers s a b),
      beat (M.embed hb p) ≫ f = beat (M.embed hb p) ≫ g) : f = g := by
  apply beat_ext; intro _ x
  obtain ⟨_,_,_,_,rfl⟩ := M.exists_embed x
  rw [beat_pre, Category.assoc, Category.assoc, h]

def song (v : V) : tape M.Γ ⟶ (X.band v).L :=
  drum (M.exp v) ≫ (la (c.band v)).hom

instance (v : V) : Mono (song M v) := by
  have := drum_mono (M.exp v)
  unfold song; infer_instance

@[reassoc] lemma embed_song {b} (hb : X.High b) (p : Covers s a b) (v : V) :
    beat (M.embed hb p) ≫ song M v = X.intoTotal hb ≫ X.expand v := by
  rw [song, beat_drum_assoc, M.embed_exp, expand_la]

open Subobject

lemma song_le (v : V) (T : Subobject (X.band v).L) :
    imageSubobject (song M v) ≤ T ↔
      ∀ {b} (hb : X.High b), Covers s a b →
        imageSubobject (X.intoTotal hb ≫ X.expand v) ≤ T := by
  constructor
  · intro h _ hb p
    rw [← embed_song M hb p]
    exact (imageSubobject_comp_le ..).trans h
  intro h
  rw [← pull_proj_bot T, pull_bot, image_le_kernel_iff]
  refine embed_ext M ?_
  intro _ hb p
  rw [embed_song_assoc, comp_zero, ← Category.assoc, ← image_le_kernel_iff,
    ← pull_bot, pull_proj_bot]
  exact h hb p

/-- Formula relating model expansion to sections in a window. -/
lemma song_window (v : V) {S : Set V} (hs : (s : Set V) ⊆ S)
    (ha : Supported S a) :
    imageSubobject (song M v) =
      (X.window S (S \ s) (depths _ a)).push (X.loc S v) := by
  apply le_antisymm
  · rw [song_le]
    intro b hb p
    have g : Allowed S b := fun w hw =>
      le_trans (p (show w ∉ s from fun h => hw (hs h))) (ha w hw).le
    rw [← X.ofE_arrow S hb g, Category.assoc, ← loc, image_comp]
    exact push_mono _ (X.image_ofE_le_window hb g _ fun w => neg_le_neg (p w.prop.2))

  obtain ⟨w,hw⟩ := M.nonempty
  have : Nonempty S := ⟨⟨w, hs hw⟩⟩
  have anchor : ∃ b : X.OpenPole S, depths (S \ s) b.val = depths _ a := by
    obtain ⟨b,hb,h⟩ := X.raise a w
    refine ⟨⟨b,hb,ha.bump (hs hw) h⟩,funext fun z => ?_⟩
    exact congrArg Neg.neg (h.away (show z.val ≠ w from
      fun e => z.prop.2 (e.symm ▸ hw))).symm
  rw [X.window_iSup _ anchor, push_le_iff_le_pull]
  refine iSup_le fun b => iSup_le fun e => ?_
  rw [← push_le_iff_le_pull, ← image_comp, loc, openι, ofE_arrow_assoc]
  apply (song_le M v _).mp le_rfl
  intro z hz
  by_cases h : z ∈ S
  · exact neg_le_neg_iff.mp (congrFun e ⟨z,h,hz⟩).ge
  · rw [ha z h, b.prop.2 z h]

variable (N : Model c s 0)

private lemma music_exists : ∃ e : tape N.Γ ≅ X.M s, ∀ v,
    e.hom ≫ X.loc s v = song N v := by
  obtain ⟨w,_⟩ := N.nonempty
  have q := song_window N w Set.Subset.rfl (fun _ _ => rfl)
  have topwin : X.window s ((s : Set V) \ s) (depths _ 0) = ⊤ :=
    top_unique (le_iInf fun v => (v.property.2 v.property.1).elim)
  rw [topwin, push_top, imageSubobject_mono, imageSubobject_mono] at q
  let e := isoOfMkEqMk _ _ q
  have ew : e.hom ≫ X.loc s w = song N w := ofMkLEMk_comp ..
  refine ⟨e,fun v => embed_ext N fun hb p => ?_⟩
  have g : beat (N.embed hb p) ≫ e.hom = X.ofE s hb (fun _ h => p h) := by
    rw [← cancel_mono (X.loc s w), Category.assoc, ew, embed_song, loc, ofE_arrow_assoc]
  rw [embed_song, ← Category.assoc, g, loc, ofE_arrow_assoc]

def music : tape N.Γ ≅ X.M s :=
  (music_exists N).choose

@[reassoc] lemma music_loc (v : V) :
    (music N).hom ≫ X.loc s v = drum (N.exp v) ≫ (la (c.band v)).hom :=
  (music_exists N).choose_spec v

end

namespace Acoustic

open Depth.RankCat

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D]
  {F F' : D ⥤ C} [F.Additive] [F'.Additive]
  {T : TameSys D} [T.Law] [T.RankComplete] {r : Regime}
  {E E' : RCat T r ⥤ C} (A : Acoustic F E) (A' : Acoustic F' E')

@[reassoc] lemma map_listen {X Y : RCat T r} (f : X ⟶ Y) (g : X.seq ⟶ Y.seq)
    (h : f.mat = g.mat) :
    E.map f ≫ (A.listen Y).inv = (A.listen X).inv ≫ drum (g.map F) := by
  rw [← cancel_epi (A.listen X).hom, Iso.hom_inv_id_assoc]
  apply (A.plays f).unique
  convert! plays_drum _ using 1
  ext i j
  exact congrArg F.map (congrArg (fun m => m i j) h)

@[reassoc] lemma core_map_listen [T.AllObj] [T.AllMap] {X : D} {Y : RCat T r}
    (f : (RCat.core T r).obj X ⟶ Y) (g : DSeq.core X ⟶ Y.seq)
    (h : f.mat = g.mat) :
    A.core.hom.app X ≫ E.map f ≫ (A.listen Y).inv =
      beat (g.map F) := by
  erw [core_hom, Category.assoc, map_listen A f g h, Iso.hom_inv_id_assoc]
  simpa using! beat_drum (𝟙 (DSeq.core (F.obj X))) (g.map F)

section
open Band
variable {X Y : Band D} (c : X.Coords) (d : Y.Coords)
  (Xok : RSeq T X.LA) (Yok : RSeq T Y.LA) (xf : X.CanPush F) (yf : Y.CanPush F)

def lead : E.obj (RCat.of _ Xok) ≅ (X.push F xf).L :=
  (A.listen _).symm ≪≫ la (c.push F xf)

@[reassoc] lemma map_lead (m : X ⟶ Y)
    (f : (RCat.of _ Xok : RCat T r) ⟶ RCat.of _ Yok) (h : f.mat = (m.laurent c d).mat) :
    E.map f ≫ (A.lead d Yok yf).hom =
      (A.lead c Xok xf).hom ≫ (m.push F xf yf).mapL := by
  simp only [lead, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [A.map_listen_assoc f (m.laurent c d) h, ← m.push_laurent F xf yf c d, drum_la]

@[reassoc] lemma core_lead [T.AllObj] [T.AllMap] {Z : D} (x : X.Local Z)
    (f : (RCat.core T r).obj Z ⟶ RCat.of _ Xok) (h : f.mat = (c.col x).mat) :
    A.core.hom.app Z ≫ E.map f ≫ (A.lead c Xok xf).hom =
      (x.push F xf).toLaurent := by
  rw [lead, Iso.trans_hom, Iso.symm_hom, A.core_map_listen_assoc f (c.col x) h,
    ← c.push_col F xf, col_la]

@[reassoc] lemma listen_lead :
    (A.listen (RCat.of _ Xok)).hom ≫ (A.lead c Xok xf).hom = (la (c.push F xf)).hom := by
  rw [lead, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

lemma above_lead (k : ℤ) :
    imageSubobject (above (X.LA.map F.obj) k ≫ (A.listen (RCat.of _ Xok)).hom ≫
      (A.lead c Xok xf).hom) = (X.push F xf).depth k := by
  rw [← Subobject.push_top, listen_lead, Subobject.push_top]
  exact above_la (c.push F xf) k

variable {A A'} in
@[reassoc] lemma Square.lead (xf' : X.CanPush F') {u : F ⟶ F'} {v : E ⟶ E'} (h : A.Square A' u v) :
    v.app (RCat.of _ Xok) ≫ (A'.lead c Xok xf').hom =
      (A.lead c Xok xf).hom ≫ (Band.pushNat u xf xf').mapL := by
  rw [← cancel_epi (A.listen (RCat.of _ Xok)).hom, ← Category.assoc, h, Category.assoc,
    listen_lead, listen_lead_assoc, ← drum_diag]
  change drum (X.LA.mapNat u) ≫ _ = _
  rw [← Band.pushNat_laurent u xf xf' c, drum_la]

end

variable {X : Wide V D} {c : X.Coords}

section
variable (M : Model c s a) (Gok : RSeq T M.Γ) (xf : X.CanPush F)
  (v : V) (Lok : RSeq T (X.band v).LA)
  (f : (RCat.of _ Gok : RCat T r) ⟶ RCat.of _ Lok)

@[reassoc] lemma exp_lead (h : f.mat = (M.exp v).mat) :
    E.map f ≫ (A.lead (c.band v) Lok (xf.band v)).hom =
      (A.listen (RCat.of _ Gok)).inv ≫ song (M.push F xf) v := by
  rw [lead, Iso.trans_hom, Iso.symm_hom, A.map_listen_assoc f (M.exp v) h, song, M.push_exp F xf]

include A xf in
lemma exp_mono (h : f.mat = (M.exp v).mat) : Mono (E.map f) := by
  suffices Mono (E.map f ≫ (A.lead (c.band v) Lok (xf.band v)).hom) from
    mono_of_mono _ (A.lead (c.band v) Lok (xf.band v)).hom
  rw [A.exp_lead M Gok xf v Lok f h]
  infer_instance

lemma exp_window (h : f.mat = (M.exp v).mat) {S : Set V}
    (hs : (s : Set V) ⊆ S) (ha : Supported S a) :
    imageSubobject (E.map f ≫ (A.lead (c.band v) Lok (xf.band v)).hom) =
      ((X.push F xf).window S (S \ s) (depths _ a)).push ((X.push F xf).loc S v) := by
  rw [← Subobject.push_top, A.exp_lead M Gok xf v Lok f h, Subobject.push_comp,
    Subobject.push_top, Subobject.image_eq_top_iff.mpr inferInstance, Subobject.push_top]
  exact song_window (M.push F xf) v hs ha

end

variable (M : Model c s 0) (Gok : RSeq T M.Γ) (xf : X.CanPush F)

def choir : E.obj (RCat.of _ Gok) ≅ (X.push F xf).M s :=
  (A.listen _).symm ≪≫ music (M.push F xf)

@[reassoc] lemma choir_loc (v : V) (Lok : RSeq T (X.band v).LA)
    (f : (RCat.of _ Gok : RCat T r) ⟶ RCat.of _ Lok) (h : f.mat = (M.exp v).mat) :
    (A.choir M Gok xf).hom ≫ (X.push F xf).loc s v =
      E.map f ≫ (A.lead (c.band v) Lok (xf.band v)).hom := by
  rw [choir, Iso.trans_hom, Category.assoc, music_loc, A.exp_lead M Gok xf v Lok f h, song]
  rfl

end Acoustic
end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
