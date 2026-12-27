module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatricesCanvas

/-!
# Construction of the mark column

Each stroke column (on finite bands) gives an actual Laurent column.
Its negative in the extended port maps to zero in the unit, by the unit
high column. Hence a unique class in the main port. It moves horizontally
thanks to finite-band comparisons on every two-vertex face.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas.Paint

open Category BSD SharedCat Rect P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} {M : Type} {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] {s t : Set ℝ}
    (X : Paint p M s C) (Y : Paint p M t D)

def charge := X.sound.choose

lemma ready : Ready X.ink X.charge s := X.sound.choose_spec

lemma strong (c) : Strong (X.ink.pigment c) X.charge :=
  (X.ready.stable c).toStrong

lemma legal (c) : Valid (X.ink.pigment c) := ⟨_, X.strong c⟩

abbrev ext (m : M) := X.legal (.extension m)

variable (m : M) (i : ℝ)

def rawSeq : RawSeq (X.legal .main) (X.ext m) (X.legal .unit) :=
  ⟨X.ready.rule.inject m, X.ready.rule.project m, X.ready.rule.ses m⟩

abbrev turn (F : Tunnel C D) (f : X.ink.post F.base ⟶ Y.ink) (c) :
    Between (X.legal c) (Y.legal c) :=
  ⟨F, f.pigment c⟩


open Wide
variable (v : p.V)

abbrev sheet (c : Color M) := ((X.legal c).bl v).obj (p.single i)

def stainTail :
    IP.const.obj X.ink.paper ⟶ (X.sheet i v (.extension m)).tail 0 :=
  (X.sheet i v _).tailLift (fun l => IP.const.map (X.ink.stroke m i v l)) fun _ _ h =>
    by rw [← IP.const.map_comp]; exact IP.const.congr_map (X.ready.rule.trunc m i v h)

@[reassoc] lemma stainTail_π (l) :
    X.stainTail m i v ≫ (X.sheet i v (.extension m)).tailπ 0 l =
      IP.const.map (X.ink.stroke m i v l) :=
  (X.sheet i v _).tailLift_π ..

def stain :
    IP.const.obj X.ink.paper ⟶ (X.ext m).l.obj (p.single i) :=
  ((X.ext m).lparts _).lift fun w =>
    X.stainTail m i w ≫ (X.sheet i w (.extension m)).tailι 0

@[reassoc] lemma stain_π :
    X.stain m i ≫ ((X.ext m).lparts _).π v =
      X.stainTail m i v ≫ (X.sheet i v (.extension m)).tailι 0 :=
  ((X.ext m).lparts _).lift_π ..

lemma stain_level (j : ℝ) (lt : i < j) (z : p.Plays) (hz : z.val.face = {i, j})
    (f : p.single i ⟶ z) (g : p.single j ⟶ z) :
    X.stain m i ≫ (X.ext m).l.map f = X.stain m j ≫ (X.ext m).l.map g := by
  refine ((X.ext m).lparts z).π_ext fun v => ?_
  rw [assoc, assoc, Valid.lparts_map_π, Valid.lparts_map_π, stain_π_assoc, stain_π_assoc]
  let a := (X.charge.fee (p.single i) z v)
  let b := (X.charge.fee (p.single j) z v)
  let k := min (a.edge 0) (b.edge 0)
  have ka : k ≤ a.edge 0 := min_le_left ..
  have kb : k ≤ b.edge 0 := min_le_right ..
  have ff := (X.ext m).bl_fits v (X.strong _) f
  have gg := (X.ext m).bl_fits v (X.strong _) g
  erw [Band.Hom.tailι_map _ (ff.allows ka), Band.Hom.tailι_map _ (gg.allows kb),
    ← assoc, ← assoc]
  refine (?_ : _ = _) =≫ _
  refine Band.tail_ext _ fun l => ?_
  obtain ⟨r, hr⟩ := a.edge_high l
  obtain ⟨s, hs⟩ := b.edge_high l
  rw [assoc, assoc, Band.Hom.tailMap_π _ _ (ff.allows hr), Band.Hom.tailMap_π _ _ (gg.allows hs),
    stainTail_π_assoc, stainTail_π_assoc, Valid.bl_app _ _ (X.strong _) _ ka hr,
    Valid.bl_app _ _ (X.strong _) _ kb hs, ← IP.const.map_comp, ← IP.const.map_comp]
  exact IP.const.congr_map (X.ready.rule.level m i j lt hz ⟨f.le, ka, hr⟩ ⟨g.le, kb, hs⟩)

variable (F : Tunnel C D) (f : X.ink.post F.base ⟶ Y.ink)

lemma stain_nat :
    F.ip.map (X.stain m i) ≫ ((X.turn Y F f (.extension m)).lMap.app _) =
      F.baseIP.up (f.app .base) ≫ Y.stain m i := by
  refine ((Y.ext m).lparts _).π_ext fun v => ?_
  let w := (X.turn Y F f (.extension m)).weave v (p.single i)
  rw [assoc, assoc, stain_π, Between.lMap_π]
  change _ ≫ F.ip.map _ ≫ w.laur = _
  rw [← F.ip.map_comp_assoc, stain_π, F.ip.map_comp_assoc]
  erw [w.tailι_laur, ← assoc, ← assoc]
  refine (?_ : _ = _) =≫ _
  refine Band.tail_ext _ fun l => ?_
  rw [assoc, assoc, stainTail_π, w.tail_π]
  erw [← F.ip.map_comp_assoc, stainTail_π]
  exact F.baseIP.up_square (a := X.ink.stroke m i v l) (f.nat_stroke m i v l)


variable (a : PVec p) (ha : X.charge.High (p.single i) 0 a) (nn : 0 ≤ a)
include ha nn in
lemma stain_out :
    X.stain m i ≫ (X.rawSeq m).b.lMap.app _ =
      IP.const.map (X.ink.up i 0 a) ≫ (X.legal .unit).highL (p.single i) 0 a := by
  refine ((X.legal .unit).lparts _).π_ext fun v => ?_
  let w := (X.rawSeq m).b.weave v (p.single i)
  rw [assoc, assoc, Valid.highL_π, Between.lMap_π]
  change _ ≫ ((X.ext m).lparts _).π v ≫ w.laur = _
  rw [stain_π_assoc]
  have hl : -a v ≤ 0 := neg_nonpos.mpr (nn v)
  have e : (X.sheet i v (.extension m)).tailι 0 ≫ w.laur =
      w.tail 0 ≫ (X.sheet i v .unit).tailι 0 := w.tailι_laur 0
  rw [e, ← Band.tailTr_ι _ hl]
  unfold Valid.highLv
  rw [← assoc, ← assoc, ← assoc]
  refine (?_ : _ = _) =≫ _
  refine Band.tail_ext _ fun l => ?_
  have u : w.tail 0 ≫ (X.sheet i v .unit).tailπ 0 l =
      (X.sheet i v (.extension m)).tailπ 0 l ≫
        ((X.ext m).hom (X.legal .unit) (X.rawSeq m).g).hereIP (.band (p.single i) v 0 l) :=
    w.tail_π 0 l
  rw [assoc, Band.tailTr_π, assoc, ← assoc (w.tail 0), u, assoc,
    stainTail_π_assoc, assoc, Valid.highTail_π]
  rw [Valid.hom_hereIP, ← IP.const.map_comp, ← IP.const.map_comp, ← IP.const.map_comp]
  exact IP.const.congr_map (X.ready.rule.shade m i 0 a ha nn v l)


-- Formal singleton
-- (The general lemma is in Stars.Low; avoid that dependency.)
def upSingle (z : p.Plays) (h : i ∈ z.val.face) : p.single i ⟶ z := by
  apply homOfLE
  change Aster.single i ≤ z.val
  refine ⟨Finset.singleton_subset_iff.mpr h, fun _ hx => ⟨?_,?_⟩⟩
  · simpa [Aster.single] using hx.1 i h
  · simp [Aster.single,Aster.Leaf]

section
variable {B : Type*} [Category* B] {g : p.Plays ⥤ B} (L : FaceLimit g)

/-- Singleton projection. -/
def one : L.diagram.obj {i} ⟶ g.obj (p.single i) :=
  L.proj _ le_rfl

instance : IsIso (one i L) := by
  let e (z : p.Plays) (h : z.val.face = {i}) := upSingle i z (by simp [h])
  obtain ⟨l, hl⟩ := L.liftExists (fun z h => g.map (e z h)) (by
    intros; rw [← g.map_comp]; rfl)
  unfold one
  exact ⟨l, L.hom_ext (fun z h => by rw [assoc, hl z h, L.proj_map, id_comp]),
    (hl _ rfl).trans (g.map_id _)⟩
end

def spot :
    PIP.const.obj X.ink.paper ⟶ (X.ext m).L.diagram.obj {i} :=
  Pro.const.map (X.stain m i) ≫ inv (one i (X.ext m).L)

@[reassoc] lemma spot_one :
    X.spot m i ≫ one i (X.ext m).L = Pro.const.map (X.stain m i) := by simp [spot]

lemma spot_proj (z : p.Plays) (h : {i} ⊆ z.val.face) :
    X.spot m i ≫ (X.ext m).L.proj z h =
      Pro.const.map (X.stain m i ≫ (X.ext m).l.map
        (upSingle i z (Finset.singleton_subset_iff.mp h))) := by
  rw [← (X.ext m).L.proj_map (upSingle i z (Finset.singleton_subset_iff.mp h))
      (le_refl ({i} : Finset ℝ)), Functor.map_comp]
  exact X.spot_one_assoc ..

lemma spot_level (j : ℝ) (lt : i < j) :
    X.spot m i ≫ (X.ext m).L.diagram.map (FaceBig.fst (j := j)) =
      X.spot m j ≫ (X.ext m).L.diagram.map FaceBig.snd := by
  refine (X.ext m).L.hom_ext fun z h => ?_
  unfold FaceBig.fst FaceBig.snd
  rw [assoc, assoc, FaceLimit.map_proj, FaceLimit.map_proj, spot_proj, spot_proj]
  exact Pro.const.congr_map (X.stain_level m i j lt z h ..)

@[reassoc] lemma spot_nat :
    F.pip.map (X.spot m i) ≫ (X.turn Y F f (.extension m)).LMap.app _ =
      F.basePIP.up (f.app .base) ≫ Y.spot m i := by
  rw [← cancel_mono (one i (Y.ext m).L), assoc, assoc, spot_one]
  unfold one
  rw [Tunnel.up_basePIP, Between.LMap_proj]
  change _ ≫ F.pip.map (one i (X.ext m).L) ≫ _ = _
  rw [← F.pip.map_comp_assoc, spot_one]
  exact F.ipPIP.up_square (X.stain_nat Y m i F f)


lemma spot_out :
    ∃ b, X.spot m i ≫ (X.rawSeq m).b.LMap.app _ = b ≫ (X.legal .unit).GL.app _ := by
  obtain ⟨a, ha, nn⟩ := ((X.charge.eventually_high (p.single i) 0).and
    (Filter.eventually_ge_atTop 0)).exists
  let w := IP.const.map (X.ink.up i 0 a) ≫ (X.legal .unit).highG (p.single i) 0 a
  refine ⟨Pro.const.map w ≫ inv (one i (X.legal .unit).G), ?_⟩
  rw [← cancel_mono (one i (X.legal .unit).L), assoc, assoc]
  unfold one
  rw [Between.LMap_proj, Valid.GL_proj]
  change X.spot m i ≫ one i (X.ext m).L ≫
      (Tunnel.id C).ipPIP.up ((X.rawSeq m).b.lMap.app _) =
    (Pro.const.map w ≫ inv (one i (X.legal .unit).G)) ≫ one i (X.legal .unit).G ≫ _
  rw [spot_one_assoc, Tunnel.id_up_ipPIP, assoc, IsIso.inv_hom_id_assoc,
    ← Pro.const.map_comp, ← Pro.const.map_comp, X.stain_out m i a ha nn]
  unfold w
  rw [assoc, Valid.highG_gl]

variable [fl : Flooring p]

lemma unit_R : IsZero ((X.legal .unit).R.obj {i}) := by
  refine .of_mono ((X.legal .unit).probeSingle i)
    (Pro.const.map_isZero ((IsZero.iff_id_eq_zero _).mpr ?_))
  apply Panel.Roll.detect
  intro I _
  exact (IP.const.map_isZero (X.ready.rule.unit_eye (.step (p.single i) I))).eq_of_tgt ..

abbrev inj := (X.legal .main).vhom (X.ext m) (X.rawSeq m).f

abbrev prj := (X.ext m).vhom (X.legal .unit) (X.rawSeq m).g

lemma inj_prj (s) : IsSES ((X.inj m).app s) ((X.prj m).app s) :=
  (X.rawSeq m).VMap.app s

lemma spot_killed :
    (-(X.spot m i ≫ (X.ext m).LV.app _)) ≫ (X.prj m).app _ = 0 := by
  obtain ⟨b, hb⟩ := X.spot_out m i
  have h := ((X.legal .unit).V_app {i}).port_balance
  rw [(X.unit_R i).eq_of_tgt ((X.legal .unit).GR.app _) 0, zero_comp, add_zero] at h
  rw [Preadditive.neg_comp, assoc]
  have u : (X.ext m).LV.app {i} ≫ (X.prj m).app _ =
      (X.rawSeq m).b.LMap.app _ ≫ (X.legal .unit).LV.app _ :=
    (X.rawSeq m).b.LV_VMap {i}
  rw [u, ← assoc, hb, assoc, h, comp_zero, neg_zero]

/-- Mark column in the main port. -/
def dot : PIP.const.obj X.ink.paper ⟶ (X.legal .main).V.obj {i} :=
  (X.inj_prj m _).lift _ (X.spot_killed m i)


@[reassoc] lemma dot_inj :
    X.dot m i ≫ (X.inj m).app _ = -(X.spot m i ≫ (X.ext m).LV.app _) :=
  (X.inj_prj m _).lift_f ..

lemma dot_level (j : ℝ) (lt : i < j) :
    X.dot m i ≫ (X.legal .main).V.map (FaceBig.fst (j := j)) =
      X.dot m j ≫ (X.legal .main).V.map FaceBig.snd := by
  have := (X.inj_prj m {i, j}).mono
  rw [← cancel_mono ((X.inj m).app _), assoc, assoc, (X.inj m).naturality,
    (X.inj m).naturality, dot_inj_assoc, dot_inj_assoc,
    Preadditive.neg_comp, Preadditive.neg_comp, assoc, assoc,
    ← (X.ext m).LV.naturality, ← (X.ext m).LV.naturality,
    ← assoc, spot_level X m i j lt, assoc]

@[reassoc] lemma inj_nat (s) :
    F.pip.map ((X.inj m).app s) ≫ (X.turn Y F f (.extension m)).VMap.app s =
      (X.turn Y F f .main).VMap.app s ≫ (Y.inj m).app s := by
  let k : Between (X.legal .main) (Y.ext m) :=
    ⟨F, f.pigment .main ≫ (Y.rawSeq m).f⟩
  let l : Between.Tri (X.rawSeq m).a (X.turn Y F f (.extension m)) k :=
    ⟨F.leftUnitorHom, fun j => (f.nat_inMark m j).trans (id_comp _).symm⟩

  let r : Between.Tri (X.turn Y F f .main) (Y.rawSeq m).a k :=
    ⟨F.rightUnitorHom, fun j => (id_comp (k.here j)).symm⟩
  exact (l.VMap s).w.trans (r.VMap s).w.symm

lemma dot_nat :
    F.pip.map (X.dot m i) ≫ (X.turn Y F f .main).VMap.app _ =
      F.basePIP.up (f.app .base) ≫ Y.dot m i := by
  have := (Y.inj_prj m {i}).mono
  rw [← cancel_mono ((Y.inj m).app {i}), assoc, assoc, ← inj_nat, dot_inj,
    ← F.pip.map_comp_assoc, dot_inj, F.pip.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
    F.pip.map_comp_assoc]
  erw [(X.turn Y F f (.extension m)).LV_VMap]
  rw [spot_nat_assoc]

end BSD.P4.Canvas.Paint

end OAI.NumberTheory.BirchSwinnertonDyer
