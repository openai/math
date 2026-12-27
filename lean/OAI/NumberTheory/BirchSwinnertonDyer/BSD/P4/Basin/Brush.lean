module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Stretch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.MarkAccessor

/-!
# Painting on the rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin
open scoped BSD.P4.Rect.TopWeight

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

open Canvas

variable {M : Type} (W : Swatch p M)

lemma back_standard : B.back.Standard := Backdrop.nominal_standard_basin B

abbrev rimInk := (B.back.ink B.back_standard W).post (B.ash J)

lemma rimInk_ready :
    Ready (B.rimInk J W) (B.back.rate p) (Set.range B.axis) :=
  (B.back.ready B.back_standard W (B.ash J)).mono B.range_axis_subset

/-- Painting from a swatch on the recurrence axes. -/
@[instance_reducible] def seaPaint : Paint p.cfg M (Set.range B.axis) C where
  ink := B.rimInk J W
  sound := ⟨_, B.rimInk_ready J W⟩

abbrev ferryPaint := (B.seaPaint J W).starve

variable (m : M) (n : ℕ)

/-- The arithmetic Laurent column. -/
def blot : B.wickLamp J ⟶ (B.rimL J (W.extra m)).obj (B.cape n) :=
  B.wickToMint J ≫ (B.ferryPaint J W).stain m (B.axis n)


omit [Abelian C] [J.Additive] in
lemma wickToMint_id : B.wickToMint J = 𝟙 (B.mint J) :=
  (B.haze J).map_id _

local notation "s₀" => B.cape n
local notation "e₀" => W.extra m
local notation "k₀" => W.mark m

variable (v : p.cfg.V)

/-- The reference stroke band. -/
abbrev comb :=
  B.back.canvasBand (k₀).E (B.play p s₀) 0 v

abbrev combColor : (B.comb W m n v).Local B.blank.lamp.rational :=
  B.back.color B.back_standard W m (B.play p s₀) 0 v

lemma combColor_depth : (B.combColor W m n v).Depth 0 :=
  B.back.color_depth B.back_standard W m (B.rim_here s₀) 0 v

def combRead (l) :
    B.wickLamp J ⟶ (B.yarnAQ J).obj ((B.comb W m n v).B 0 l) :=
  B.wickToMint J ≫ (B.yarnAQ J).map ((B.combColor W m n v).app (B.combColor_depth ..) l)

abbrev combPorch (l) :
    (B.yarnAQ J).obj ((B.comb W m n v).B 0 l) ⟶
      IP.const.obj ((B.portBand J e₀ s₀ v).B 0 l) :=
  (B.yarnAQ J).map (B.back.porch e₀ (s := B.play p s₀) (B.rim_here s₀) 0 v 0 l).hom


lemma comb_wash (l) :
    B.wickToMint J ≫ IP.const.map ((B.ferryPaint J W).ink.stroke m (B.axis n) v l) =
      B.combRead J W m n v l ≫ B.combPorch J W m n v l := by
  rw [combRead, assoc]
  have h := B.back.wash_eq B.back_standard W m (s := B.play p s₀) (B.rim_here s₀) 0 v l
  exact congrArg (_ ≫ ·)
    ((congrArg (B.yarnAQ J).map h).trans ((B.yarnAQ J).map_comp _ _))

lemma blot_zeroColumn :
    ZeroColumn (B.portBand J e₀ s₀ v) (B.blot J W m n ≫ B.portProj J e₀ s₀ v)
      (fun l => B.combRead J W m n v l ≫ B.combPorch J W m n v l) := by
  refine ⟨B.wickToMint J ≫ (B.ferryPaint J W).stainTail m (B.axis n) v, ?_, fun l => ?_⟩
  · rw [blot, assoc, assoc]
    exact congrArg (_ ≫ ·) ((B.ferryPaint J W).stain_π m (B.axis n) v).symm
  · rw [assoc]
    refine Eq.trans ?_ (B.comb_wash J W m n v l)
    exact congrArg (_ ≫ ·) ((B.ferryPaint J W).stainTail_π m (B.axis n) v l)

abbrev barb : (B.baseArch e₀ s₀).Local B.blank.lamp :=
  (k₀).inkAt B.blank (B.crag s₀) 0

lemma barb_depth : (B.barb W m n).Depth 0 :=
  (k₀).inkAt_depth B.blank (B.crag_valid s₀) 0

lemma barb_anchors :
    B.Anchors e₀ s₀ ((k₀).inkB B.blank (B.crag_valid s₀)) (B.barb W m n) :=
  ((k₀).inkB_mat B.blank (B.crag_valid s₀)).trans
    (congrArg (fun t => ((B.yarn e₀ s₀).basis.coords.col t).mat)
      ((k₀).inkAt_betti B.blank (B.crag_valid s₀) 0).symm)

lemma barb_rational :
    B.combColor W m n p.arch =
      (B.barb W m n).push (payQ B.toContext) _ :=
  (k₀).stroke_arch B.blank (B.crag s₀) 0

omit [Abelian C] [J.Additive] in
lemma yarn_paid {X Y} (f : X ⟶ Y) :
    (B.yarnA J).map f = (B.yarnAQ J).map ((payQ B.toContext).map f) := rfl

omit [Abelian C] [J.Additive] in
lemma barb_combRead (l) :
    B.combRead J W m n p.arch l =
      (B.yarnA J).map ((B.barb W m n).app (B.barb_depth ..) l) := by
  rw [combRead, wickToMint_id]
  refine (id_comp _).trans ?_
  have h := Wide.Band.Local.congr_app (B.barb_rational W m n)
    (B.combColor_depth ..) l
  have g := h.trans (Wide.Band.Local.push_app _ _ (B.barb_depth W m n) l)
  rw [yarn_paid]
  exact congrArg (B.yarnAQ J).map g

lemma smear_zeroColumn (q : p.S) :
    ZeroColumn (B.bankBand J e₀ s₀ q)
      ((B.smear J k₀ e₀).go s₀ ≫ B.bankProj J e₀ s₀ q)
      (B.combRead J W m n (pierPlace p q)) := by
  have h : (B.smudge J k₀ s₀ q).Depth 0 := (k₀).smudge_depth ..
  refine ⟨B.wickToMint J ≫ (B.smudge J k₀ s₀ q).flow h, ?_, fun l => ?_⟩
  · rw [assoc, smear_go, assoc]
    exact congrArg (_ ≫ ·) (((B.smudge J k₀ s₀ q).flow_ι h).trans
      (B.swipeB_π J k₀ e₀ s₀ q).symm)
  · rw [assoc, combRead]
    refine congrArg (_ ≫ ·) (((B.smudge J k₀ s₀ q).flow_π h l).trans ?_)
    exact congrArg IP.const.map ((k₀).smudge_app _ _ _ _ _)

lemma blot_strung :
    B.Strung J e₀ s₀ (B.barb W m n) (B.barb_depth ..)
      ((B.smear J k₀ e₀).go s₀) (B.blot J W m n) where
  arch := by
    obtain ⟨t,ht,g⟩ := B.blot_zeroColumn J W m n p.arch
    refine ⟨t,ht,fun l => (g l).trans ?_⟩
    exact (B.barb_combRead J W m n l) =≫ _
  finite q := ⟨_, B.smear_zeroColumn J W m n q, B.blot_zeroColumn J W m n (pierPlace p q)⟩

lemma blot_lift (d : B.Stitch J e₀) :
    ∃ u, u ≫ d.sb.app s₀ = (B.color J k₀ e₀).go s₀ ∧
      u ≫ d.sl.app s₀ + (B.smear J k₀ e₀).go s₀ ≫ d.nl.app s₀ = B.blot J W m n := by
  obtain ⟨u,hu,f⟩ := d.mark s₀ _ _ (B.barb_depth W m n) (B.barb_anchors W m n)
  exact ⟨u, hu, f _ _ (B.blot_strung J W m n)⟩

local notation "i₀" => B.axis n
local notation "X₀" => B.seaPaint J W
local notation "F₀" => B.ferryPaint J W

lemma blot_spot :
    Pro.const.map (B.blot J W m n) ≫ inv (B.point (B.foamL J e₀) n) =
      Pro.const.map (B.wickToMint J) ≫ (F₀).spot m i₀ := by
  rw [blot, Functor.map_comp, assoc]
  rfl

lemma signet_dot :
    (X₀).sketch.mark m i₀ ≫ (B.fabricMap J W.main e₀ (k₀).ι).app {i₀} =
      - ((F₀).spot m i₀ ≫ (B.raw J e₀).LV.app {i₀}) :=
  (congrArg (· ≫ _) ((F₀).mark_dot m i₀)).trans ((F₀).dot_inj m i₀)


/-- Candle realization along the two paths from integral to rational. -/
abbrev seaWax : Pro.const.obj (B.wickLamp J) ⟶ (X₀).sketch.base :=
  Pro.const.map (B.wickToMint J)

instance : IsIso (B.seaWax J W) :=
  inferInstanceAs (IsIso (Pro.const.map (B.wickToMint J)))

abbrev signet : Pro.const.obj (B.wickLamp J) ⟶ (B.fabric J W.main).obj {i₀} :=
  B.seaWax J W ≫ (X₀).sketch.mark m i₀

abbrev seamPoint (y : p.Admits Y) (n) :
    (B.cloth J y).X 1 ⟶ (B.fabric J y).obj {B.axis n} :=
  FaceBig.ν _ _ _ (Set.mem_range_self _)

lemma signet_sew (d : B.Stitch J e₀) :
    (B.leaf J k₀ e₀).cycle ≫ d.sew.f 1 ≫ B.seamPoint J e₀ n =
      B.signet J W m n ≫ (B.fabricMap J W.main e₀ (k₀).ι).app {i₀} := by
  unfold seamPoint
  rw [d.sew_mark (B.blot J W m) (fun t => B.blot_lift J W m t d), signet, assoc, signet_dot,
    Preadditive.comp_neg, neg_inj, ← assoc, blot_spot, assoc]

lemma signet_mono :
    Mono ((B.fabricMap J W.main e₀ (k₀).ι).app {i₀}) :=
  ((F₀).inj_prj m _).mono

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
