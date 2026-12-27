module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.TowerTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.Constants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Lift

/-!
# Tests on band tails and Laurent objects

Strict restrictions (in particular on each root) lift to diagrams
of towers of tails. The star tests at fixed endpoints imply tests
on the tails (still with a guard on the single endpoint), then on
the Laurent object itself.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory CategoryTheory.Functor Limits
open Opposite

namespace BSD.P4

open Wide SharedCat P3.Stars

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Wide.Band

variable (X : Band C) {k l m : ℝ}

@[simp] lemma tailTrPro_refl (k) : X.tailTrPro (le_refl k) = 𝟙 _ :=
  Ind.yoneda.map_injective ((X.tailTr_refl k).trans (Ind.yoneda.map_id _).symm)

@[reassoc (attr := simp)]
lemma tailTrPro_trans (h : l ≤ k) (h' : m ≤ l) :
    X.tailTrPro h ≫ X.tailTrPro h' = X.tailTrPro (h'.trans h) :=
  Ind.yoneda.map_injective ((Ind.yoneda.map_comp ..).trans (X.tailTr_tailTr h h'))

def tailsPro : ℝᵒᵖ ⥤ Pro C where
  obj k := X.tailPro k.unop
  map u := X.tailTrPro u.unop.le
  map_id _ := X.tailTrPro_refl _
  map_comp _ _ := (X.tailTrPro_trans ..).symm

lemma tailsPro_yoneda : X.tailsPro ⋙ Ind.yoneda = X.tails := rfl

end Wide.Band

namespace Tail.StrictDiagram

variable {J : Type*} [Category* J] {X : J ⥤ Band C} (d : StrictDiagram X)

open Band.Hom

def bands (k : ℝ) : J ⥤ ℝᵒᵖ ⥤ C where
  obj i := (X.obj i).tailDiagram k
  map f := tailDiagramMap (d f) k
  map_id i := NatTrans.ext (funext fun l => (d.band k l.unop).map_id i)
  map_comp f g := NatTrans.ext (funext fun l => (d.band k l.unop).map_comp f g)

def bandsTr {k k' : ℝ} (h : k' ≤ k) : d.bands k ⟶ d.bands k' where
  app i := (X.obj i).tailDiagramTr h
  naturality _ _ f := NatTrans.ext (funext fun l => (d.tr h (le_refl l.unop)).naturality f)

def bandsPro (k : ℝ) : J ⥤ ℝᵒᵖ ⥤ Pro C :=
  d.bands k ⋙ (whiskeringRight _ _ _).obj Pro.const

def bandsTrPro {k k' : ℝ} (h : k' ≤ k) : d.bandsPro k ⟶ d.bandsPro k' :=
  whiskerRight (d.bandsTr h) _

def tail (k : ℝ) : J ⥤ Pro C :=
  d.bandsPro k ⋙ lim

def tailTr {k k' : ℝ} (h : k' ≤ k) : d.tail k ⟶ d.tail k' :=
  whiskerRight (d.bandsTrPro h) lim

lemma yoneda_map_tail (k : ℝ) {i j} (f : i ⟶ j) :
    Ind.yoneda.map ((d.tail k).map f) = (X.map f).tailMap ((d f).refl k) :=
  (tailMap_eq (d f) k).symm

def tower : J ⥤ ℝᵒᵖ ⥤ Pro C where
  obj i := (X.obj i).tailsPro
  map f :=
    { app k := (d.tail k.unop).map f
      naturality _ _ u := ((d.tailTr u.unop.le).naturality f).symm }
  map_id i := NatTrans.ext (funext fun k => (d.tail k.unop).map_id i)
  map_comp f g := NatTrans.ext (funext fun k => (d.tail k.unop).map_comp f g)

def tails : J ⥤ ℝᵒᵖ ⥤ IP C :=
  d.tower ⋙ (whiskeringRight _ _ _).obj Ind.yoneda

set_option backward.isDefEq.respectTransparency false in
def laurIso : d.tails ⋙ colim ≅ X ⋙ Band.laurFunctor C :=
  NatIso.ofComponents (fun _ => .refl _) fun {i j} f => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change colim.map (d.tails.map f) = (X.map f).laurMap
    refine (X.obj i).laurIP_ext (fun k => ?_)
    calc
      _ = (d.tails.map f).app (op k) ≫ (X.obj j).tailι k := ι_colimMap (d.tails.map f) _
      _ = _ := ((d.yoneda_map_tail k f) =≫ _).trans ((X.map f).tailι_map _).symm

end Tail.StrictDiagram

namespace Tail.RootStrict

variable {ι G : Type} [LinearOrder ι] [Group G]
  {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ}
  {X : Subtype p ⥤ Band C} {s : RootStrict X}

local instance : (lim (J := ℝᵒᵖ) (C := Pro C)).Additive :=
  additive_of_preserves_binary_products _

local instance : (colim (J := ℝᵒᵖ) (C := IP C)).Additive :=
  additive_of_preserves_binary_products _

lemma Basic.epic_tail (h : s.Basic) (r k) : EpicShrink ((s.root r).tail k) :=
  (EpicShrink.of_pointwise (X := (s.root r).bandsPro k)
    (fun l => (h.epic r k l.unop).post Pro.const)).post lim

lemma Basic.shrink_tail (h : s.Basic) (r k) : AcyclicShrink ((s.root r).tail k) :=
  (AcyclicShrink.of_pointwise (X := (s.root r).bandsPro k)
    (fun l => (h.shrink r k l.unop).post Pro.const)).post lim

lemma Insert.insert_tail (h : s.Insert ℓ bw) (r k) :
    AcyclicInsert ((s.root r).tail k) ℓ bw :=
  (AcyclicInsert.of_pointwise (X := (s.root r).bandsPro k)
    (fun l => (h r k l.unop).post Pro.const)).post lim

lemma Basic.empty_tail (h : s.Basic) (A) (ha : A.val.mask = ∅) (k) :
    IsZero ((X.obj A).tailPro k) :=
  lim.map_isZero ((Functor.isZero_iff _).mpr fun l => Pro.const.map_isZero (h.empty A ha k l.unop))

lemma Basic.guard_wide (hb : s.Basic) (r c h) :
    ∃ (g : ℝ), 0 ≤ g ∧ ∀ ⦃k l k' l'⦄, ∀ (hk : k' ≤ k) (hl : l' ≤ l),
      k' ≤ k - g → l' ≤ l - g → Guard (cutMap c h ((s.root r).tr hk hl)) := by
  obtain ⟨g, hg, hgw⟩ := hb.guard r c h
  refine ⟨g, hg, fun k l _ _ _ _ hk hl => ?_⟩
  rw [← (s.root r).tr_tr (sub_le_self _ hg) (sub_le_self _ hg) hk hl, cutMap_comp]
  exact (hgw k l).post _

lemma Basic.guard_tail (hb : s.Basic) (r c h) :
    ∃ (g : ℝ), 0 ≤ g ∧ ∀ ⦃k k'⦄, ∀ (hk : k' ≤ k),
      k' ≤ k - g → Guard (cutMap c h ((s.root r).tailTr hk)) := by
  obtain ⟨g, hg, hgw⟩ := hb.guard_wide r c h
  let E := (show Monotone (fun l => l + g) from fun _ _ i => add_le_add i le_rfl).functor.op
  let α : E ⟶ 𝟭 _ :=
    { app := fun l => (homOfLE (le_add_of_nonneg_right hg)).op
      naturality := by intros; subsingleton }
  refine ⟨g, hg, fun k k' hk hk' => guard_cut_limit c h α ((s.root r).bandsTrPro hk) ?_⟩
  intro l
  have hl : l.unop ≤ l.unop + g := le_add_of_nonneg_right hg
  change Guard (cutMap c h (whiskerRight ((s.root r).tr (le_refl k) hl) Pro.const ≫
    whiskerRight ((s.root r).tr hk (le_refl l.unop)) Pro.const))
  rw [← whiskerRight_comp, (s.root r).tr_tr]
  exact guard_cut_whisker _ _ _ (hgw hk hl hk' (by simp))

lemma Basic.subdivision_impl (h : s.Basic) :
    Subdivision (X ⋙ Band.laurFunctor C) := by
  refine Subdivision.of_fixed fun r => ?_
  let d := s.root r
  refine Subdivision.transport ?_ d.laurIso
  have epi : EpicShrink (d.tails ⋙ colim) :=
    (EpicShrink.of_pointwise (X := d.tails)
      (fun k => (h.epic_tail r k.unop).post Ind.yoneda)).post colim
  constructor
  · intro A ha
    exact colim.map_isZero ((Functor.isZero_iff _).mpr fun k =>
      Ind.yoneda.map_isZero (h.empty_tail ⟨_, A.property.1⟩ ha k.unop))
  · intro c hc
    obtain ⟨g, hg, hgw⟩ := h.guard_tail r c hc
    let E := (show Monotone (fun l => l - g) from fun _ _ i => sub_le_sub i le_rfl).functor.op
    let α : 𝟭 _ ⟶ E :=
      { app := fun k => (homOfLE (sub_le_self k.unop hg)).op
        naturality := by intros; subsingleton }
    have guard : Guard (𝟙 (cutSquare c hc (d.tails ⋙ colim))) :=
      guard_cut_id_colimit c hc α fun k =>
        guard_cut_whisker c hc Ind.yoneda (hgw (sub_le_self k.unop hg) le_rfl)
    refine guard.pullback (epi (cut c hc).f₁₂ ?_ ?_)
    · rfl
    · rfl

lemma Basic.shrink_impl (h : s.Basic) :
    AcyclicShrink (X ⋙ Band.laurFunctor C) :=
  AcyclicShrink.of_fixed fun r =>
    ((AcyclicShrink.of_pointwise (X := (s.root r).tails)
      (fun k => (h.shrink_tail r k.unop).post Ind.yoneda)).post colim).transport
      (s.root r).laurIso

lemma Insert.insert_impl (h : s.Insert ℓ bw) :
    AcyclicInsert (X ⋙ Band.laurFunctor C) ℓ bw :=
  AcyclicInsert.of_fixed fun r =>
    ((AcyclicInsert.of_pointwise (X := (s.root r).tails)
      (fun k => (h.insert_tail r k.unop).post Ind.yoneda)).post colim).transport
      (s.root r).laurIso

end Tail.RootStrict
end BSD.P4

end
end

/-!
# Positive tail germ of a band

The germ (double-pro) is the kernel of the comparison duplicating
the inner pro level in the Laurent object.

We obtain all functoriality and projection formulas via two exact
sequences: compare first on a fixed tail (the kernel is just the
germ by compatibility of bands); then take the increasing union.
-/

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory CategoryTheory.Functor Limits Opposite

namespace BSD.P4.Wide.Band

open SharedCat

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (X : Band C)

def posGerm : Pro (Pro C) :=
  limit (X.tailsPro ⋙ Pro.const)

def posπ (k : ℝ) : X.posGerm ⟶ Pro.const.obj (X.tailPro k) :=
  limit.π _ (op k)

@[reassoc]
lemma posπ_tr {k l : ℝ} (h : l ≤ k) :
    X.posπ k ≫ Pro.const.map (X.tailTrPro h) = X.posπ l :=
  limit.w (X.tailsPro ⋙ Pro.const) (homOfLE h).op

attribute [local instance] IsFiltered.isConnected


set_option backward.isDefEq.respectTransparency false

lemma isSES_posπ (k : ℝ) :
    IsSES (X.posπ k) (Pro.dup.app (X.tailPro k)) := by
  let L := (Initial.isLimitWhiskerEquiv (startAt k) _).symm
    (limit.isLimit (X.tailsPro ⋙ Pro.const))
  let T := (Initial.isLimitWhiskerEquiv (startAt k) _).symm
    (limit.isLimit (X.tailDiagram k ⋙ Pro.const))
  let R := (Pro.map Pro.const).mapCone ((limit.cone (X.tailDiagram k ⋙ Pro.const)).whisker (startAt k))
  refine IsSES.of_isLimit L (isLimitConstCone _ _) (isLimitOfPreserves (Pro.map Pro.const) T)
    (startπ _ k) ((Functor.const _).map (Pro.dup.app (X.tailPro k)) ≫ R.π) ?_ ?_ ?_
  · intro d
    let l := max k d.unop
    have p : k ≤ l := le_max_left _ _
    change IsSES (Pro.const.map (X.tailTrPro p))
      (Pro.dup.app (X.tailPro k) ≫ (Pro.map Pro.const).map (X.tailπPro k l))
    rw [Pro.dup_map]
    exact ((X.isSES_tailPro p).map Pro.const).of_iso (.refl _) (.refl _)
      (Pro.mapConstIso _ _).symm (by simp) (by simp)
  · intro d
    exact (Category.comp_id _).trans (X.posπ_tr (le_max_left k d.unop)).symm
  · intro d
    exact (Category.id_comp _).symm

instance (k : ℝ) : Mono (X.posπ k) := (X.isSES_posπ k).mono

def posTail (k : ℝ) :
    Ind.yoneda.obj X.posGerm ⟶ (Ind.map Pro.const).obj (X.tail k) :=
  Ind.yoneda.map (X.posπ k) ≫ (Ind.mapConstIso Pro.const (X.tailPro k)).inv

lemma isSES_posTail (k : ℝ) :
    IsSES (X.posTail k) ((Ind.mapNatTrans Pro.dup).app (X.tail k)) := by
  refine ((X.isSES_posπ k).map Ind.yoneda).of_iso (.refl _)
    (Ind.mapConstIso Pro.const (X.tailPro k)).symm
    (Ind.mapConstIso (Pro.map Pro.const) (X.tailPro k)).symm
    (Category.id_comp _) ?_
  exact (_ ≫= Ind.mapNatTrans_yoneda Pro.dup (X.tailPro k)).trans (Iso.inv_hom_id_assoc ..)

def germTails :
    (Functor.const _).obj (Ind.yoneda.obj X.posGerm) ⟶ X.tails ⋙ Ind.map Pro.const where
  app k := X.posTail k.unop
  naturality k l u := by
    change 𝟙 _ ≫ _ = X.posTail k.unop ≫
      (Ind.map Pro.const).map (Ind.yoneda.map (X.tailTrPro u.unop.le))
    rw [Category.id_comp, posTail, posTail, Category.assoc,
      ← Ind.mapConstIso_inv_naturality, ← Ind.yoneda.map_comp_assoc, posπ_tr]

def posLaur :
    Ind.yoneda.obj X.posGerm ⟶ (Ind.map Pro.const).obj X.laur :=
  (isColimitConstCocone _ _).desc
    ((Cocone.precompose X.germTails).obj ((Ind.map Pro.const).mapCocone X.ipLaurCocone))

lemma posTail_laur (k : ℝ) :
    X.posTail k ≫ (Ind.map Pro.const).map (X.tailι k) = X.posLaur := by
  let c := (Cocone.precompose X.germTails).obj ((Ind.map Pro.const).mapCocone X.ipLaurCocone)
  exact ((isColimitConstCocone _ _).fac c (op k)).symm.trans (Category.id_comp _)

lemma isSES_posLaur :
    IsSES X.posLaur ((Ind.mapNatTrans Pro.dup).app X.laur) := by
  refine IsSES.of_isColimit (isColimitConstCocone _ _)
    (isColimitOfPreserves (Ind.map Pro.const) X.isColimitLaur)
    (isColimitOfPreserves (Ind.map (Pro.map Pro.const)) X.isColimitLaur)
    X.germTails (whiskerLeft X.tails (Ind.mapNatTrans Pro.dup))
    (fun k => X.isSES_posTail k.unop)
    (fun k => (Category.id_comp _).trans (X.posTail_laur k.unop).symm)
    (fun k => (Ind.mapNatTrans Pro.dup).naturality (X.tailι k.unop))

instance : Mono X.posLaur := X.isSES_posLaur.mono

namespace Hom

variable {X} {Y : Band C} (m : X ⟶ Y)

def posMap : X.posGerm ⟶ Y.posGerm :=
  Ind.yoneda.preimage
    (Y.isSES_posLaur.lift (X.posLaur ≫ (Ind.map Pro.const).map m.laurMap) (by
      rw [Category.assoc, (Ind.mapNatTrans Pro.dup).naturality, X.isSES_posLaur.zero_assoc,
        zero_comp]))

@[reassoc]
lemma posMap_laur :
    Ind.yoneda.map m.posMap ≫ Y.posLaur = X.posLaur ≫ (Ind.map Pro.const).map m.laurMap := by
  rw [posMap, Ind.yoneda.map_preimage, Y.isSES_posLaur.lift_f]

variable {k k' : ℝ}

lemma posMap_tail (h : m.Allows k k') :
    Ind.yoneda.map m.posMap ≫ Y.posTail k' =
    X.posTail k ≫ (Ind.map Pro.const).map (m.tailMap h) := by
  rw [← cancel_mono ((Ind.map Pro.const).map (Y.tailι k')), Category.assoc, Category.assoc,
    posTail_laur, posMap_laur, ← (Ind.map Pro.const).map_comp, ← m.tailι_map h,
    (Ind.map Pro.const).map_comp, ← Category.assoc, posTail_laur]

lemma posMap_π (h : m.Allows k k') (b : X.tailPro k ⟶ Y.tailPro k')
    (e : Ind.yoneda.map b = m.tailMap h) :
    m.posMap ≫ Y.posπ k' = X.posπ k ≫ Pro.const.map b := by
  apply Ind.yoneda.map_injective
  rw [Ind.yoneda.map_comp, Ind.yoneda.map_comp,
    ← cancel_mono (Ind.mapConstIso Pro.const (Y.tailPro k')).inv, Category.assoc, Category.assoc,
    Ind.mapConstIso_inv_naturality, e, ← Category.assoc _ (Ind.mapConstIso _ _).inv]
  exact m.posMap_tail h

end Hom

def posFunctor : Band C ⥤ Pro (Pro C) where
  obj X := X.posGerm
  map f := f.posMap
  map_id X := by
    apply Ind.yoneda.map_injective
    rw [← cancel_mono X.posLaur, Hom.posMap_laur, Hom.laurMap_id, (Ind.map Pro.const).map_id,
      Category.comp_id, Ind.yoneda.map_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply Ind.yoneda.map_injective
    rw [← cancel_mono Z.posLaur, Hom.posMap_laur, Hom.laurMap_comp, (Ind.map Pro.const).map_comp,
      Ind.yoneda.map_comp, Category.assoc, Hom.posMap_laur, Hom.posMap_laur_assoc]

lemma isZero_tailsPro : IsZero (limit X.tailsPro) := by
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  rintro ⟨k⟩
  rw [Category.id_comp, zero_comp]
  apply limit.hom_ext
  rintro ⟨l⟩
  rw [zero_comp]
  have h : k ≤ max k l := le_max_left _ _
  have g : l ≤ max k l := le_max_right _ _
  rw [← limit.w X.tailsPro (homOfLE h).op, Category.assoc]
  change _ ≫ X.tailTrPro h ≫ X.tailπPro k l = 0
  rw [← X.tailπPro_tr k g, (X.isSES_tailPro h).zero_assoc, zero_comp, comp_zero]

/-! ### Model on log depth -/

open Tail Filter

def clock : ℝᵒᵖ ⥤ ℝᵒᵖ :=
  (show Monotone Real.exp from Real.exp_monotone).functor.op

instance : clock.Initial :=
  initial_depth _ fun x =>
    let ⟨h, p⟩ := (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop x)).exists
    ⟨op h, p⟩

def posModel : Model X.posGerm where
  sys := Sys.q.obj (clock ⋙ X.tailsPro)
  iso := Initial.limitIso clock (X.tailsPro ⋙ Pro.const)
  good := by
    constructor
    · rw [Sys.strict_iff]
      exact .of_forall fun _ _ p => (X.isSES_tailPro (Real.exp_le_exp.mpr p)).mono
    · rw [Sys.complete_iff]
      exact X.isZero_tailsPro.of_iso (Initial.limitIso clock _)

lemma posModel_π (h : ℝ) :
    X.posModel.π h = X.posπ (Real.exp h) :=
  limit.pre_π (X.tailsPro ⋙ Pro.const) clock (op h)

lemma Hom.posMap_delay {X Y : Band C} (m : X ⟶ Y) (d : ℝ)
    (ha : ∀ᶠ h in atTop, m.Allows (Real.exp h) (Real.exp (h+d))) :
    Model.Delay X.posModel Y.posModel m.posMap d := by
  classical
  let r (h) : X.tailPro (Real.exp h) ⟶ Y.tailPro (Real.exp (h+d)) :=
    if a : m.Allows (Real.exp h) (Real.exp (h+d))
    then Ind.yoneda.preimage (m.tailMap a) else 0
  have e (h) (a : m.Allows (Real.exp h) (Real.exp (h+d))) :
      Ind.yoneda.map (r h) = m.tailMap a := by
    rw [show r h = _ from _root_.dite_eq_left a]
    exact Ind.yoneda.map_preimage _
  refine Model.lifts_of_level r ?_ ?_
  · filter_upwards [eventually_forall_ge_atTop.mpr ha] with h ah k p
    have u := Real.exp_le_exp.mpr p
    have v := Real.exp_le_exp.mpr (add_le_add p (le_refl d))
    change X.tailTrPro u ≫ r h = r k ≫ Y.tailTrPro v
    apply Ind.yoneda.map_injective
    rw [Ind.yoneda.map_comp, Ind.yoneda.map_comp, e _ (ah _ le_rfl), e _ (ah _ p)]
    exact (m.tr_tailMap ..).trans (m.tailMap_tr ..).symm
  · filter_upwards [ha] with h a
    rw [Model.shift_π, posModel_π, posModel_π]
    exact m.posMap_π a _ (e h a)

end BSD.P4.Wide.Band

namespace BSD.P4.Tail

open SharedCat Wide Filter

variable {C : Type*} [Category* C] [Abelian C]


namespace StrictDiagram

variable {J : Type*} [Category* J] {X : J ⥤ Band C} (d : StrictDiagram X)

def clocked : J ⥤ Tower (Pro C) :=
  d.tower ⋙ (whiskeringLeft _ _ _).obj Band.clock

def pos : J ⥤ Sys (Pro C) :=
  d.clocked ⋙ Sys.q

set_option backward.isDefEq.respectTransparency false in
lemma tracks {i j} (f : i ⟶ j) :
    Model.Tracks (X.obj i).posModel (X.obj j).posModel (X.map f).posMap (d.pos.map f) := by
  rw [Model.Tracks, ← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  change _ ≫ Sys.run.map (Sys.q.map (d.clocked.map f)) = _
  rw [Sys.run_q_map]
  apply Sys.ext_π (X := (X.obj j).posModel.sys)
  refine .of_forall fun h => ?_
  have k : Sys.towerRun.map (d.clocked.map f) ≫ (X.obj j).posModel.sys.π h =
      (X.obj i).posModel.sys.π h ≫ Pro.const.map ((d.tail (Real.exp h)).map f) :=
    limMap_π (whiskerRight (d.clocked.map f) Pro.const) (op h)
  rw [Category.assoc, k, ← Category.assoc, Category.assoc (X.map f).posMap]
  rw [← Model.π, ← Model.π, Band.posModel_π, Band.posModel_π]
  exact ((X.map f).posMap_π _ _ (d.yoneda_map_tail _ f)).symm

def posIso : d.pos ⋙ Sys.run ≅ X ⋙ Band.posFunctor :=
  NatIso.ofComponents (fun i => (X.obj i).posModel.iso) (fun f => d.tracks f)

end StrictDiagram
end BSD.P4.Tail

end
end

/-!
# The positive tail system meets the filtered vanishing hypotheses
-/

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Opposite Filter

namespace BSD.P4.Tail

open SharedCat P3.Stars Wide

variable {C : Type*} [Category* C] [Abelian C]

namespace StrictDiagram

variable {J : Type*} [Category* J] {X : J ⥤ Band C} (d : StrictDiagram X)

def tailπ (k l : ℝ) : d.tail k ⟶ d.band k l ⋙ Pro.const where
  app i := (X.obj i).tailπPro k l
  naturality _ _ f := limMap_π ((d.bandsPro k).map f) (op l)

end StrictDiagram

namespace RootStrict

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
  {X : Subtype p ⥤ Band C}

def filtered (s : RootStrict X) : Filtered (X ⋙ Band.posFunctor) where
  root r := (s.root r).pos
  good _ A := (X.obj ⟨_, A.property.1⟩).posModel.good
  iso r := (s.root r).posIso

lemma filtered_speed (s : RootStrict X) (h : BandSpeed X) : s.filtered.Speed :=
  fun _ _ f d e ne hd he => (X.map f).posMap_delay e (h f d e ne hd he)

variable [LinearOrder ι] {s : RootStrict X} {ℓ : ℝ} {bw : ι → ℝ}

lemma filtered_insert (h : s.Insert ℓ bw) : s.filtered.Insert ℓ bw := by
  intro r
  refine tower_insert (s.root r).clocked fun t => ?_
  exact ⟨_, (s.root r).tailπ (Real.exp t) (Real.exp (t + 1)),
    fun A => ((atRoot X r).obj A).isSES_tailPro
      (Real.exp_monotone (le_add_of_nonneg_right zero_le_one)), (h r _ _).post Pro.const⟩

lemma filtered_basic (h : s.Basic) : s.filtered.Basic where
  epic r :=
    (EpicShrink.of_pointwise (X := (s.root r).clocked)
      (fun _ => h.epic_tail r _)).post Sys.q
  shrink r :=
    (AcyclicShrink.of_pointwise (X := (s.root r).clocked)
      (fun _ => h.shrink_tail r _)).post Sys.q
  empty r A ha := Sys.q.map_isZero ((Functor.isZero_iff _).mpr fun _ =>
    h.empty_tail ⟨_, A.property.1⟩ ha _)
  guard r c hc d hd := by
    refine tower_guard (s.root r).clocked c hc hd.le ?_
    obtain ⟨g, _, hg⟩ := h.guard_tail r c hc
    have he : ∀ᶠ t : ℝ in atTop, Real.exp t ≤ Real.exp (t + d) - g := by
      have k := Real.tendsto_exp_atTop.atTop_mul_const
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd))
      filter_upwards [k.eventually (eventually_ge_atTop g)] with t ht
      rw [Real.exp_add, le_sub_comm]
      simpa [mul_sub] using ht
    exact he.mono fun _ hi => hg (Real.exp_monotone (le_add_of_nonneg_right hd.le)) hi

end RootStrict
end BSD.P4.Tail

end
end

end OAI.NumberTheory.BirchSwinnertonDyer
