module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Acoustic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Peel
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Evaluation of arithmetic depth

Specialization at coefficients is a rank-controlled additive
functor, possibly only defined on a wide subcategory of integral
arrows. Then it acts on tapes.
-/

public section
noncomputable section
universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open BSD.Depth BSD.SharedCat
open scoped ERankMetric ENNReal
namespace BSD.P4.Sound
open Depth.RankCat

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [RankCat D]
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]

structure Gauge (D : Type u') [Category.{v'} D] [Preadditive D] [RankCat D]
    (C : Type u) [Category.{v} C] [Abelian C] [LengthInf C] where
  domain (X Y : D) : AddSubgroup (X ⟶ Y)
  id_mem (X) : 𝟙 X ∈ domain X X
  comp_mem {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ domain X Y → g ∈ domain Y Z → f ≫ g ∈ domain X Z
  obj : D → C
  map {X Y} (f : X ⟶ Y) : f ∈ domain X Y → (obj X ⟶ obj Y)
  map_id (X) : map (𝟙 _) (id_mem X) = 𝟙 _
  map_add {X Y} {f g : X ⟶ Y} (a : f ∈ domain X Y) (b : g ∈ domain X Y) :
    map _ ((domain X Y).add_mem a b) = map f a + map g b
  map_comp {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} (a : f ∈ domain X Y) (b : g ∈ domain Y Z) :
    map _ (comp_mem a b) = map f a ≫ map g b
  rank : ∃ c : ℝ, ∀ {X Y} (f : X ⟶ Y) (a : f ∈ domain X Y),
    erk (map f a) ≤ ENNReal.ofReal (c * rk f)

namespace Gauge

variable (E : Gauge D C)

private def addMap (X Y : D) : E.domain X Y →+ (E.obj X ⟶ E.obj Y) :=
  AddMonoidHom.mk' (fun f => E.map f.val f.property) (fun f g => E.map_add f.property g.property)

lemma map_zero (X Y : D) : E.map 0 (E.domain X Y).zero_mem = 0 :=
  (E.addMap X Y).map_zero

lemma congr_map {X Y : D} {f g : X ⟶ Y} (e : f = g) (hf : f ∈ E.domain X Y) :
    E.map f hf = E.map g (e ▸ hf) := by cases e; rfl

private lemma continuous (X Y : D) : Continuous (E.addMap X Y) := by
  refine continuous_of_continuousAt_zero (E.addMap X Y) ?_
  rw [ContinuousAt, AddMonoidHom.map_zero, tendsto_iff_erk]
  simp only [sub_zero]
  obtain ⟨c,hc⟩ := E.rank
  have lim : Tendsto (fun f : E.domain X Y => ENNReal.ofReal (c * ‖f.val‖))
      (𝓝 0) (𝓝 0) := by
    convert ENNReal.tendsto_ofReal ((continuous_subtype_val.norm.tendsto 0).const_mul c)
    simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => bot_le) (fun f => hc f.val f.property)

lemma hasSum {X Y : D} {ι : Type*} {f : ι → (X ⟶ Y)} {g : X ⟶ Y}
    (hf : ∀ i, f i ∈ E.domain X Y) (hg : g ∈ E.domain X Y) (h : HasSum f g) :
    HasSum (fun i => E.map (f i) (hf i)) (E.map g hg) := by
  have h' : HasSum (fun i => (⟨f i,hf i⟩ : E.domain X Y)) ⟨g,hg⟩ := by
    rw [HasSum, tendsto_subtype_rng]
    simpa [HasSum] using h
  exact h'.map (E.addMap X Y) (E.continuous X Y)

variable {T : TameSys D} [T.Law] [T.RankComplete] {r : Regime}

@[expose] def Covers (E : Gauge D C) (T : TameSys D) [T.Law] [T.RankComplete] (r : Regime) :=
  ∀ ⦃X Y : RCat T r⦄ (f : X ⟶ Y) i j, f i j ∈ E.domain _ _

variable (c : E.Covers T r) {X Y Z : RCat T r}

@[expose] def matrix (f : X ⟶ Y) : Mat (X.seq.map E.obj) (Y.seq.map E.obj) :=
  .of (fun i j => E.map (f i j) (c f i j))

lemma echo {I : Type} {A B : I → RCat T r}
    {u : I → ℝ} {m : I → Label} {g : ∀ i, A i ⟶ B i}
    (w : RWt T r u m (fun i => (g i).mat)) :
    Echo u m (fun i => E.matrix c (g i)) := by
  obtain ⟨s,hs⟩ := E.rank
  exact Echo.from_rank w E.obj _ s (fun _ i j => hs _ (c _ i j))

lemma quiet (f : X ⟶ Y) : Quiet (E.matrix c f) := by
  obtain ⟨_,w⟩ := f.rbound
  exact (E.echo c (g := fun _ => f) w).quiet ()

lemma matrix_id (X : RCat T r) : E.matrix c (𝟙 X) = Mat.id _ := by
  ext i j
  change E.map (Mat.id X.seq i j) _ = Mat.id (X.seq.map E.obj) i j
  by_cases h : i = j
  · subst i
    rw [E.congr_map (Mat.id_self (X := X.seq) j), E.map_id, Mat.id_self]
  · rw [E.congr_map (Mat.id_ne h), E.map_zero, Mat.id_ne h]

lemma matrix_add (f g : X ⟶ Y) :
    E.matrix c (f+g) = E.matrix c f + E.matrix c g :=
  Mat.ext fun i j => E.map_add (c f i j) (c g i j)

lemma matrix_hasComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (E.matrix c f).HasComp (E.matrix c g) (E.matrix c (f ≫ g)) := by
  intro i j
  have h := E.hasSum (fun k => E.comp_mem (c f k j) (c g i k))
    (c (f ≫ g) i j) (f.hasSum g i j)
  simp_rw [E.map_comp (c f _ j) (c g i _)] at h
  exact h

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]

@[expose, instance_reducible] def hear : RCat T r ⥤ C where
  obj X := tape (X.seq.map E.obj)
  map f := play _ (E.quiet c f)
  map_id X := (plays_play ..).unique (by rw [E.matrix_id]; exact Plays.id _)
  map_comp f g := (play_play _ _ _ (E.matrix_hasComp c f g)).symm

lemma plays (f : X ⟶ Y) : Plays (E.matrix c f) ((E.hear c).map f) :=
  plays_play ..

@[reassoc] lemma entry (f : X ⟶ Y) (i j) :
    inPin _ j ≫ (E.hear c).map f ≫ outPin _ i = E.map (f i j) (c f i j) :=
  (E.plays c f).entry i j

instance : (E.hear c).Additive where
  map_add {X Y} f g :=
    (E.plays c _).unique (by rw [E.matrix_add]; exact (E.plays c f).add (E.plays c g))

@[expose] def scaleTrans (E' : Gauge D C) (c' : E'.Covers T r)
    (u : ∀ X, E.obj X ⟶ E'.obj X)
    (nat : ∀ {X Y} (f : X ⟶ Y) hf hf',
      E.map f hf ≫ u Y = u X ≫ E'.map f hf') :
    E.hear c ⟶ E'.hear c' where
  app X := scale (S := X.toShape) (fun i => u (X.obj i))
  naturality X Y f := by
    apply ((E.plays c f).sane.comp (sane_scale _)).ext
      ((sane_scale _).comp (E'.plays c' f).sane)
    intro i j
    rw [Category.assoc, scale_pin, E.entry_assoc, Category.assoc, pin_scale_assoc, E'.entry]
    exact nat ..

variable {I : Type} {L : Filter I}

/-- Leakage tends to zero on every rectangle of a fading net. -/
lemma fade {g : I → (X ⟶ Y)} (h : RCat.Fades L g)
    (k l : ℤ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∀ᶠ i in L, leak (X := X.seq.map E.obj) (Y := Y.seq.map E.obj)
      ((E.hear c).map (g i)) k l ≤ ε := by
  obtain ⟨_,w⟩ := h.uniform
  refine ((E.echo c (g := g) w).evaporate ?_ k l e).mono
    (fun i s => (E.plays c (g i)).leak_le (E.quiet c _) s)
  intro y x
  have t : Tendsto (fun i => (⟨_,c (g i) y x⟩ : E.domain _ _)) L (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact h.entry y x
  have b := ((continuous_erk.comp (E.continuous ..)).tendsto _).comp t
  rw [Function.comp_apply, AddMonoidHom.map_zero, erk_zero] at b
  exact b

attribute [local instance] IsFiltered.isConnected in
/-- If a fading net sends an actual generalized element to a
constant, that element on the target side is zero. -/
lemma mute [L.NeBot] {g : I → (X ⟶ Y)} (h : RCat.Fades L g) {A : C}
    (a : A ⟶ (E.hear c).obj X) (b : A ⟶ (E.hear c).obj Y)
    (step : ∀ᶠ i in L, a ≫ (E.hear c).map (g i) = b) : b = 0 := by
  obtain ⟨_,hb⟩ := step.exists
  rw [← hb]
  refine (tapeColimit (X.seq.map E.obj)).pullback_zero_ext (fun k => ?_)
  erw [hb]
  refine below_ext (Y.seq.map E.obj) (fun l => ?_)
  rw [zero_comp, ← erk_eq_zero]
  apply (le_of_forall_gt_imp_ge_of_dense _).antisymm bot_le
  intro ε e
  obtain ⟨i,hi,le⟩ := (step.and (E.fade c h k.unop l e)).exists
  erw [← hi, Category.assoc, Category.assoc, ← pullback.condition_assoc, ← combι_above_assoc]
  exact (erk_comp_le_right ..).trans ((erk_comp_le_right ..).trans le)

end Gauge

/-- Rank contraction hypothesis for arithmetic-to-test passage. -/
@[expose] def RankTest (F : D ⥤ C) : Prop :=
  ∃ c : ℝ, ∀ {X Y} (f : X ⟶ Y), erk (F.map f) ≤ ENNReal.ofReal (c * rk f)

variable (T : TameSys D) [T.Law] [T.RankComplete] (r : Regime)
variable (F : D ⥤ C) [F.Additive] (h : RankTest F)

@[expose] def testGauge : Gauge D C where
  domain _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial
  obj := F.obj
  map f _ := F.map f
  map_id := F.map_id
  map_add _ _ := F.map_add
  map_comp _ _ := F.map_comp ..
  rank := let ⟨c,hc⟩ := h; ⟨c,fun f _ => hc f⟩

lemma test_covers : (testGauge F h).Covers T r := fun _ _ _ _ _ => trivial

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]

/-- A concrete additive evaluation on arithmetic depth. -/
abbrev listen : RCat T r ⥤ C :=
  (testGauge F h).hear (test_covers T r F h)

@[expose] def acousticListen : Acoustic F (listen T r F h) where
  listen _ := Iso.refl _
  plays f := by
    rw [Iso.refl_hom, Iso.refl_inv]
    erw [Category.comp_id, Category.id_comp]
    exact (testGauge F h).plays _ f

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
