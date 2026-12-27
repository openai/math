module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Bulb

/-! # Concrete residue stack -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Basin

open Rec P3.Paired Rect Shore Log

variable (B : Basin) (Y : Primary)

lemma neg_lane {n} (hn : n ≤ 0) : IsZero (B.lane Y n) :=
  (Calm.carry _).map_isZero (B.hub_zero D₀ Y _ hn)

/-- All interval panels, plus horizontal padding. -/
@[instance_reducible]
def refrain : Loom r₀ (B.lane Y) where
  lamp := B.pool.J Y
  pilot := B.lanePilot Y
  service := (B.chorus Y).fair.service
  mute {n} h s t := by
    rw [IsZero.iff_id_eq_zero]
    apply B.R.W.extend.map_injective
    rw [B.R.W.extend.map_id, B.R.W.extend.map_zero, ← IsZero.iff_id_eq_zero]
    rcases le_total s t with l | l
    · exact B.zeroHubSlot D₀ Y l h
    · exact (deckWing (B.lanePilot Y n)).panel.empty (I:=⟨s,t⟩) l

local notation "L" => (B.refrain Y)
local notation "R" => Loom.stack L
local notation "X" => (B.lane Y)
local notation "panel" => sheet (B.lanePilot Y 1)

def flash (I : Slab) : (R).J ⟶ (panel).K I :=
  if h : I.lo ≤ I.hi then (small B.R).map (B.kindle Y h) else 0

def shade : (panel).K iris ⟶ (R).J :=
  (small B.R).map (B.snuff Y)

variable {I J : Slab}

lemma flash_eq (h : I.lo ≤ I.hi) :
    B.flash Y I = (small B.R).map (B.kindle Y h) :=
  dite_eq_left h

@[reassoc] lemma flash_shade :
    B.flash Y iris ≫ B.shade Y = 𝟙 _ := by
  rw [flash_eq _ _ iris_lt.le, shade, ← Functor.map_comp, kindle_snuff, (small B.R).map_id]
  rfl

@[reassoc] lemma flash_proj (l : I ≤ J) :
    B.flash Y I ≫ (panel).proj l = B.flash Y J := by
  rcases le_total J.lo J.hi with h | h
  · have ep : (panel).proj l =
        (small B.R).map ((B.lanePilot Y 1).chart.proj (Wing.back l h) h l.1 l.2) :=
      congrArg (small B.R).map ((deckWing (B.lanePilot Y 1)).proj_eq l h)
    rw [ep, flash_eq _ _ (Wing.back l h), ← Functor.map_comp,
      kindle_proj _ _ _ h l, flash_eq _ _ h]
  · exact ((panel).empty h).eq_of_tgt ..

attribute [local instance_reducible] Lens.nominal P2.Box.base
private lemma kinder (h : I.lo ≤ I.hi) :
    B.kindle Y h =
      (Raw.baseChange B.R.W.aqΛ).map
        (B.lightUp Y I ≫ (B.canopy.gaugeQ Y B.bow_here I).hom ≫ (B.legal_draw Y).map h) := by
  erw [kindle, nock_hom, Calm.Legal.dmap_eq, ← Rect.Backdrop.map_gaugeQ, ← Functor.map_comp,
    ← Functor.map_comp]

private lemma snuffer :
    B.snuff Y =
      (Raw.baseChange B.R.W.aqΛ).map ((B.legal_loose Y).map iris_lt.le ≫
        (B.canopy.gaugeQ Y B.bow_here iris).inv ≫ B.wick Y) := by
  let h := iris_lt.le
  have e : (B.nock Y h).inv = (B.legal_loose Y).dmap h ≫
      (B.canopy.gauge Y B.bow_here iris).inv := rfl
  have g : (Raw.baseChange B.R.W.aqΛ).map (B.canopy.gaugeQ Y B.bow_here iris).inv =
      (B.canopy.gauge Y B.bow_here iris).inv :=
    eqToHom_map _ (B.canopy.gaugeQ_eq Y B.bow_here iris).symm
  erw [snuff, e, assoc, Calm.Legal.dmap_eq, ← g, ← Functor.map_comp, ← Functor.map_comp]

lemma potent_shade : (B.shade Y).Potent := by
  erw [shade, snuffer]
  exact Proj.Hom.potent_viaΛ
    («X» := (B.lane Y 1).step iris.lo iris.hi)
    (Y := B.pool.J Y) _ _

lemma potent_flash (I) : (B.flash Y I).Potent := by
  unfold flash
  split
  · erw [kinder]
    exact Proj.Hom.potent_viaΛ
      («X» := B.pool.J Y)
      (Y := (B.lane Y 1).step I.lo I.hi) _ _
  · exact .zero (B.potent_shade Y).target ((L).charge_raise _ _ |>.potent _).source

/-! ## Positive lane one -/

def vane (s) : (panel).K ⟨r₀.ν,s⟩ ⟶ ((R).slot s).term 1 :=
  (L).raise r₀.ν s 1 ≫ (((R).slot s).sum 1).inr

def phase (s) : (R).J ⟶ ((R).slot s).term 1 :=
  B.flash Y ⟨r₀.ν,s⟩ ≫ B.vane Y s

/-- Positive-frequency cycles. -/
def spark (s) : (R).J ⟶ ((R).slot s).term 1 :=
  (R).plant s + B.phase Y s

@[reassoc] lemma vane_lieπ (s) :
    B.vane Y s ≫ (R).lieπ s = 0 := by
  simp [vane, Stack.lieπ, πecho]

lemma potent_vane (s) : (B.vane Y s).Potent :=
  ((L).charge_raise _ _ |>.potent _).comp (((L).easy_slot s).sum.inr.potent _)

lemma potent_spark (s) : (B.spark Y s).Potent :=
  (((L).whole_lie s).potent.comp (((L).easy_slot s).echo.potent 0)).add
    ((B.potent_flash Y _).comp (B.potent_vane Y _))

@[reassoc] lemma spark_lieπ (s) :
    B.spark Y s ≫ (R).lieπ s = 𝟙 _ := by
  rw [spark, add_comp, Stack.plant_lieπ, phase, assoc, vane_lieπ, comp_zero, add_zero]

/-- Singleton reading formula. -/
def peep (t a s) :
    (fog B.R).obj ((X 1).Γ t a) ⟶ ((R).slot s).term 1 :=
  glance (B.lanePilot Y 1) iris t a ≫ B.shade Y ≫ (R).plant s +
  glance (B.lanePilot Y 1) ⟨r₀.ν,s⟩ t a ≫ B.vane Y s

@[reassoc] lemma peep_lieπ (t a s) :
    B.peep Y t a s ≫ (R).lieπ s =
      glance (B.lanePilot Y 1) iris t a ≫ B.shade Y := by
  rw [peep, add_comp, assoc, assoc, Stack.plant_lieπ, assoc, vane_lieπ, comp_id,
    comp_zero, add_zero]

lemma peep_low {t : ℝ} (h : t ≤ r₀.φ) (a s) :
    B.peep Y t a s = 0 := by
  have h' : t ≤ r₀.ν := by radii₀
  rw [peep, glance_low _ (i := iris) h, glance_low _ (i := ⟨r₀.ν,s⟩) h',
    zero_comp, zero_comp, zero_add]

variable {s u : ℝ}

/-- The component in the last band. -/
def tipCut (u s) : ((R).slot s).term 1 ⟶ (panel).K ⟨u,s⟩ :=
  (((R).slot s).sum 1).snd ≫ (L).cut u s 1

@[reassoc] lemma plant_tip (u s) :
    (R).plant s ≫ B.tipCut Y u s = 0 := by
  simp [tipCut, Stack.plant, echo]

@[reassoc] lemma vane_tip (l : r₀.ν ≤ u) (s) :
    B.vane Y s ≫ B.tipCut Y u s =
      (panel).proj (show (⟨r₀.ν,s⟩ : Slab) ≤ ⟨u,s⟩ from ⟨l,le_rfl⟩) := by
  rw [vane, tipCut, assoc, BinaryBicone.inr_snd_assoc, Loom.raise, Loom.cut, Cuff.enter_exit]
  · exact (panel).move_down _
  · exact le_sup_left

@[reassoc] lemma spark_tip (l : r₀.ν ≤ u) (s) :
    B.spark Y s ≫ B.tipCut Y u s = B.flash Y ⟨u,s⟩ := by
  rw [spark, phase, add_comp, plant_tip, zero_add, assoc, vane_tip _ _ l, flash_proj]

@[reassoc] lemma peep_tip (l : r₀.ν ≤ u) (t a s) :
    B.peep Y t a s ≫ B.tipCut Y u s = glance (B.lanePilot Y 1) ⟨u,s⟩ t a := by
  simp [peep, plant_tip, vane_tip _ _ l, glance_proj]

/-- The arithmetic residue output plus the reading formulas for low
outputs, singleton and activation. -/
structure Song where
  motif : Motif (B.refrain Y) (B.pair Y).blocks
  fullChord : B.Chord Y (((B.refrain Y).stack.slot r₀.ell).term)
  low (t p i) : motif.F t p r₀.ell i = fullChord.line t p i
  one (t p) (s : ℝ) : ((waves (B.lane Y) t p).sum 1).inr ≫ motif.F t p s 1 =
    B.peep Y t (p 1) s
  zeta (s : ℝ) : motif.reactor.zeta s = B.spark Y s

namespace Song
variable {B Y} (g : B.Song Y)

def chord : B.Chord Y (((B.refrain Y).stack.slot r₀.a).term) where
  post j i := g.fullChord.post j i ≫ (B.refrain Y).stack.slide r₀.ell r₀.a i
  cost j := (g.fullChord.cost j).then0 ((B.refrain Y).charge_slide ..)

/-- Through the three routes. -/
lemma feed_low (t p i b) :
    (waves (B.lane Y) t p).feed b i ≫ g.motif.F t p r₀.a i =
      ∑ j, shot (B.aim Y j b i) (B.destPilot Y j i) sounder t (p _) ≫ g.chord.post j i := by
  rw [← g.motif.trunc t p (show r₀.a ≤ r₀.ell by radii₀) i, low, ← assoc, Chord.feed_line]
  simp only [sum_comp, assoc, chord]

lemma zeta_tip (l : r₀.ν ≤ u) (s) :
    g.motif.reactor.zeta s ≫ B.tipCut Y u s = B.flash Y ⟨u,s⟩ := by
  rw [zeta, spark_tip _ _ l]

end Song
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
