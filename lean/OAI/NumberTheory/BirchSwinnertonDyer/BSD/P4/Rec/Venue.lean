module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Megaphone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Refrain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticAccessor

/-! # Simultaneous residue scanning on evaluated sites -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec
open Rect Rope P3.Paired Shore SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C]

/-- Any common site and evaluation into abelian coefficients. -/
structure Venue (C : Type*) [Category.{1} C] [Abelian C] where
  B : Basin
  Y : Primary
  p : Site
  y : p.Admits Y
  J : Air B.R ⥤ C
  add : J.Additive

attribute [instance] Venue.add

namespace Venue

attribute [local instance_reducible] IP.const PIP.const

variable (E : Venue C)

abbrev S : Set Nat.Primes := E.p.S
abbrev weak := Air.lee E.J
abbrev ice := glaze E.weak
abbrev x := E.B.enter E.p.guard E.y.good
abbrev X := E.B.lane E.Y
abbrev spring := Rec.spring E.weak E.S
abbrev L := E.B.refrain E.Y
abbrev tube := E.B.bundle E.J E.y
abbrev raw := E.B.raw E.J E.y
abbrev ghost := E.B.ghost E.J E.y
abbrev read := E.ghost.see

/-- Applying Rope to meromorphic stars gives exactly the pipe. -/
@[instance_reducible] def blue : World (program P₀) (PIP C) where
  sys := (E.B.rrope E.p.guard E.y.good).map E.spring
  law := E.B.expand _ _ E.spring
  F := E.B.wrapX E.J E.y
  X := E.x.map E.spring
  line := (E.B.rlines E.p.guard E.y.good).map E.spring
  realizes := E.B.expand_realizes _ _ _
  x := (pipeSlots E.weak E.x).sum
  ok := program_correct _ (E.B.pipe_epic E.weak _ _)

lemma blue_q :
    E.blue.q = E.B.qPipe E.weak E.p.guard E.y.good := rfl

open P3.Stars

lemma read_wave (s : E.B.Rim) (i) :
    E.read s i = E.B.back.wave E.weak E.S E.Y (E.B.rim_here s) i := by
  exact E.B.ghost_see ..

/-- Sparse simultaneous reading on the wide rim. -/
@[instance_reducible] def horn (s : E.B.Rim) :
    Flange ((E.B.rimX E.J E.y).obj s) where
  panel := E.raw.panel (E.B.play E.p s)
  read := E.read s
  proj {i _} h := (E.ghost.packet s i.lo).narrow le_rfl h
  sparse := E.ghost.sparse s
  bare i := by
    simp only [E.read_wave]
    exact E.B.back.wave_bare E.weak E.S E.Y (E.B.rim_here s) i

abbrev vod := E.B.rimX E.J E.y
abbrev peak := E.B.play E.p
abbrev coast (s : E.B.Rim) := E.B.buoy E.Y (E.B.bay s)
abbrev pilot (s : E.B.Rim) := E.B.buoyPilot E.Y (E.B.bay s)

attribute [local instance_reducible] Pro.const Lens.nominal P2.Box.base

lemma calibrated (s) :
    Calibrated (J:=E.weak) (S:=E.S) (X:=(Calm.carry E.B.R).obj (E.coast s)) (E.horn s) (E.pilot s) := by
  intro i
  refine ⟨(mist E.weak).mapIso (E.B.back.mic E.Y (E.B.rim_here s) i),?_⟩
  change E.read s i ≫ _ = _
  rw [E.read_wave]
  exact E.B.back.wave_mic E.weak E.S E.Y _ i

variable {s t : E.B.Rim} {a b : ℝ}

lemma horn_tail (s a) : (E.horn s).hose a = E.ghost.tail s a := rfl

lemma hose_go (h : Flow (E.peak s) (E.peak t) a b) :
    (E.horn s).hose a ≫ E.raw.eMove.go h =
      E.vod.map (homOfLE (show s ≤ t from h.le)) ≫ (E.horn t).hose b := by
  apply (E.raw.E _).ext
  intro J j
  obtain ⟨I,i,g⟩ := h.lift j
  rw [assoc,E.raw.eMove.get h j i g,horn_tail,E.ghost.tail_get_assoc,assoc,horn_tail,
    E.ghost.tail_get]
  exact E.ghost.turn (s:=s) (t:=t) g

open Filter

abbrev wakeScan (s : E.B.Rim) := (E.horn s).scan 0
abbrev rimMap (h : s ≤ t) := Pro.const.map (E.vod.map (homOfLE h))
abbrev moon := E.B.plays E.p ⋙ E.raw.k

lemma link_rim (h : s ≤ t) (g : (E.wakeScan s).Mobile (E.wakeScan t) (E.rimMap h)) :
    (E.wakeScan s).Link (E.wakeScan t) (E.rimMap h) (E.moon.map (homOfLE h)) := by
  obtain ⟨a,ha,h'⟩ := ((eventually_ge_atTop 0).and (eventually_thin (E.peak s))).exists
  obtain ⟨b,hb,v⟩ := ((eventually_ge_atTop 0).and
    (eventually_flow (show (E.peak s).val ≤ (E.peak t).val from h) h')).exists
  obtain ⟨_,_,_,g⟩ := g
  refine Flange.link (E.horn s) (E.horn t) g ha hb (E.raw.EvGo v) ?_
    (E.raw.k_map_inc (homOfLE h) v)
  change Pro.const.map (E.vod.map _) ≫ Pro.const.map ((E.horn t).hose b) =
    Pro.const.map ((E.horn s).hose a) ≫ Pro.const.map _
  rw [← Functor.map_comp, ← Functor.map_comp, E.hose_go v]

lemma through_pass {z d D} (hd : d ≤ D) (hz : 0 ≤ z)
    (h : s ≤ t)
    (up : ∀ i : Slab, z + max 0 D ≤ i.lo →
      Pass s t ⟨i.lo-D,i.hi-d⟩ i) :
    (E.wakeScan s).Gain (E.wakeScan t) (E.rimMap h) (z + max 0 D) d D := by
  refine Flange.gain (E.horn s) (E.horn t) hd
    (by linarith [le_max_right (0:ℝ) D]) (by linarith [le_max_left (0:ℝ) D]) _
    (fun i hi _ => ⟨_,(E.ghost.turn (s:=s) (t:=t) (up i hi)).symm⟩)

end Venue

namespace Flange

variable {X Y : IP C} (F : Flange X) (G : Flange Y)

lemma tail_max (a b) : (F.scan a).tail (max a b) = (F.scan a).tail b := by
  have h : (F.scan a).tail a = 𝟙 _ := F.panel.trim_self a
  rw [← Trim.meet, h, id_comp]

lemma exact_of_gain {a} {f}
    (h : (F.scan a).Gain (G.scan a) f a 0 0) : (F.scan a).Exact (G.scan a) f := fun _ => {
  le := le_rfl
  band := by
    intro u v _ k Z x
    simpa only [Trim.band, sub_zero, tail_max] using
      h.band (le_max_left a u) (max_le_max_left _ k) x
  tail := by
    intro u _ Z x
    simpa only [sub_zero, tail_max] using h.tail (le_max_left a u) x
}

lemma exact {f : X ⟶ Y} (a)
    (g : ∀ i, ∃ r, f ≫ G.read i = F.read i ≫ r) :
    (F.scan a).Exact (G.scan a) (Pro.const.map f) := by
  refine exact_of_gain F G (F.gain G le_rfl (by simp) le_rfl _ ?_)
  intro i _ _
  rw [sub_zero, sub_zero]
  exact g i

end Flange

lemma Calibrated.exact {R : P2.Realization} {J : Fog R ⥤ C} {S : Set Nat.Primes}
    {X Y : Calm R} {p : X.QPilot} {t : Y.QPilot}
    {F : Flange (X.mer J S)} {G : Flange (Y.mer J S)}
    (x : Calibrated F p) (y : Calibrated G t)
    {f : X ⟶ Y} (h : Calm.Legal p t f) (k : f.carry.In S) (a : ℝ) :
    (F.scan a).Exact (G.scan a) (Pro.const.map (k.merMap J)) :=
  F.exact_of_gain G (x.gain y h k le_rfl le_rfl)

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
