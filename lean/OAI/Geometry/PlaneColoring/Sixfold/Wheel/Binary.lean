module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Gap
import OAI.Geometry.PlaneColoring.Sixfold.World.WheelPolar
import OAI.Geometry.PlaneColoring.Cover.BeamTangents
import OAI.Geometry.PlaneColoring.Fan.Directions

/-!
# Bin selector for binary beams and residues
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

open Filter _root_.Topology
open scoped InnerProductSpace

structure BeamPair (a b : Color) (d : D) : Prop where
  ya : T.f.InBin d.gap (T.H.Tangent T.x a)
  yb : T.f.InBin d.gap.opp (T.H.Tangent T.x b)
  ha : T.H.Tame T.x b → T.f.InBin d.gap (T.H.ThroughTangent T.x a)
  hb : T.H.Tame T.x a → T.f.InBin d.gap.opp (T.H.ThroughTangent T.x b)
  res : ({a,b} : Palette) ∈ T.world.r → ∀ c ∉ ({a,b} : Palette),
    T.f.InInner d.gap (T.H.ThroughTangent T.x c) →
    ¬ T.f.InInner d.gap.opp (T.H.ThroughTangent T.x c)

variable {T} {a b : Color}

private lemma BeamPair.opp {d} (h : T.BeamPair a b d) (hd : d.ok l) :
    T.BeamPair b a d.opp where
  ya := by rw [← D.gap_opp]; exact h.yb
  yb := by rw [D.gap_opp,hd.opp_opp]; exact h.ya
  ha := by rw [← D.gap_opp]; exact h.hb
  hb := by rw [D.gap_opp,hd.opp_opp]; exact h.ha
  res := by
    rw [D.gap_opp, hd.opp_opp, ← D.gap_opp, Finset.pair_comm b a]
    exact fun hr c hc h1 h2 => h.res hr c hc h2 h1

lemma beamPair_exists (h : T.H.R T.x a b) : ∃ d : D, d.ok l ∧ T.BeamPair a b d := by
  have hs : ({a,b} : Palette).card = 2 := by simp [h.1]
  obtain ⟨s,hs'⟩ := T.world.polar_R h
  obtain ⟨θ,⟨hp,hm⟩,d,g⟩ := (((hs'.filter_mono nhdsWithin_le_nhds).and
    (T.world.eventually_match hs s)).and (T.eventually_gap s)).exists
  obtain ⟨c,e,he,hne,yc,ye,hc,he'⟩ := hm hp
  rw [he] at hp
  obtain ⟨u,hu,hru⟩ := g.ray_mem
  obtain ⟨v,hv,hrv⟩ := g.opp.ray_mem
  rw [← D.gap_opp] at hv
  rw [add_right_comm] at hrv
  have sel : T.BeamPair c e d := {
    ya := ⟨_,hu,yc.congr hru.symm⟩
    yb := ⟨_,hv,ye.congr hrv.symm⟩
    ha := fun ht => ⟨_,hu,(hc ht).congr hru.symm⟩
    hb := fun ht => ⟨_,hv,(he' ht).congr hrv.symm⟩
    res := by
      intro hr z hz h1 h2
      obtain ⟨_,h1,t1⟩ := g.neg h1
      obtain ⟨_,h2,t2⟩ := g.pos h2
      exact hp.no_split hr hz t1 t2 h1 h2
  }
  have cases : (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
    have hc : c ∈ ({a,b} : Palette) := by rw [he]; simp
    have hh : e ∈ ({a,b} : Palette) := by rw [he]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hh
    clear * - hc hh hne
    grind
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,g.ok,sel⟩
  · exact ⟨_,g.ok.opp,sel.opp g.ok⟩
