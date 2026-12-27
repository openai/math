module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Finale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PatinaTint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Deck.Optic.Repair.Mirror.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Axial

/-! # Matching the corrected maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec.Yardarm
open Rect Shore P3.Paired SharedCat
variable {C : Type*} [Category.{1} C] [Abelian C] (a : Yardarm C)

lemma matches_of_height (h : a.Y.height = a.Z.height)
    (v : a.E.PaneGlass) (w : a.F.PaneGlass) :
    v.mirror.Match w.mirror a.world a.link.map where
  tier := tier_congr h
  patch := by
    rw [assoc,a.link.patch,a.cube]
    exact a.bundle.wk_assoc _
  tap i := a.link.tap _ _ i (a.voltage i)

abbrev dark := ∀ s n, IsZero ((a.F.L.stack.slot s).lane n)

lemma empty (h : a.dark) (i) : IsZero (a.F.repair.cx.X i) := by
  rw [IsZero.iff_id_eq_zero]
  apply a.F.slate.ext
  intro s
  have g := (a.F.L.stack.slot s).term_zero i (h s _) (h s _)
  exact (a.vane.map_isZero g).eq_of_src ..

lemma k (h : a.B.Aligned a.Y a.Z)
    (v : a.E.PaneGlass) (w : a.F.PaneGlass) (i) :
    v.cast.map.f i ≫ a.link.map.f i = a.world.cx.f i ≫ w.cast.map.f i := by
  rcases h with e|g
  · exact congrArg (fun z => z.f i) (a.matches_of_height e v w).map
  · exact (a.empty g i).eq_of_tgt ..

lemma flare (h : a.B.Aligned a.Y a.Z)
    (v : a.E.PaneGlass) (w : a.F.PaneGlass) (i) :
    v.mirror.flare i ≫ a.link.map.f i = a.bundle.X.f (i+1) ≫ w.mirror.flare i := by
  rcases h with e|g
  · rw [← a.cube]; exact (a.matches_of_height e v w).flare i
  · exact (a.empty g i).eq_of_tgt ..

lemma u (s i) :
    a.E.wax.inc s i ≫ a.link.map.f i =
      a.E.ice.map (a.B.bearingDia a.f s i) ≫ a.F.wax.inc s i := by
  change (_ ≫ a.E.repair.into a.E.knife s i) ≫ _ = _
  rw [assoc,a.stages.into]
  exact (a.E.rotate.hom.naturality_assoc _ _).symm

attribute [local instance_reducible] IP.const PIP.const Pro.const

lemma flood (n t p) :
    a.vane.map (a.B.axialLane a.f n t p) ≫ a.F.flood (a.F.X n) t p =
      a.E.flood (a.E.X n) t p ≫ a.world.pair.f n := by
  by_cases x : Support a.E.S p
  · exact a.E.flood_square (a.B.laneCoeff_pays ..)
      ((a.B.enterCoeff a.p.guard a.y.good a.z.good a.f).f n).mem x x
  · rw [Venue.flood, dite_eq_right x, comp_zero, Venue.flood, dite_eq_right x, zero_comp]

@[reassoc] lemma crest (t p i) :
    a.vane.map (a.B.axialDia a.f t p i) ≫ a.F.crest t p i =
      a.E.crest t p i ≫ a.world.cx.f i := by
  rw [Basin.axialDia, Slots.map_dia]
  exact dia_sq (a.E.spraySlots t p) (a.F.spraySlots t p) a.E.drum a.F.drum
    (fun n => a.flood n t (p n)) i

variable [a.vane.Faithful]

lemma diff (s i) :
    a.E.fuel.d s i ≫ a.B.bearingDia a.f s (i+1) =
      a.B.bearingDia a.f s i ≫ a.F.fuel.d s i := by
  apply a.vane.map_injective
  rw [a.vane.map_comp,a.vane.map_comp,a.E.match_d,a.F.match_d]
  exact a.stages.cut ..

lemma edge_F {v : a.E.PaneGlass} {w : a.F.PaneGlass} {t u}
    (x : v.Tune t) (y : w.Tune u) (h : a.B.Aligned a.Y a.Z)
    {p i} (z : Inland a.E.S p i) (b s) :
    t.F b p s i ≫ a.B.bearingDia a.f s i =
      a.B.axialDia a.f b p i ≫ u.F b p s i := by
  apply a.vane.map_injective
  rw [a.vane.map_comp,a.vane.map_comp,x.match_F z,y.match_F z,assoc,assoc,a.crest_assoc]
  change _ ≫ _ ≫ a.E.repair.out a.E.knife s i ≫ a.stages.cell s i = _
  rw [a.stages.out,reassoc_of% (a.k h v w i)]

end BSD.P4.Rec.Yardarm

namespace BSD.P4.Rec
open Filter Rect Shore

@[elab_as_elim]
lemma audition₂ {P : Basin → ∀ (Y Z : Primary), (Y ⟶ Z) → Prop} (B Y Z f)
    {Q : Finset Nat.Primes → Prop} (q : ∀ᶠ S in atTop, Q S)
    (test : ∀ (C : Type 1) [Category.{1} C] [Abelian C] (a : Yardarm C),
      a.vane.Faithful → Q a.p.S → P a.B a.Y a.Z a.f) : P B Y Z f := by
  classical
  revert f
  refine audition B Y (q.and (eventually_entry Z)) (fun C _ _ E faith h f => ?_)
  let a : Yardarm C := ⟨E.B,E.Y,Z,f,⟨E.p.S,E.p.guard,{E.Y,Z}⟩,
    ⟨by simp,E.y.good⟩,⟨by simp,h.2⟩,E.J,E.add⟩
  exact test _ a faith h.1

namespace Ensemble

variable (g : Ensemble) (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

lemma d_bearing (s i) :
    (g.song B Y).motif.reactor.d s i ≫ B.bearingDia f s (i+1) =
      B.bearingDia f s i ≫ (g.song B Z).motif.reactor.d s i := by
  refine audition₂ B Y Z f (eventually_true _) (fun _ _ _ a _ _ => ?_)
  exact a.diff s i

lemma F_bearing (h : B.Aligned Y Z) (t p s i) :
    (g.song B Y).motif.F t p s i ≫ B.bearingDia f s i =
      B.axialDia f t p i ≫ (g.song B Z).motif.F t p s i := by
  revert h
  refine audition₂ B Y Z f (eventually_inland p i) (fun _ _ _ a _ z h => ?_)
  obtain ⟨_,x⟩ := g.ok a.E
  obtain ⟨_,y⟩ := g.ok a.F
  exact a.edge_F x y h z t s

end Ensemble
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
