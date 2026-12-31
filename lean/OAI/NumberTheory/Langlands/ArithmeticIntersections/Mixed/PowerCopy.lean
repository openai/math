module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Viewpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PeriodIndex

/-!
# Index strengthening of powering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {B : Base} {x : Hub B.R} {s : Spindle B.R} {K : GField} {w : ℝ}

def PowerCopy (B : Base) (K : GField) (x : Hub B.R) (w : ℝ) (s : Spindle B.R) : Prop :=
  ∃ Y Z : B.R.Bundle, Y.Neutral ∧ Y.rank = 1 ∧ Z.Neutral ∧ Z.rank = 1 ∧
    let a := x.amp Y
    let b := (s.zoom 0 Z).hub w
    ∃ e : Hub.SlotIso a b (.Iic K), ∀ i : Ix, 0 ≤ i →
      (a.X.map b.X e.iso.hom).push (a.L i) = b.L i

theorem StagePower.copy [B.Regular] [Full B.R] [Avg.HubAPI]
    (v : Viewpoint) (p : StagePower B) (hw : 0 < w)
    (hx : x.Works B.pal (.Iic K) 1 w) (hs : s.Valid B.pal Set.univ 1) :
    PowerCopy B K x w s := by
  obtain ⟨Y,Z,ny,ry,nz,rz,⟨e⟩⟩ := p hw hx hs
  refine ⟨Y,Z,ny,ry,nz,rz,e, fun i hi => ?_⟩
  have bot : ⊥ ∈ Set.Iic K := (bot_le : ⊥ ≤ K)
  have t := (v.render B (x := s.hub w) (K := Set.univ) (hs.holds hw.le) trivial).1
  have r : Palettes.Ready B.pal Set.univ := ⟨trivial,fun h => t.spec h⟩
  have sz := hs.zoom (c := 0) r nz (by simp [rz])
  have wry : (x.zoom 0 Y).Works B.pal (.Iic K) 1 w :=
    Hub.works_zoom (by simpa [zoomFactor] using hx)
      (r.mono (Set.subset_univ _) bot) ny (by simp [ry])
  have wx : (x.amp Y).Works B.pal (.Iic K) 1 w := by
    simpa only [Hub.zoom, Hub.dilate_zero] using wry
  have rr := v.render B wx bot
  have rz' := v.render B (x := (s.zoom 0 Z).hub w) (K := Set.univ) (sz.holds hw.le) trivial
  exact rr.2.1.index_spindle rr.1 sz rz'.2.1 e.iso (e.push bot) hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
