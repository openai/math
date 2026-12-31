module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PowerCopy

/-!
# Stage matching at once for active atlas (based at width one) and scalar diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith}

def Bead (X : R.Bundle) : Prop := X.Neutral ∧ X.rank = 1

def DuoMatches (x : Hub R) (K : GField) (w : ℝ) (I : Ribbon R.B) (s : Spindle R) : Prop :=
  -- active: see SlotIso.chart, SlotIso.square
  (∃ A B : R.Bundle, Bead A ∧ Bead B ∧
    Nonempty (Hub.SlotIso (((x.atlas I (-Real.log w)).amp A).amp B) (s.hub 1) (.Iic K))) ∧
  -- scalar
  (∃ Y : R.Bundle, Bead Y ∧
    let a := x.amp Y
    let b := s.hub w
    ∃ e : Hub.SlotIso a b (.Iic K), ∀ i : Ix, 0 ≤ i →
      (a.X.map b.X e.iso.hom).push (a.L i) = b.L i)

private theorem further {x : Hub R} {s : Spindle R} {K : Set GField}
    (e : Hub.SlotIso x (s.hub 1) K) (B : R.Bundle) :
    Nonempty (Hub.SlotIso (x.amp B) ((s.zoom 0 B).hub 1) K) := by
  rw [Hub.amp_at]
  simpa only [Hub.zoom, Hub.dilate_zero] using (⟨e.zoom 0 B⟩ : Nonempty _)

theorem StagePower.both [Avg.HubAPI] {B : Base} [B.Regular] [Full B.R]
    (v : Viewpoint) (p : StagePower B)
    {K : GField} {x : Hub B.R} {w : ℝ} {s : Spindle B.R} {I : Ribbon B.R.B}
    (hw : 0 < w) (hx : x.Works B.pal (.Iic K) 1 w)
    (hs : s.Valid B.pal Set.univ 1) (hi : I.Valid) :
    ∃ C D : B.R.Bundle, Bead C ∧ Bead D ∧
      DuoMatches x K w I ((s.zoom 0 C).zoom 0 D) := by
  have t := (v.render B (x := s.hub w) (K := Set.univ) (hs.holds hw.le) trivial).1
  have r : Palettes.Ready B.pal Set.univ := ⟨trivial,fun h => t.spec h⟩
  have bot : ⊥ ∈ Set.Iic K := (bot_le : ⊥ ≤ K)
  have ha : (x.atlas I (-Real.log w)).Works B.pal (.Iic K) 1 1 := by
    have h := Hub.works_atlas hx (r.mono (Set.subset_univ _) bot) hi (-Real.log w)
    simpa [Real.exp_neg, Real.exp_log hw, hw.ne'] using h
  obtain ⟨A,C,an,a1,cn,c1,⟨e⟩⟩ := p one_pos ha hs
  obtain ⟨Y,D,yn,y1,dn,d1,f⟩ := p.copy v hw hx (hs.zoom (c := 0) r cn (by simp [c1]))
  exact ⟨C,D,⟨cn,c1⟩,⟨dn,d1⟩, ⟨A,D,⟨an,a1⟩,⟨dn,d1⟩, further e D⟩, Y,⟨yn,y1⟩, f⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
