module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# G chords: switch samples to swoops
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Attached

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open DSL Stave

variable [Zoom] {r : Stave.Gear} {f : Wing K} {l : Launch K} {s t : K}

private theorem canvas_le (w : f.Aperture r)
    (hl : 0 < f.shine l) (h : f.Pass l s t) :
    f.canvas (l, s) ≤ f.canvas (l, t) := by
  have top := (w.canvas (l, s)).2
  obtain ⟨a, b, ha, hb, h₀, h₁⟩ := w.switch hl
  rcases h with rfl | ⟨ht, h⟩ | ⟨ht, h⟩
  · exact le_rfl
  · have he : a ≤ t := by
      refine le_of_not_gt fun hn => h (le_antisymm ?_ (w.hinge (l, t)).1)
      exact h₀ ▸ w.mono hl hn.le
    exact le_trans (le_min (ha.symm ▸ top) le_rfl) (w.between l he ht.le)
  · have he : t ≤ b := by
      refine le_of_not_gt fun hn => h (le_antisymm (w.hinge (l, t)).2 ?_)
      exact h₁ ▸ w.mono hl hn.le
    exact le_trans (le_min le_rfl (hb.symm ▸ top)) (w.between l ht.le he)

private theorem positive {x : K} (hx : K.real 0.5 ≤ x) : 0 < x :=
  lt_of_lt_of_le (by rw [← map_zero K.real]; exact K.real_strictMono (by norm_num)) hx

theorem shine {a} (ha : Attached f a) : 0 < f.shine a.1 :=
  positive (ha.1 _ (by norm_num))

theorem canvas {a} (ha : Attached f a) : 0 < f.canvas a :=
  positive (ha.2 _ (by norm_num))

theorem pass (ha : Attached f (l, s)) (w : f.Aperture r) (h : f.Pass l s t) :
    Attached f (l, t) :=
  ⟨ha.1, fun u hu => le_trans (ha.2 u hu) (canvas_le w ha.shine h)⟩

theorem swoop (ha : Attached f (l, s)) (w : f.Aperture r) (h : f.Pass l s t) :
    Swoop f (f.chart.pos (l, t)) (f.chart.pos (l, s)) := by
  have hi := w.light (ha.pass w h).canvas
  refine ⟨l, t, s, hi.symm ▸ one_pos, (w.light ha.canvas).symm ▸ one_pos, rfl, rfl, ?_⟩
  have hb : Bright (f.chart.light (l, t)) :=
    ⟨1, one_pos, le_of_eq ((map_one K.real).trans hi.symm)⟩
  have hp (ht : t ≤ s) (hu : f.hinge (l, t) ≠ 0) :=
    And.intro ht (lt_of_lt_of_eq one_pos (w.guard_minus hb ha.shine hu).symm)
  have hn (ht : s ≤ t) (hu : f.hinge (l, t) ≠ 1) :=
    And.intro ht (lt_of_lt_of_eq one_pos (w.guard_plus hb ha.shine hu).symm)
  rcases h with he | ⟨ht, hu⟩ | ⟨ht, hu⟩
  · by_cases hu : f.hinge (l, t) = 0
    · exact .inr (hn he.ge (hu.symm ▸ zero_ne_one))
    exact .inl (hp he.le hu)
  · exact .inl (hp ht.le hu)
  · exact .inr (hn ht.le hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Attached
