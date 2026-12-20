module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Fusion
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Supplies
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Placed
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Tested
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Quarry
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

/-- Middle seam: a Horn in an arena with box compactness
supports the recipe library (Glost). -/
theorem Horn.fire {A : Arena topS} {V : A.Obj} [A.BoxStock] {E : EC.Env}
    (h : Horn E V) : Glost h := by
  let := stocked_oven V
  let := Stove.stocked_forge V
  obtain ⟨g,gold⟩ := h.gold
  obtain ⟨c,e,place⟩ := Console.place ⟨h,g,gold⟩
  have fire := c.fuse c.tested (place c.heard)
  rw [e] at fire
  exact fire

end OAI.NumberTheory.RankCircuits.Ramp

namespace OAI.NumberTheory.RankCircuits.Archive

theorem glost (z : Archive) (h : Ramp.Horn z.E z.Z) : Ramp.Glost h :=
  h.fire
