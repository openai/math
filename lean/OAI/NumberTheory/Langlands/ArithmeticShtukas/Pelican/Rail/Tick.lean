module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Rail
public import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete

/-! Tick-tail board. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG Probe

variable {ι : Type} (d : ι → ℕ) (s : Set (ι → ℚ)) (T : DGCat.{0})

@[instance_reducible] def Rail.patch : Rail (cat ℚ d T) T where
  shape := ⟨s, fun x y => Monom d x.val y.val⟩
  see x := (vert T (corner d x.val)).h
  jump {x y} m := (panel ℚ d T).map m.edge
  add _ := by infer_instance

variable {d s T} [Finite ι] [SubLine.PatchAPI.{0}] [Stable T]

theorem Rail.focus_patch {x y : (cat ℚ d T).Obj} (p : SubLine.Patch s)
    (n : SubLine.Clean s x y) : (Rail.patch d s T).Focus x y where
  ext e := p.ext n (fun i h => e ⟨i,h⟩)
  lift f h := by
    obtain ⟨u,e⟩ := p.exists_lift n (fun i j => f ⟨i,j⟩) (fun i j k l => h
      (i := ⟨i,j⟩) (j := ⟨k,l⟩))
    exact ⟨u,fun i => e _ i.2⟩
  noNeg := p.noNeg n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
