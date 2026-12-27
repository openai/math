module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CompareWeights

/-! Application of visibility to lattices and raw arithmetic rings. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth

namespace BSD.P3.Vol.Lat

variable (P : Probe) [P.Saturated]

theorem preservesArch (b : Bool) :
    (sys P b).PreservesAll (Vol.tameSys _) (archFunctor P) where
  obj _ := trivial
  map_all h := (sys_map.mp h).weight

theorem visible :
    Visible (tameSys P) (archFunctor P) where
  weight _ _ hf := (preservesArch P true).map_all hf
  shrink := ⟨1,fun f => by rw [one_mul]; exact f.costRank.toCostShrink⟩

variable {P} (W : Lat P)

theorem preservesArchΛ :
    W.tameΛ.PreservesAll (Vol.tameSys _) (Ban.evalRaw W.actArch) :=
  (W.preserves_eval (b:=false) (by simp)).comp (preservesArch P false)

theorem preservesArchA :
    W.tameA.PreservesAll (Vol.tameSys _) (Ban.evalRaw W.actArchA) where
  obj _ := trivial
  map_all hf := (preservesArch P false).map_all
    ((W.preserves_evalA (b:=false) (by simp)).map_all hf).1

theorem visibleΛ : Visible W.tameΛ (Ban.evalRaw W.actArch) where
  weight _ _ hf := W.preservesArchΛ.map_all hf
  shrink := ⟨1,fun f => by rw [one_mul]; exact (W.eval.map f).costRank.toCostShrink⟩

theorem visibleA : Visible W.tameA (Ban.evalRaw W.actArchA) where
  weight _ _ hf := W.preservesArchA.map_all hf
  shrink := ⟨1,fun f => by rw [one_mul]; exact (W.evalA.map f).costRank.toCostShrink⟩

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
