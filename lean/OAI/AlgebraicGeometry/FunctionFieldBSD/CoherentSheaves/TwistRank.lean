module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-! # Bundle rank of twists -/

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

public lemma ModSh.VBOfRank.twist {M : ModSh R} {r : ℕ} (h : M.VBOfRank r) (L : LineBundle R) :
    (M.twist L).VBOfRank r :=
  fun x => (h x).twist L

/-- See also `OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.line_rank` for schemes. -/
public lemma LineBundle.vbOfRank (L : LineBundle R) : L.toMod.VBOfRank 1 :=
  ModSh.vbOfRank_of_freeAt (fun x => L.freeAt x) (by simp)

end OAI.NumberTheory.Transcendence
