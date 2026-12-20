module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Split
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial

/-! # Closed slope tails for retracts -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.IRetract
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {i p : W.G.Arr}
  (R : W.IRetract A B i p)
include R

theorem proj_map_hi (t) : p.map ((W.D B).hi t) = (W.D A).hi t := by
  refine le_antisymm (R.proj.map_hi t) ?_
  have h := p.map_mono (R.inc.map_hi t)
  rwa [← map_comp, R.gen.comp, map_id, inf_eq_left.mpr (R.left.hi_le_full t)] at h

theorem map_hi (t) : i.map ((W.D A).hi t) = (W.D B).hi t ⊓ i.im := by
  rw [← R.proj_map_hi, ← map_comp, R.gen.proj.map_eq_inf (R.projector.map_hi t), R.gen.im]

theorem slope_Ici (t) :
    (W.slope A).μ.real (Set.Ici t) = len ((W.D B).hi t ⊓ i.im) := by
  rw [R.left.slope_Ici, ← R.map_hi, R.gen.mono.len_map]
  rw [R.gen.left.src]
  exact R.left.hi_le_full t

end OAI.NumberTheory.BSD.RADCOM.Coh.IRetract
