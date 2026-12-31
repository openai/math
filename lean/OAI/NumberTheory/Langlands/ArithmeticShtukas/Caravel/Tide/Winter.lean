module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Tide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Seasons

/-!
# Winter comparison on a caravel tide
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Topology
namespace Caravel.Tide

variable (t : Tide) (w : t.M → Multiplier) (ν : Multiplier)

@[instance_reducible]
def winter : Ketch.Winter t.y t.late t.tail where
  b := t.blade
  σ i := i.2
  d j := w j.1
  ν := ν

lemma winter_thin (hw : Tendsto (fun i => (w i).val) t.m.f (𝓝[>] 0)) :
    (t.winter w ν).Thin where
  month _ _ ht := ht
  low := (hw.mono_right nhdsWithin_le_nhds).comp (t.m.bindFst _).tendsto

end Caravel.Tide

end OAI.NumberTheory.Langlands.ArithmeticShtukas
