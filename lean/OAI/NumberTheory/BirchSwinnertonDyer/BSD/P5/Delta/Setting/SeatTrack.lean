module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Config

/-! Increasing pinned stars at the chosen axes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting

open P4

variable (s : Setting)

abbrev track : Track s.k :=
  ⟨s.B.axis,fun n => ⟨s.B.live n,(s.spare_ne n).symm⟩⟩

lemma place_short (a : Rope.Test P₀) (n) : (s.track.place a n).Short :=
  (s.track.here rfl a n rfl).short

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
