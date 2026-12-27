module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit

/-! # Bridge for Epic split -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open Shore P2 Wide

namespace Calm.Swell

variable {R : Realization} {X Y : Calm R} (f : X ⟶ Y) (q : ℝ)
variable (e : Epic (f.app q))
  (te : Epic.Tame R.W.tameA Place.sizeR (0 : Unit → ℝ) (fun _ => e))

include te

lemma splitLocal (v) : IsSplitEpi ((f.sea q).localMap v) :=
  ⟨⟨Atlantic.ofSmooth_local_split (hf := (f.wet q).lifts) te
    (f.steady.app (.const ..)) v⟩⟩

lemma splitΓ (s a hs) : IsSplitEpi ((f.sea q).actΓ s a a hs) :=
  ⟨⟨Atlantic.ofSmooth_actΓ_split (hf := (f.wet q).lifts) te
    (f.steady.app (.const ..)) s a hs⟩⟩

lemma splitY (s a hs) : IsSplitEpi ((f.sea q).actY s a a hs) :=
  ⟨⟨Atlantic.ofSmooth_actY_split (hf := (f.wet q).lifts) te
    (f.steady.app (.const ..)) s a hs⟩⟩

end Calm.Swell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
