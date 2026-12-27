module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Right

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable (W : WX C)

abbrev voice (V : Primary) (x : W.I) (c : ℝ) : W.α → Wrd W.I :=
  fun _ => Wrd.ins (.plus V) x c

lemma one_ok : W.Valid 1 := ModelPlan.Valid.one W.b W.allows

lemma voice_ok (V : Primary) (x : W.I) (c : ℝ) (hb : W.b.Light) :
    W.Valid (W.voice V x c) :=
  ModelPlan.Valid.ins hb W.allows (C.model.mem_alphabet _) _ (Bound.Lin.const ..)

/-- Optional word on the right. -/
structure Rear where
  more : Option (W.α → Wrd W.I)
  good : W.Valid (fun i => (more.map (· i)).getD 1)

namespace Rear
variable {W} (r : W.Rear)

abbrev solo : W.Rear := ⟨none,W.one_ok⟩
abbrev withBg (w : W.α → Wrd W.I) (h : W.Valid w) : W.Rear := ⟨some w,h⟩

abbrev bg (i : W.α) := r.more.map (· i)
abbrev word : W.α → Wrd W.I := fun i => (r.bg i).getD 1
abbrev after (w : W.α → Wrd W.I) : W.α → Wrd W.I :=
  fun i => (w i).onRight (r.bg i)
abbrev voice (V : Primary) (x : W.I) (c : ℝ) := r.after (W.voice V x c)

lemma valid : W.Valid r.word := r.good

lemma valid_after {w} (hw : W.Valid w) : W.Valid (r.after w) := by
  obtain ⟨_ | _,h⟩ := r
  · exact hw
  · exact hw.mul h

lemma voice_ok (V : Primary) (x : W.I) (c : ℝ) (l : W.b.Light) :
    W.Valid (r.voice V x c) :=
  r.valid_after (W.voice_ok V x c l)

end Rear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
