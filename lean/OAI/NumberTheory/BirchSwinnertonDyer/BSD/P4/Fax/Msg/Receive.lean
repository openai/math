module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Message
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid

/-!
# Pin slots for reception of the finite lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter

namespace BSD.P4.Fax.Msg
open P2 SharedCat

variable (m : Msg) {C : Context} (W : WX C) (i : W.I) (s : Cut ℝ) (c : ℝ) (d : ℕ)

abbrev q : Cut W.T :=
  LegTwist.pinCut i
    ⟨Ctrl.const _ (WKey.duration (.finite m.p) s).val,fun _ => (WKey.duration _ _).prop⟩

abbrev source : W.Tray where
  ps := [m.q W i s]
  w := 1

abbrev target : W.Tray where
  ps := [m.q W i s]
  w _ := m.word i c

abbrev Letter := Sat (m.source W i s).slot (m.target W i s c).slot 0

lemma forest : W.Forest false [m.q W i s] :=
  ⟨[i],0,.cons (.mark (.pin _)) (by simp) .nil⟩

variable [Subsingleton W.α]

lemma source_solid : (m.source W i s).Solid :=
  (W.loose_ord _).solid (C.model.valid W.b.light_finite W.allows (.const ..)) (m.forest W i s)

lemma target_solid : (m.target W i s c).Solid :=
  (W.loose_ord _).solid (C.model.valid W.b.light_finite W.allows (.const ..)) (m.forest W i s)

variable {m W i s c}

def Receives (f : m.Letter W i s c) : Prop :=
  ∀ t : W.Probe, t.p ≠ m.p →
    ((m.source_solid W i s).test t).Rel ((m.target_solid W i s c).test t)
      f ((m.op i s c d).eval t.sense (t.cuts W.dial [m.q W i s]))

variable (m W i s c)

omit [Subsingleton W.α] in
lemma scuts_pin (t : W.Probe) :
    t.cuts W.dial [m.q W i s] = (m.key i s).scuts t.p := by
  change [(t.tw W.dial).cut _] = _
  rw [W.tw_pinCut]
  rfl

end BSD.P4.Fax.Msg

end OAI.NumberTheory.BirchSwinnertonDyer
