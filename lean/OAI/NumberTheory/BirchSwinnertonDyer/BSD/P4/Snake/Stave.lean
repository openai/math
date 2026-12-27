module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Floor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays

/-!
# Stations and slots at each voice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion QSlot
open Log (Budget)

variable {C : Context}

section

variable {W : WX C} {w : W.α → Wrd W.I} {ps : List (Cut W.T)}

lemma Clean.solid (f : Clean W ps) (hw : W.Valid w) :
    W.station.Slot ps w :=
  (W.loose_ord _).slot hw (f.mono le_rfl (fun _ _ _ h =>
    h.mono (fun _ => Ctrl.Capped.of_edge)))

lemma floor_station (hw : W.Valid w) : Floor W (W.station.X w) where
  clean f := (f.solid hw).reg
  rules := W.edgeRules hw

end

namespace Perf

variable {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}

variable (X : Perf C T v u) (o : Voice)

lemma light : (X.W o).b.Light := Budget.light_basic _

lemma valid {w} (hw : WrdCtrl (X.W o).b.u w) : (X.W o).Valid w :=
  C.model.valid (X.light o) (X.W o).allows hw

lemma valid_mark (x) : (X.W o).Valid (X.mark x) :=
  X.valid o (X.mark_ctrl x)

lemma valid_word (σ) : (X.W o).Valid (X.word σ) :=
  X.valid o (X.word_ctrl σ)

lemma floor (σ) : Floor (X.W o) ((X.W o).station.X (X.word σ)) :=
  floor_station (X.valid_word o σ)

/-- Actual tray. -/
@[instance_reducible]
def tray (σ : State T (o.axes T)) (F : List (Edge ℝ)) : (X.W o).Tray :=
  ⟨X.word σ, X.cuts _ F⟩

/-- Integral stave, i.e. the actual sheaf at a state and slot. -/
abbrev stave (σ) (F) := (X.tray o σ F).slot

lemma tray_word (σ F) : (X.tray o σ F).w = X.word σ := rfl

lemma tray_ps (σ F) :
    (X.tray o σ F).ps = X.cuts (o.axes T) F := rfl

lemma stave_slot (σ F) :
    X.stave o σ F =
      (X.W o).station.slot (X.word σ) (X.cuts (o.axes T) F) := rfl

variable {w : (X.W o).α → Wrd (X.W o).I} {e : Edge ℝ}
variable {F : List (Edge ℝ)}

lemma solid (hw : (X.W o).Valid w) (f : Forest F) :
    (X.W o).station.Slot (X.cuts (o.axes T) F) w where
  valid := hw
  reg := (floor_station hw).regular X o f
  regSense s :=
    X.regular_of_lit _ (s.tw (X.W o).dial).cut f [] (fun _ l g =>
      ((X.clean_cuts l g).solid hw).regSense s)

lemma solid_pin (hw : (X.W o).Valid w) (f : Forest F) (i : (X.W o).I) (p) :
    (X.W o).station.Slot (LegTwist.pinCut i p :: X.cuts (o.axes T) F) w where
  valid := hw
  reg := (floor_station hw).regular_pinCut X o f i p
  regSense s :=
    X.regular_of_lit _ (s.tw (X.W o).dial).cut f [LegTwist.pinCut i p] (fun _ l g =>
      ((X.clean_pin l g i p).solid hw).regSense s)

lemma solid_gate (hw : (X.W o).Valid w) (l : Live (o.axes T) e) :
    (X.W o).station.Slot ((X.gate l).cuts (X.W o).dial) w := by
  rw [show (X.gate l).cuts (X.W o).dial = _ from X.gate_cuts l]
  exact X.solid o hw (by simp)

lemma solid_tray (σ) (f : Forest F) : (X.tray o σ F).Solid :=
  X.solid o (X.valid_word o σ) f

lemma blank_tray (σ) (f : Forest F) : (X.tray o σ F).Blank :=
  (X.solid_tray o σ f).blank

lemma pm_stave (σ) (f : Forest F) : IsPMat (X.W o).rays (X.stave o σ F) :=
  (X.blank_tray o σ f).pm

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
