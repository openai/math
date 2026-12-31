module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Blueprint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch.EtchPanel

/-! # Blueprint closure -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
open _root_.CategoryTheory LatticeModifications PIT Probe Etch

variable (d : Design) (t : Print)

abbrev album : Album (d.f.degrees d.s) where
  board a := Etch.board (d.mold t a) (d.shape a)
  run a := Etch.run (d.mold t a) (d.shape a)

theorem sketch {a b : d.line} (f : a ⟶ b) :
    ∃ g : Sketch (coins t) ((d.album t).diag a.level) ((d.album t).diag b.level),
      d.Fits t → ∀ w : World, w.x.Paints g (((d.album t).atlas w).arrow f) := by
  by_cases h : d.Fits t
  · have p : (d.album t).Paid (coins t) :=
      fun a => Etch.paid _ _ (h a)
    obtain ⟨g, hg⟩ := (p.arrow f).paint
    exact ⟨g, fun _ => hg⟩
  · exact ⟨fun _ _ => .zero, fun e => (h e).elim⟩

def almanac : d.Almanac where
  diag t a := (d.album t).diag a.level
  arrow t _ _ f := (d.sketch t f).choose

lemma sound : d.almanac.Sound where
  obj t x i a :=
    (congrFun ((d.album (t i)).pkt a.level) ⟨_, _, x i⟩).symm
  map t x i _ _ _ f h :=
    (d.sketch (t i) f).choose_spec h ⟨_, _, x i⟩

public theorem anvilLaw : AnvilLaw :=
  ⟨fun d => ⟨_, d.sound⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
