module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Receive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Send

/-!
# Full finite delivery type
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context}

abbrev Blank (m : Msg) (W : WX C) (i : W.I) (s : Cut ℝ) (c : ℝ) :=
  (m.source W i s).slot ⟶ (m.target W i s c).slot

variable {m : Msg} {W : WX C} [Subsingleton W.α] {i : W.I} {s : Cut ℝ} {c : ℝ}

/-- Realizes the required sensor column. Used with `Loaded`. -/
def Printed (d : ℕ) (f : m.Blank W i s c) :=
  ∀ w : W.Probe,
    ((m.source_solid W i s).test w).NatRel ((m.target_solid W i s c).test w)
      f (m.send w.sense (w.cuts W.dial [m.q W i s]) i c d)

/-- Realizes the column (for denominator d), agreeing with its readings at all
sensors upon joint clearance. -/
def Copies (d : ℕ) (f : m.Blank W i s c) :=
  ∀ n, m.Loaded s c (n*d) → Printed (n*d) (n • f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
