module

public import OAI.NumberTheory.BSD.C12.Division.Slot
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open AG C11 C12.Division
open RankCircuits.EC (Geo)

/-- Theta for an M-row. In our estimates the row will be a single
coordinate or a sum of two coordinates (on axes of color M). -/
@[implicit_reducible]
def C12.Division.testLine (E : Geo) (J : Scope) (r : MarkRow) :
    Line (widthChart E J).X :=
  (Curve.θ _).pull (stage.row E Kalg.I true J .M r)

variable {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}

/-- Ordinary unary families with noisy slopes and pair degrees.

Tolerance `ε` is common to all slots. By design the errors are also
scaled quadratically in effective quaternion parameters, so we
can specialize with these parameters arbitrarily small. -/
structure Deck.Screen.Window (s : D.Screen I) (E : Geo)
    (v : Fin (4*a) → Multi a) (ε : ℝ) where
  gen (p : Slot a false) : s.Full (widthChart E {p.i}) p.f
  line (p : Slot a false) (z) : ((gen p).eval z).IsLine s.k
  slopes (p : Slot a false) (z) (k : ℤ) :
    let B := ((gen p).eval z).sec (k • testLine E {p.i} p.i.row)
    let m := k * ‖p.vec v (z.lim s.u)‖^2
    let δ := ε * |(k : ℝ)| * ‖p.q (z.lim s.u)‖^2
    B.SlopesLE (m + δ) ∧ B.SlopesGE (m - δ)
  pair (p p' : Slot a false) (hne : p.i ≠ p'.i) (z z') :
    let J : Scope := {p.i} ∪ {p'.i}
    let H := ((gen p).eval z).box J ((gen p').eval z')
    |(H.sec (testLine E J (p.i.row + p'.i.row))).mass -
        ‖p.vec v (z.lim s.u) + p'.vec v (z'.lim s.u)‖^2| ≤
      ε * (‖p.q (z.lim s.u)‖ + ‖p'.q (z'.lim s.u)‖)^2

end OAI.NumberTheory.BSD
