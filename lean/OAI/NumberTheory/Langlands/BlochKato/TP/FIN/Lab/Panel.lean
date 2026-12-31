module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-!
# Parameters for edge jet calculations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local

abbrev IndexFn (p : ℕ) [Fact p.Prime] := Steps (Ray p) ℤ

/-- Positive frequency index functions at three cutoffs. -/
structure Panel (p : ℕ) [Fact p.Prime] where
  l : IndexFn p
  u : IndexFn p
  b : IndexFn p
  lo : ∀ x, 0 ≤ l x
  pos : ∀ x, 2 ≤ u x
  lu : ∀ x, l x ≤ u x
  ub : ∀ x, u x ≤ b x

namespace Panel

variable {p : ℕ} [Fact p.Prime] (d : Panel p)

def tone : Tone p :=
  d.u.map fun u => Tilt.pFlat p ^ (p ^ (u-1).toNat)

/-- Fast depth parameter, `z` for FIN engine. -/
def beatZ : Light p := Light.lift d.tone

def scale : ℕ := ⨆ i : Ray p, (d.b i).toNat

def bass (w : ℕ) : List ℕ :=
  (List.range d.scale).flatMap fun i => List.replicate w (p ^ (p^i - 1))

def treble (w : ℕ) : List ℕ :=
  (List.range d.scale).flatMap fun i => List.replicate w (p ^ (i+1))

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
