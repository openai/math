module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Zed
public import OAI.NumberTheory.BSD.RADCOM.Mix.Restore
public import OAI.NumberTheory.BSD.RADCOM.Mix.Many

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet OAI.NumberTheory.ShaFiniteness

def thin (p : Param) : ℚ := p.A0 / (p.D : ℚ)^2

namespace Optics

variable (o : Optics)

/-- Requirement on outer parameters. `p.A0` is width per sector post;
`thin p` is sector packet depth. -/
structure Large (p : Param) : Prop where
  room : 8 * o.ω * (o.m : ℚ)^2 * p.d ≤ p.A0
  depth : thin p < p.A0
  total : (p.d : ℚ) * thin p ≤ 1

def rate (p : Param) : ℝ := p.T / o.ω

def tune {d : ℕ} (e : Fin d → ℤ) (t : Fin d → ℚ) : ℚ :=
  o.m * ∑ i, (e i : ℚ) * t i

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

def dummyCost (last : Post a) : ℝ :=
  W.cost (M.host 0 last (4*o.ω)) (M.origin 0 last (4*o.ω) 1)

/-- Target used at readout. -/
def target (p : Param) (Z : Sector W (p.Labels (T.E.grid p.D))) (e : Fin p.d → ℤ) :
    W.G.Back.Cut :=
  Z.sum fun r => o.pocket M (T.E.stageLabel p (p.dotE e r))

end Optics

class Resonance : Prop where
  fire {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
      {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] [M.Restores]
      {v : W.Place} (norm : v.Normal)
      {o : Optics} (ok : o.Valid) {p : Param} (size : o.Large p)
      {e : Fin p.d → ℤ} (digit : IsEdge e) (last : Post a) (k : Fin p.d → Post a)
      (spread : Spread k) (apart : ∀ i, last.Apart (k i))
      (dir : ∀ i, (k i).lane.1 = last.lane.1)
      (dummy : o.dummyCost M last < δ * p.T)
      (t : Fin p.d → ℚ) :
    let Z := M.stageZ p k t
    Echo v p.T (o.Y M * Z.E) (o.target M p Z e) (δ * p.T) →
      M.Returns v (o.rate p) (o.tune e t) last

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
