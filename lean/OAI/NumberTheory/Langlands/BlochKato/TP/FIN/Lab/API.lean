module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Counter
public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Public interface: kernel theorem on decoded cap diagrams

The conclusion `Plays` gives,
eventually in boards:
* A dual counter matrix for the kit.
* Kernel and period laws on any trio satisfying two hop conditions (hop
for `flap`, and existence of a hop agreeing with `move` upon paying).

No assumptions on the band set here; see `BandSet.Closure` for hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

open ENV

namespace Trio

variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

structure Valid : Prop where
  flapHop (e) : (Shader.ofKit B.wing.over).Hop (B.house b e) b.B b.C b.C b.C (T.flap e)
  agrees (e) : ∃ M, (Shader.ofKit B.kit).Hop (B.house b e) b.B b.C b.C b.C M ∧ T.Agrees e M

end Trio

namespace BandSet

variable (B : BandSet U p ι)

structure Played (b : Board) : Prop where
  counter : ∃ M, (panel p b).Counter B.kit M
  eye {d} (T : Trio B b d) : T.Valid → T.pilot.Eye (panel p b)

def Plays : Prop := ∀ᶠ b in boards, B.Played b

end BandSet

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
