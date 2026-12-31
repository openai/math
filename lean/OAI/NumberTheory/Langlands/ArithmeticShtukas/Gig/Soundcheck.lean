module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.SocketBeat

/-!
# Sampling soundcheck

A raw Era payment in reserve through an episode. Leaves both episode
and meeting partially unspecified; only the actual weather and
width trajectories are played again on sample rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open Stereo Choreo Rush
variable {I J : Type} {U : UFrame I}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable (W : Palace S) {X : I → WireSys W.bg.N}

structure Soundcheck (D : Daylight S) (e : (W.B.prime p).Eval)
    (V : UFrame J) (w : J → ℝ) (T : J → Terrain l (fun _ => a))
    (n : (((W.act p e).script S).theme (StageIdx J)).Records)
    (u : Tune l a) (j : ℚ) (wide : PIT.Qty → Prop)
    (K : Career W.shop U X) (x : K.Draft)
    (b : U.Branch (stage V)) (k : Tracks X (fun _ : StageIdx J => (W.o p e).sys)) : Prop where
  face : K.f = u.pair.face
  act : ∃ γ g t d, let ep : Episode l a V := ⟨γ,g,T,t,w⟩
    ep.OnAir D u ∧ ep.Open (flick W e l) u d n
  step : ∃ P, Stereo.Step K (Seat.seller W e V w u.pair.face n) (b := b) P k
  reserve : ∃ run μ,
    Escrow K.f b k run (T ∘ Sigma.fst) ∧
    K.Resonates ⟨W.o p e,l,a,run,(u.dial j).b⟩ wide μ x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
