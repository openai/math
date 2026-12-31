module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.SocketWalk
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate

/-!
# Actual episode showcase

Lower agency input for Era promotion:
any well of actual width exposes the needed receipt stands.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor Oasis
open Choreo Gig

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {L : Daylight S}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

abbrev castPoster (x : Slab (W.o p e) l a U) (w : I → ℝ) (f : Face) :=
  lookCareer W.hall U (W.poster p e ∘ w) f x.m

structure Showcase (L : Daylight S) (x : Slab (W.o p e) l a U)
    (w : I → ℝ) (d : Dial l a) (ρ : ℝ) : Prop where
  ready : Ready U (x := (castPoster x w d.pair.face).years)
    (fun i => W.hall.buttons (W.poster p e (w i))) (Seat.dim S) d.pair x.m
  runs {f} : Side d f → (castPoster x w f).Runs
  films : ∃ movies : (castPoster x w d.pair.face).Film w,
    Stand L (W.act p e).ask d ρ (castPoster x w d.pair.face) movies x.T x.t

structure Bureau (W : Palace S) (L : Daylight S) : Prop where
  gala : Gala W L
  pavilion {p : Nat.Primes} : S.Strong p → ∀ (e : (W.B.prime p).Eval)
    {l : S.Scope p} {a : S.QuakeShape} (d : Dial l a),
    Pavilion L (W.o p e) (W.act p e).ask d
  showcase {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
    {I : Type} {U : UFrame I} [U.CI]
    {x : Slab (W.o p e) l a U} {w : I → ℝ} {d : Dial l a} {ρ} :
    S.Strong p → x.Licensed L (W.act p e).ask d →
    Tendsto w U.f atTop → 0 < ρ →
    TagSynch ρ (Cradle.residual _ _) (x.t.venue.tag d.pair.x) →
    Showcase L x w d ρ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
