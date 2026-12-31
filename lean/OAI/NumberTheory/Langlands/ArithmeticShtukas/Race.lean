module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LockSubtotal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

/-!
# Horizontal passive mission syntax

Generic visit through a probe (frozen starting colors, lag clocks).
The mission need not have any validity properties without lag
hypotheses. Terrain and crossing use the *same* angles. The passive
junction is the closeness relation to the sequence of specializations:
thus static axis formulas suffice for triangles and identities
(including with changes of angles).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve WireSys

namespace Hall

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
  [Evaluators T.K] [LevelPolicy T.K] {S S' : Finset Nat.Primes}

/-- Canonical change of subtotal. Compatible with flight by construction. -/
def expand (J : Type) [Finite J] (h : S ⊆ S') :
    ((T.levelLock S).prod J).Emb ((T.levelLock S').prod J) :=
  ((T.levelLock S').prodSub J).lift ((T.levelLock S).prodSub J).incl (by
    intro _ p
    rw [Tower.Lock.mem_prodSub]
    intro k hk
    exact (Tower.Lock.mem_prodSub _).mp p.property k
      (fun j => policyLevel_antitone h (hk j)))

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys

variable {F : Type} [Field F] [NumberField F] [HaveSun] {g : Config F}
  [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g) (S : Finset Nat.Primes) (s : Stage g.d.N)
  (τ : Hall.Fold W.T s.Axis)
  (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

namespace Pallas

abbrev rsys : WireSys W.bg.N := W.T.unary
abbrev lock := W.T.levelLock S
abbrev gsys : WireSys W.bg.N := (W.lock S).prod s.Axis
abbrev fsys : WireSys W.bg.N := W.T.prod s.Axis

abbrev visitEmb : W.rsys.Emb (W.o d hd).sys := W.still d hd

/-- Static specialization using the whole motion upstairs
(fixing the low axis). -/
abbrev pspec (h : s.Packet → W.T.Z) :
    (W.gsys S s).Spec (W.o d hd).sys :=
  (W.visitEmb d hd).spec.comp (τ.fspec (W.lock S) h)

theorem pspec_axis (h : s.Packet → W.T.Z) (j : s.Axis) {X}
    (x : (W.lock S).unary.pred X) :
    (W.pspec S s τ d hd h).sp ((W.lock S).axis j x) =
      W.visitEmb d hd
        ((W.lock S).unarySub.incl ((W.lock S).shift (Hall.extend h j) x)) :=
  congrArg (fun y => W.visitEmb d hd y) (τ.fly_places _ (Hall.extend h) j x)

variable {I J : Type}

/-- Fuze for a regular visit. -/
abbrev ferry : Fuze (fun _ : I => W.rsys) (fun _ : J => (W.o d hd).sys) :=
  fun _ _ => (W.visitEmb d hd).spec

/-- Fuze for a generic visit. Only uses the final-row motion. -/
abbrev probe (h : J → s.Packet → W.T.Z) :
    Fuze (fun _ : I => W.gsys S s) (fun _ : J => (W.o d hd).sys) :=
  fun _ j => W.pspec S s τ d hd (h j)

/-- Weave before probe, with exact compound motion. -/
theorem probe_mul (p h : s.Packet → W.T.Z) {X}
    (x : (W.gsys S s).pred X) :
    (W.pspec S s τ d hd (p*h)).sp x =
      (W.pspec S s τ d hd h).sp ((Hall.wspec (W.lock S) p).sp x) :=
  congrArg (fun y => W.visitEmb d hd y) (τ.fspec_mul _ p h x)

end Pallas

namespace Hall
open FieldSetup Supply

variable (pre : s.Packet → W.T.Z)

/-- One generic lag mission, positive-side passive wiring. -/
def race {J : Type} (V : UFrame J) (k : J → s.Packet → ℤ)
    (Y : J → Col → g.clock.Color) :
    Mission (W.gsys S s) (W.o d hd) (W.scope d hd) (fun _ => g.slot (W.scope d hd)) where
  I := J
  U := V
  terrain j := g.plainLag (W.scope d hd) (k j ∘ s.pack) (Y j)
  crossing := facet V (fun j => W.pspec S s τ d hd (pre * d.frobs (k j)))

def spinLags (A : Type) [Finite A] : Lags A := Classical.ofNonempty

/-- Standard escaping mission; angle-independent colors. -/
def spin (X : Col → g.clock.Color) :=
  race W S s τ d hd pre (spinLags s.Packet).u id (fun _ =>
    g.clock.shift (g.lag s pre) ∘ X)

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
