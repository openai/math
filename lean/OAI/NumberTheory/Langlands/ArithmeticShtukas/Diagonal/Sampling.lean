module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rhythm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.Cyc.Pt.Fog

/-!
# FFV sampling hypotheses

Angle-independent. `Audio` fixes the raw scalar low model, its
specification through a recording, and an atlas for the slot argument.
The audio is picked **before** the lag parameters; the `lamp`, giving
the active upgrade, can depend on the finer parameters as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

open FundamentalCurve

variable [GenericKit.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]

structure Audio (L : T.Lock) where
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [measured : Measured C]
  [complete : LengthComplete C]
  [core : LocalCore C]
  [tensor : SemTensor C]
  [tail : TailTensor C]
  [scalar : Subsingleton (Eval C)]
  [fg : TensorMeasured (FG C)]
  V : TFun B.R.N (FB C)
  d : Donor T.K
  r : Recording L (V.seq (genT C)).wireSys d.p

namespace Audio

attribute [instance] abel tau measured complete core tensor tail scalar fg

variable {L : T.Lock}

/-- Calibration inputs for this donor. -/
structure Played (w : Audio L) (A : T.Atlas) (e : (B.prime w.d.p).Eval)
    (f : Cantata w.d w.V) : Prop where
  good : w.d.good ≤ L.H
  clock : w.r.F = w.d.F
  swing (z : Cyc.Pt w.d.p) :
    w.r.swing z = (f.view z).comp (Recording.window good)
  jump {X} (x : L.unary.pred X) : f.Jump (Recording.window good x)
  warm : f.Warm
  rhythm : Rhythm w.d f A
  printed {P : B.R.N → Type} {I : Type} {X} (d : ℝ) (t : PPTrial P I X)
      (x : ∀ {Y}, P Y → L.unary.pred Y) (age : I → ℝ) :
    rk (t.read (S := (w.V.toAF.seq (win d)).rankPP.toRawPP)
      (fun i => Still.cut w.r.still d (x i)) (fun i => (Tau.tau (age i) _).range)) =
      e.trialLen (B.prime w.d.p).canSpec d B.R.nIncl t (fun i => L.ambient (x i)) age

def Good (w : Audio L) (A : T.Atlas) : Prop :=
  ∃ e f, w.Played A e f

end Audio

open Cyc

/-- A radius describing contact-q near a good sample b.
These are the defining fields of `Cyc.Vertex`. -/
structure Radius {p : ℕ} [Fact p.Prime] (b : K p) (q r : ℝ) : Prop where
  good : Good b
  deep : v b < q
  pos : 0 < r
  small : r < ‖b‖
  contact_iff (z : K p) : Disk z →
    (Contact q z b ↔ ∃ u : ℤ_[p]ˣ, dist (pow u z) b ≤ r)

variable [Wires.ExtensionKit.{0,0}]
  {S : Store.{0}} {Book : ChartBook S}
  {J : Type} [Finite J] {I : Type}

/-- Scheduling a sampling for axis y. Lag placement followed by fog. -/
structure Sampling (L : T.Lock) (M : PackOn Book B.R.N) (J : Type) [Finite J] (U : UFrame I) where
  song : Audio L
  a : J → T.Z
  Λ : Type
  lag : UFrame Λ
  k : Λ → J → ℤ
  solo : Λ → (L.prod (Option J)).Spec (L.prod Bool)
  index : I → Λ
  Q : I → ℝ
  pos (i : I) : 0 < Q i
  z : I → Pt song.d.p
  lamp : I → Lantern M song.V

namespace Sampling

variable {L : T.Lock} {M : PackOn Book B.R.N} {U : UFrame I} (s : Sampling L M J U)

/-- Nominal contact. -/
def q (y : J) (Q : ℝ) : ℝ :=
  Q / Real.exp (s.a y).1.toAdd

/-- Center around which to take the vertex. -/
def center (x : Option J) (l : s.Λ) : K s.song.d.p :=
  base _ (x.elim 0 (s.k l))

/-- Low FFV sampling for splitting the child axis y off the parent x.

`fog` allows reindexing, repetitions, and choosing vertices with
extra precision requirements as long as the vertex contacts go
to infinity after the lag choices.

The last point `z` uses the fog ultrafilter of a Gauss vertex.
The contact condition is a lower bound; calibration gives the
needed asymptotic even if the distance is smaller than requested. -/
structure Good (A : T.Atlas) (x : Option J) (y : J) : Prop where
  song : s.song.Good A
  tie : s.a y = x.elim 1 s.a
  escape : Pulse.PartialEscape s.lag s.k y
  placements (l) : s.song.r.Solo s.a y (s.k l) (s.solo l)
  fog (P : s.Λ → ℝ → Pt s.song.d.p → Prop) :
    (∀ᶠ l in s.lag.f, ∀ᶠ Q in atTop, ∀ r, Radius (s.center x l) (s.q y Q) r →
      ∀ᶠ z in (Pt.fog (s.center x l) r).f, P l Q z) →
    ∀ᶠ i in U.f, P (s.index i) (s.Q i) (s.z i)

end Sampling

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
