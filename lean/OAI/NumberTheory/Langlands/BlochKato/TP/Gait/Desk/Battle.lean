module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.APIDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Track.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Deflected
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Discrepancy

/-!
# Battle criterion for a fixed seam at AV

With two pivots at reach, each having the Dawn connection, if the
corresponding marks match at a deep page (and corresponding lag), then
we seek that the section discrepancy is deflected through a certain
negative fee.

We can ask this for any fixed (standard) depth h, and the negative fee
we ask goes beyond the movement fee by exactly this h, at infinity.
All payments and warmth requirements for Echo are also asked at the
twists specified here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open scoped Echo.Low
open Scale Studio Filter
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Desk

open Echo CX

variable {J : Type} (d : Desk K) (I : Batch) (r : Radar K J) (x y : ℕ) (e : Seam K) (h : ℕ)

def flagCash (n : ℕ) : ℝ :=
  reachN n + r.span n e + 1

def FlagCash : HB I :=
  reach I + hrate I (fun n => r.span n e) + 1

def fort (n : ℕ) :=
  d.v + Finsupp.single x (banner d.S ((n:ℝ)^5))
    + Finsupp.single x (d.gleam (flagCash r e n))
    + Finsupp.single y (d.gleam (flagCash r e n))

def chute (n : ℕ) :=
  d.fort r x y e n - Finsupp.single x (glow K (h + (n:ℝ)^5))

def Fort : HD I K :=
  d.base I + mark x (HP.stamp d.S (HB.natScale^5))
    + mark x (d.Gleam (FlagCash I r e)) + mark y (d.Gleam (FlagCash I r e))

def Chute : HD I K :=
  d.Fort I r x y e - mark x (Glow K ((h : HB I) + HB.natScale^5))

/-- The Echo track: test that the discrepancy at Fort comes from Chute. -/
abbrev sortie : Track K I where
  x := x
  y := y
  p n := n
  index := HB.natScale
  e _ _ := e
  E := HS.const I e
  a := d.Sky x (reach I)
  b := d.Sky y (reach I)
  g := d.Chute I r x y e h
  w := d.Chute I r x y e h
  v := d.Fort I r x y e
  ar n _ := rect (d.sun x (reachN n))
  br n _ := rect (d.sun y (reachN n))
  gr n _ := rect (d.chute r x y e h n)
  wr n _ := rect (d.chute r x y e h n)
  vr n _ := rect (d.fort r x y e n)

variable [Fintype J] (A : Aura K)
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

def Battle (M : Roll F J) : Prop :=
  ∀ {x y : ℕ} (_ : x ≠ y) (l : Label K) (_ : l.Valid) {k}
    (_ : Drive (fun _ => l) k)
    (lx : d.bill I x k ≤ d.Valley x (reach I))
    (ly : d.bill I y (following (fun _ => l) k) ≤ d.Valley y (reach I))
    {a b} (_ : d.Match M x y (fun _ => l) k a b)
    {s : J → F.W (d.Sky x (reach I))}
    {t : J → F.W (d.Sky y (reach I))}
    (_ : ∀ i, Wing.Pairs F _ (d.Hill I x) _ ((F.up ∅ lx).H 1 (a i)) (s i))
    (_ : ∀ j, Wing.Pairs F _ (d.Hill I y) _ ((F.up ∅ ly).H 1 (b j)) (t j))
    (h : ℕ),
    let track := d.sortie I r x y l.e h
    ∃ ok : track.OK r A, ∀ i, Deflected ok.gPay ok.wPay
      (discrepancy (M.move x y track.E (track.fee r.S) i) ok.aPay ok.bPay (s i) t)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
