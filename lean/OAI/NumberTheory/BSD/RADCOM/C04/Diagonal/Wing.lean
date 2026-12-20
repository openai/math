module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Move
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Estimate

/-!
# The vertical-horizontal pair

Inputs for the forcing argument. These abbreviate the situation at
one vertical box; the horizontal bundle is the unary literal in the
application.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- Horizontal bundle with packet kernels. -/
structure Wing (W : Coh) (E : Curve) where
  amb : W.C.Ob
  pkt : E.Point KB → ℝ → W.G.Cut

variable {W : Coh} [W.Zonal] {E : Curve}

namespace Wing
variable (H : Wing W E)

abbrev gen := W.η.ob H.amb

abbrev spec (p : Nat.Primes) (z : ℝ) (X : W.G.Cut) := (W.place p).spec z H.amb X

abbrev red (p : Nat.Primes) (z : ℝ) := (W.place p).red z H.amb

structure Laws (c : ℝ) : Prop where
  pos : 0 < c
  bundle : W.Bundle H.amb
  rank : H.gen.rk = c
  reg (P z) : W.Reg H.amb (H.pkt P z)
  anti (P) : Antitone (H.pkt P)
  size (P z) : H.gen.codim (H.pkt P z) ≤ max z 0
  light (m : Move E) {e : ℝ} : 0 < e → e < c →
    Light H.amb c m (fun n => H.pkt (m.point n) e)
  contact {p} : E.Good p → ∀ {F : NF} (s : Sector F (some p)) {P Q l δ e D},
    P ∈ E.rational F → Q ∈ E.rational F → 0 < l → E.contact s.lift (P-Q) = l →
    0 < δ → 0 < e → D = δ * l →
    W.part s.zone (H.red p D) (H.spec p D (H.pkt Q (e+δ))) ≤ H.spec p D (H.pkt P e)
  interpolate {p} : E.Good p →
    ∀ {F : NF} (s : Sector F (some p)) {k : ℕ} {R} {P : Fin k → E.Point KB} {l z d e D : ℝ} {X},
    R ∈ E.rational F → (∀ i, P i ∈ E.rational F) → 0 < l →
    Cloud R P s.lift l → 0 < z → z < d → d < k * e → 0 < e → D = d * l →
    X ≤ (H.red p D).full → (∀ i, X ≤ H.spec p D (H.pkt (P i) e)) →
    W.part s.zone (H.red p D) X ≤
      (W.place p).power ((d-z)*l) (H.red p D) ⊔ H.spec p D (H.pkt R z)

end Wing

/-- Pair of bundles for the diagonal argument. -/
structure Duo (W : Coh) [W.Zonal] (E : Curve) where
  Ps : GoodSet
  B : Box
  a : ℝ
  c : ℝ
  V : Kite W E
  H : Wing W E
  v : V.Laws Ps B a
  light : V.Light B a
  h : H.Laws c

namespace Duo
variable (D : Duo W E)

abbrev amb := D.V.amb * D.H.amb
abbrev gen := W.η.ob D.amb

abbrev cross (X Y : W.G.Cut) := D.V.gen.qprod X D.H.gen Y

def flag (u : ℝ) := D.V.age u * D.H.gen.full
def dual (P : E.Point KB) (y z : ℝ) := D.cross (D.V.pkt P y) (D.H.pkt P z)

def rect (u : ℝ) (P : E.Point KB) (y z : ℝ) :=
  D.cross (D.V.age u ⊔ D.V.pkt P y) (D.H.pkt P z)

abbrev L := D.B.nuHi * D.a + D.c
abbrev region := Set.Icc 0 D.B.h

def Forces : Prop :=
  Forcing D.B D.a D.c D.flag (fun i : E.dyadic => D.dual i.val)

def Result : Prop :=
  DiagBound D.B D.a D.c (fun _ => True) len D.gen.full D.flag
    (fun u (i : E.dyadic) => D.rect u i.val)

end Duo

class ForceTheory : Prop where
  forces {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E) : D.Forces

class DuoTheory : Prop where
  result {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E) :
    D.V.Uniform D.B → 0 < D.B.h → D.Result

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
