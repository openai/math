module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Hull
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Euler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open OAI.NumberTheory.HeckeWeil.AR Energy MeasureTheory

variable {B : Blocks} {v : Dims B}

/-- The parameters (y,L). -/
abbrev Params (v : Dims B) (b : B) := (v b → ℝ) × ℝ

variable {b : B}

def quad (p : Params v b) : Form v := Form.sq v b p.1

def bend (p : Params v b) : Form v := p.2⁻¹ • quad p

structure Valid (D : Form v) (p : Params v b) : Prop where
  small : ‖p.1‖ ≤ 1
  range : p.2 ∈ Set.Icc (1/4) (1/2)
  le : bend p ≤ (2:ℝ)⁻¹ • D

def tilt (D : Form v) (s : ℝ) (p : Params v b) (v' : v b → ℝ) : Params v b :=
  (p.1 - s • (D b).mat.mulVec v', p.2 + s ^ 2 * D.ev b v' v')

/-- Adequate threshold range. -/
structure Covers (K : ℝ) (w : Weights) (D : Form v) (l h : ℝ) : Prop where
  lo : l < w.b - K * D.dot 1
  hi : w.b + w.size + K * D.dot 1 < h
  neg : l < 0
  pos : 0 < h

structure Pulse (v : Dims B) (b : B) where
  s : ℝ
  a : Params v b → ℝ → ℝ
  z : Params v b → ℝ → ℝ
  q : Params v b → ℝ → ℝ
  r : ℝ → ℝ

namespace Pulse

variable (p : Pulse v b) {O : Orchard v} {P : O.Path} {H : P.Hull}

/-- Tilted `q`, i.e. `T_{tilt}/s`. -/
def tilted (D : Form v) (k : Params v b) (w : v b → ℝ) (t : ℝ) : ℝ :=
  p.q k t - (D.ev b w w * p.r t +
    (p.z (tilt D p.s k w) t - p.z k t) / p.s)

/-- Target at the lower threshold. -/
def base (Q : H.Prize) (D : Form v) (l : ℝ) (k : Params v b) : ℝ :=
  O.euler D (quad k) + (quad k).dot Q.degree - l * (quad k).dot (P.d ⊤)

/-- The three witnesses (for unbent and for either bend). -/
structure Witness (Q : H.Prize) (D : Form v) (k : Params v b) (t a z r ε : ℝ) where
  x : H.L × Form v
  y : H.L × Form v
  u : H.L × Form v
  lx : H.Limits x.1 x.2
  ly : H.Limits y.1 y.2
  lu : H.Limits u.1 u.2
  rank : |len x.1 - r| ≤ ε
  dy : dist x.1 y.1 ≤ ε
  du : dist x.1 u.1 ≤ ε
  flat {candidate : H.L × Form _} : H.Limits candidate.1 candidate.2 → Q.score D t candidate ≤ Q.score D t x + ε
  forward {candidate : H.L × Form _} : H.Limits candidate.1 candidate.2 →
    Q.score D t candidate + a / k.2 ≤ Q.score (D + bend k) t y + ε
  back {candidate : H.L × Form _} : H.Limits candidate.1 candidate.2 →
    Q.score D t candidate - z / k.2 ≤ Q.score (D - bend k) t u + ε

structure Laws (Q : H.Prize) (D : Form v) (l h ε : ℝ) : Prop where
  pos : 0 < p.s
  small : p.s ≤ ε
  close {k} : Valid D k →
    ∀ t ∈ Set.Icc l h, p.z k t ≤ p.a k t + ε
  high {k} : Valid D k → p.q k h = 0
  low {k} : Valid D k → base Q D l k ≤ p.q k l + ε
  integrable {k} : Valid D k → IntervalIntegrable (p.a k) volume l h
  release {k w} : Valid D k → Valid D (tilt D p.s k w) →
    ∀ t t', l ≤ t → t ≤ t' → t' ≤ h →
    p.tilted D k w t - p.tilted D k w t' ≤ (∫ r in t..t', p.a k r) + ε
  trident {k} : Valid D k → ∀ t ∈ Set.Icc l h,
    Nonempty (Witness Q D k t (p.a k t) (p.z k t) (p.r t) ε)

end Pulse

variable {O : Orchard v} {P : O.Path}

/-- Arbitrarily accurate pulses for this path hull. -/
def Pulsates (H : P.Hull) : Prop :=
  ∃ K > (0:ℝ), ∀ (Q : H.Prize) (D : Form v), D.PD →
    ∀ {l h}, Covers K Q.toWeights D l h →
      ∀ (b : B), ∀ ε > (0:ℝ), ∃ p : Pulse v b, p.Laws Q D l h ε

end OAI.NumberTheory.BSD.RADCOM.Orchard
