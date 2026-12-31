module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Burst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Jitter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamBasic

/-!
# Finite echo tester: picking packets

"Finite": for one test before transfer; possibly infinite objects,
finite packet of subedges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Light

variable [Burst]

/-- Nominal fee on the first axis. -/
def sticker (S : Finset (Place ℚ)) (p : ℕ) : Pin :=
  ∑ v ∈ S, (p : ℝ)^cost • Pin.base v

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure Radar (J : Type) where
  R : Rates K
  S : Finset (Place ℚ)
  X : TimeGroup K → Matrix J J ℝ

namespace Radar

variable {J : Type} (r : Radar K J) (p : ℕ) (e : Seam K)

def delta (p : ℕ) : ℝ :=
  let m : ℕ := 10 * p
  Real.exp (-(m * √m))

/-- Target enhanced resolution of samples with respect to a fixed label. -/
def ultraviolet (p : ℕ) : ℝ := Real.exp (-((p : ℝ)^10 / (Real.log p)^2))

structure Reads (c : Comb K) : Prop where
  ok : c.OK r.R
  seam (z) : c.P z = e z
  fee : c.fee = sticker r.S p
  side : c.side = false
  loss : c.loss ≤ delta p
  sampled (i j : J) : c.Sampled (fun z => r.X z i j) (delta p / 2)
  extra (h : Burst.high = true) (b : ∀ z, e z ≤ Real.log p) :
    c.loss ≤ ultraviolet p ∧ ∀ i j, c.Sampled (fun z => r.X z i j) (ultraviolet p / 2)

def Sharp (c : Comb K) : Prop :=
  r.Reads p e c ∧ ∀ c', r.Reads p e c' → c.r ≤ c'.r + 1

def bland : Comb K where
  I := Unit
  P := 0
  F _ := 0
  tag _ := 1
  side := false
  fee := 0
  r := 0

open scoped Classical in
/-- Pick a (near-)minimal-width sampling comb if possible. -/
def comb : Comb K :=
  if h : ∃ c, r.Sharp p e c then h.choose else bland

def span : ℝ := |(r.comb p e).r|

lemma span_nonneg : 0 ≤ r.span p e := abs_nonneg _

def jitter (i j : J) : Jitter (2 ^ p)
    (fun t => factor p * r.X ((r.comb p e).tag t) i j)
    (fun t => ((r.comb p e).F t).moment) :=
  Classical.choice (Jitter.nonempty (pow_pos (by decide) _) _ _)

def offset (i j : J) : ℝ := (r.jitter p e i j).offset

/-- Rounding with a fixed jitter across the teeth. -/
def sample (i j : J) (t : (r.comb p e).I) : ℤ :=
  ⌊factor p * r.X ((r.comb p e).tag t) i j + r.offset p e i j⌋

end Radar

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
