module

public import OAI.NumberTheory.Beal.SpectralBound.Test
public import OAI.NumberTheory.Beal.SpectralBound.PrimeErrors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration NumberField Real OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Off the distinguished set there is no contribution to the spectral bound,
and no ramification. -/
structure Covers (s : Input K) (small : Finset (FinPlace K)) : Prop where
  flag (v) : v ∉ small → (s.flag v).Null
  delta (v) : v ∉ small → s.δ v = 0
  disc (v) : v ∉ small → v.abv (discr K) = 1

/-- Fixed setup for small-place estimates. -/
structure Scene (s : Input K) where
  small : Finset (FinPlace K)
  covers : Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.band.width < t
  t_lt : t < U
  flag_lt (v) : (s.flag v).w / 2 < t
  flag_add_lt (v) : t + (s.flag v).w / 2 < U
  /-- Shallow marker depth -/
  low : ℝ
  low_pos : 0 < low
  /-- Local balancing correction -/
  loss : FinPlace K → ℝ
  /-- Required modulus -/
  M : ℕ
  M_pos : 0 < M

variable {s : Input K}

def Scene.gain (z : Scene s) (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K *
    (2 * s.band.len * z.t + (s.flag v).psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * log (v.abv (discr K)) -
    4 * z.loss v

variable {q : ℕ} {A : Type}

/-- Conditions on a snapshot to record comparisons. -/
structure Ready (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ) : Prop where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal (x : A) : 0 ≤ S.d x
  top (x : A) : 4 * (S.d x + z.U) ≤ S.top
  ceil (x : A) : S.d x + z.U ≤ H
  len (x : A) (a : Slot K) : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

variable [Fintype A]

/-- Either marker budget or a slight overestimate, allowing the band enlargement. -/
def capAt (S : State s q A) (l : ℝ) : ℝ :=
  2 * (s.band.len + 3 * S.P.angle.η) * l *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

def shallow (S : State s q A) (l : ℝ) : Test K S.P.env :=
  S.marks.scale (l / S.top)

/-- Exact comparison record on a snapshot. -/
structure Record (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  neutral (F : Finset (FinPlace K)) : Disjoint z.small F →
    (∑ v ∈ z.small, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.flagTest z.U z.t v))) +
      (∑ v ∈ F, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.pureTest z.U z.t))) ≤
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom
  archive (v) :
    S.cost (W v) S.archive ≤ S.cost C S.archive
  archivePlus (v : FinPlace K) :
    v.place.weight * (S.cost C (S.archivePlus m H) -
      S.cost (W v) (S.archivePlus m H)) ≤ S.κ * S.oldMarks.fee / S.denom
  recession (v) (T : Test K S.P.env) : T.Taps → ∀ l : ℝ, 0 ≤ l → l ≤ S.top →
    S.cost (W v) (S.marks + T) ≤ S.cost (W v) (shallow S l) +
      (1 - l / S.top) * S.cost C (S.marks + T) + (l / S.top) * S.cost C T
  near (v) : v ∈ z.small →
    S.cost (W v) (shallow S z.low) ≤ capAt S z.low - 4 * z.loss v
  far (v) : v ∉ z.small →
    S.cost (W v) (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime
  exchange (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive

/-- Ability to record the comparisons, for suitable setup. -/
def Source (s : Input K) (C : TestPrice K) : Prop :=
  ∃ z : Scene s,
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A) (m : ℕ) (H : ℝ),
      Ready z S m H → ∃ W, Record z S m H C W

end OAI.NumberTheory.Beal.SpectralBound
