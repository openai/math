module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import Mathlib.Analysis.InnerProductSpace.PiL2


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable [Field K]

namespace Capacity

/-- Product tensor parametrized by control symbol at `o`. -/
@[instance_reducible] def tensor {U C J : Type} [Finite U] [Finite C] [Finite J]
    (o : P) (u : U → P) (v : U → C → J → K) : Ten P K :=
  ((Box.leg o C).prod (Box.legs u fun _ => J)).tensor fun x => ∏ᶠ i, v i x.1 (x.2 i)

end Capacity

/-- Common-control tensor data and quantitative estimates. -/
structure Capacity {P K : Type} [NormedAddCommGroup P] [Field K] (F : TF P K) (ε : ℝ) where
  /-- parties -/
  U : Type
  /-- control symbols -/
  C : Type
  /-- per-party alphabet -/
  J : Type
  [finU : Finite U]
  [finC : Finite C]
  [finJ : Finite J]
  [neU : Nonempty U]
  [neC : Nonempty C]
  [neJ : Nonempty J]
  /-- bits per party -/
  L : ℕ
  u : U → P
  v : U → C → J → K
  norm (i) : ‖u i‖ = 1
  L_pos : 0 < L
  logL : Nat.card U * Real.log (1 + L) ≤ ε * L
  logC : Real.log (Nat.card C) ≤ ε * Nat.card U * L
  cardJ : 2 * Nat.card J ≤ 2 ^ L
  high : (↑((1-ε) * Nat.card U * L * Real.log 2) : WithBot ℝ) ≤ F (Capacity.tensor 0 u v)

namespace Capacity

attribute [instance] finU finC finJ neU neC neJ

variable [NormedAddCommGroup P] {F : TF P K} {ε : ℝ}

abbrev V (a : Capacity F ε) : Ten P K := tensor 0 a.u a.v

theorem V_nz (a : Capacity F ε) : a.V.NZ :=
  (F.ne_bot_iff _).mp ((WithBot.bot_lt_coe _).trans_le a.high).ne'

end Capacity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
