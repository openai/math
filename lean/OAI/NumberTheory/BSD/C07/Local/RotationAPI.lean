module

public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Payload.Trace
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C07.Trial.Cross

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

section
variable [RFClosed] {S : ArithSys} {E : Geo}
variable {κ : Type} [Finite κ]

structure Ready (D : Kit S E ⊤ κ) (K : ℝ) (P : Probes E S.A.N) : Prop
    extends D.Valid K where
  calibrated : D.Calibrated P (fun g => g)
  special {a : κ → ℚ} (ha : ∀ i, 0 < a i) :
    (D.mask (.diag a)).Special (S.goodEnv E)
  cross {a : κ → ℚ} (ha : ∀ i, 0 < a i) :
    (D.mask (.diag a)).CrossComm (S.goodEnv E)

structure Forced (P : Probes E S.A.N) (R : Rot (S.goodEnv E) ⊤) : Prop where
  trace : R.Trace E
  raw {η : Type} [Finite η] [Nonempty η] {D : Kit S E ⊤ η} {K : ℝ}
      (h : Ready D K P) {a : η → ℚ} (ha : ∀ i, 0 < a i) :
    (D.mask (.diag a)).Raw R

end

class RotationAPI [RFClosed] : Prop where
  exists_forced {S : ArithSys} [S.A.Dense] [S.A.Trimmed] {E : Geo}
    {P : Probes E S.A.N} (hP : P.Good S.k.N)
    {κ : Type} [Finite κ] [Nonempty κ] {D : Kit S E ⊤ κ} {K : ℝ}
    (h : Ready D K P) :
    ∃ R, Forced (S := S) P R

end OAI.NumberTheory.BSD.C07.Local
