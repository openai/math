module

public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Payload.Trace
public import OAI.NumberTheory.BSD.C07.Separator.Hereditary

/-!
# Raw payload

Like `Payload`, except phases have not yet been normalized to an
equidistributing group. Separator estimates need to persist after
this normalization, for propagation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo}
  {κ : Type} [Finite κ]

structure Kit.Raw (D : Kit S E ⊤ κ) (K : ℝ) (P : Probes E S.A.N)
    (R : Rot (S.goodEnv E) ⊤) : Prop extends D.Valid K where
  candidate (A) : (D.mask A).Candidate R
  hereditary (A) : (D.mask A).HereditarySep R
  calibrated : D.Calibrated P (fun g => g)

theorem Kit.Raw.mono {D : Kit S E ⊤ κ} {K K' P R}
    (h : D.Raw K P R) (hle : K ≤ K') : D.Raw K' P R :=
  ⟨h.toValid.mono hle, h.candidate, h.hereditary, h.calibrated⟩

structure PayloadRaw (S : ArithSys) (E : Geo) where
  probes : Probes E S.A.N
  probes_good : probes.Good S.k.N
  r : Rot (S.goodEnv E) ⊤
  trace : r.Trace E
  K : ℝ
  kit (n : ℕ) (hn : 0 < n) : Kit S E ⊤ (Fin n)
  raw (n hn) : (kit n hn).Raw K probes r

end OAI.NumberTheory.BSD.C07
