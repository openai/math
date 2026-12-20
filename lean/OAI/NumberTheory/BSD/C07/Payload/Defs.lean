module

public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Payload.Trace
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C07.Haar.Pin

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
  {κ : Type} [Finite κ]

structure Kit.Success (D : Kit S E G κ) (K : ℝ) (P : Probes E S.A.N)
    (R : Rot (S.goodEnv E) G) : Prop extends D.Valid K where
  good (A) : (D.mask A).Good R
  calibrated : D.Calibrated P (fun g => g)

theorem Kit.Success.mono {D : Kit S E G κ} {K K' P R}
    (h : D.Success K P R) (hle : K ≤ K') : D.Success K' P R :=
  ⟨h.toValid.mono hle, h.good, h.calibrated⟩

structure Payload (S : ArithSys) (E : Geo) (G : PhaseGroup) where
  probes : Probes E S.A.N
  probes_good : probes.Good S.k.N
  r : Rot (S.goodEnv E) G
  trace : r.Trace E
  eqDist : r.EqDist
  standard : G.Standard
  K : ℝ
  kit (n : ℕ) (hn : 0 < n) : Kit S E G (Fin n)
  success (n hn) : (kit n hn).Success K probes r

end OAI.NumberTheory.BSD.C07
