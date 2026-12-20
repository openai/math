module

public import OAI.NumberTheory.BSD.C07.Persistence.Kit
public import OAI.NumberTheory.BSD.C07.Persist
public import OAI.NumberTheory.BSD.C12.Test.API
import OAI.NumberTheory.BSD.C07.Profile.Transfer
import OAI.NumberTheory.BSD.C07.Persistence.PlusEMap

/-!
# Calibration through kit linkage

Calibration comparison does not require tape links or price gains.
Thus this part of persistence too works with the weaker link in renewal.
-/

public section

namespace OAI.NumberTheory.BSD.C07.Kit

open RankCircuits.EC

class CalTransfer [RFClosed] : Prop where
  transfer {S T} {E} {G} {κ : Type} [Finite κ]
    {D : Kit S E G κ} {D' : Kit T E G κ}
    {P : Probes E S.A.N} {Q : Probes E T.A.N}
    {γ K} {f : S.Plus T}
    (h : D.Calibrated P γ)
    (l : Link f D D') (hf : f.factor = 1)
    (hD : D.Valid K) (hD' : D'.Valid K)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (lk : Probes.Link f.base.F.N P Q) :
    D'.Calibrated Q γ

variable [RFClosed] {S T : ArithSys} {E : Geo} {G : PhaseGroup} {κ : Type} [Finite κ]
variable {D : Kit S E G κ} {D' : Kit T E G κ}
variable {P : Probes E S.A.N} {Q : Probes E T.A.N}
variable {K : ℝ} {f : S.Plus T} [CalTransfer]

theorem Calibrated.transfer {γ} (h : D.Calibrated P γ)
    (l : Link f D D') (hf : f.factor = 1)
    (hD : D.Valid K) (hD' : D'.Valid K)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (lk : Probes.Link f.base.F.N P Q) :
    D'.Calibrated Q γ :=
  CalTransfer.transfer h l hf hD hD' hp hq lk

variable {r : Rot (S.goodEnv E) G}
variable [Masks.GenericAPI] [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]

theorem Success.transfer (h : D.Success K P r)
    (l : Link f D D') (hf : f.factor = 1) (hD' : D'.Valid K)
    (hg : ∀ A, (D.mask A).Gain (l.pkt.r A) f.factor)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (lk : Probes.Link f.base.F.N P Q) :
    D'.Success K Q (r.map (f.base.eMap _)) where
  toValid := hD'
  calibrated := h.calibrated.transfer l hf h.toValid hD' hp hq lk
  good A := by
    rw [← l.mask]
    exact (h.good A).transfer _ (D'.pkt.pre A) f.scales (f.compat_eMap _) (hg A)

theorem Success.persist [Horiz.PktAPI] [SlotAPI]
    (h : D.Success K P r) (f : S.Plus T) (hf : f.factor = 1)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (lk : Probes.Link f.base.F.N P Q) :
    (D.persist f).Success K Q (r.map (f.base.eMap _)) :=
  h.transfer (D.link f) hf (h.toValid.persist f hf) (D.gain f) hp hq lk

end OAI.NumberTheory.BSD.C07.Kit

namespace OAI.NumberTheory.BSD.C07

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.Kit.CalTransfer]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.PullEvalGap]
  [_root_.OAI.NumberTheory.BSD.Masks.GenericAPI] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]
  [_root_.OAI.NumberTheory.BSD.SlotAPI] [_root_.OAI.NumberTheory.BSD.Probes.API]

theorem persist : Persist where
  step {S T E G} p e := by
    have lk := p.probes.pushLink e.F.N
    have hq : (p.probes.push e.F.N).Good T.k.N :=
      p.probes_good.api.good_push e.linear.N e.F.N.vol_obj
    exact ⟨{
      probes := p.probes.push e.F.N
      probes_good := hq
      r := p.r.map (e.eMap _)
      trace := fun p' v => p.trace p' _
      eqDist := p.eqDist.map (e.compat_eMap _).pres
      standard := p.standard
      K := p.K
      kit n hn := (p.kit n hn).persist e.plus
      success n hn := (p.success n hn).persist e.plus rfl p.probes_good hq lk
    }, ⟨⟨lk, rfl⟩⟩⟩

end OAI.NumberTheory.BSD.C07
