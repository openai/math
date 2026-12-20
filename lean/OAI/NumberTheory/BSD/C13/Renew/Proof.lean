module

public import OAI.NumberTheory.BSD.C13.Advance
public import OAI.NumberTheory.BSD.C13.Renew.Fan
public import OAI.NumberTheory.BSD.C07.Persistence.Transfer
public import OAI.NumberTheory.BSD.C12.Spine.Aligned
public import OAI.NumberTheory.BSD.C13.Assemble
public import OAI.NumberTheory.BSD.C13.Realize.API

/-!
# Advancing after alignment

Now invoke extension and assemble the translation milestone.
First we prove that each kit reborn via a vertical extension retains success:
this combines renewal and packet persistence with preservation of calibration
along the extension with spectator.
-/

namespace OAI.NumberTheory.BSD.C13
open C07

section

variable [RFClosed] {S T : ArithSys} {E : RankCircuits.EC.Geo} {G : PhaseGroup}
    {κ : Type} [Finite κ] {D : Kit S E G κ} {K : ℝ}
    {P : Probes E S.A.N} {Q : Probes E T.A.N}
    {R : Rot (S.goodEnv E) G} {R' : Rot (T.goodEnv E) G}

private theorem good (hd : D.Success K P R) : D.Good K R :=
  ⟨hd.toValid, hd.good⟩

variable [Kit.CalTransfer] [Horiz.PktAPI]

private theorem persist (f : S.Plus T) (hf : f.factor = 1)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (l : P.Link f.base.F.N Q)
    (hd : D.Success K P R)
    (r : Renewal R R' (f.map E)) :
    (D.reborn (good hd) r).Success K Q R' := by
  let D' := D.reborn (good hd) r
  let k : Kit.Link f D D' := ⟨D.rebornLink _ r, D.rebornMark _ r, D.rebornMask _ r⟩
  have hc : (f.map E).PacketCompat 1 := hf ▸ f.packetCompat E
  have hd' : D'.Valid K :=
    hd.toValid.transfer k (D.reborn_pkt (good hd) r hc)
  exact ⟨hd', fun A => (r.obj (D.obj (good hd) A)).good,
    hd.calibrated.transfer k hf hd.toValid hd' hp hq l⟩

private theorem success {e : S.Ext T} {i : Axis}
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N) (l : P.Link e.F.N Q)
    (hd : D.Success K P R)
    (v : VerticalExt E i R R' (e.plus.map E) T.k) :
    (D.reborn (good hd) v.renew).Success K Q R' := by
  let f := e.plusAmp ((v.J.eval 0).nobj (v.neutral_J .zero))
  have hf : f.factor = 1 := v.rank_J
  exact persist f hf hp hq l hd v.renew

end

section
variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C13.Assemble]
  [_root_.OAI.NumberTheory.BSD.C13.JointAPI] [_root_.OAI.NumberTheory.BSD.C13.RealizeAPI]
  [_root_.OAI.NumberTheory.BSD.C07.Kit.CalTransfer] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]
  [_root_.OAI.NumberTheory.BSD.C13.RaysAPI] [_root_.OAI.NumberTheory.BSD.BLex.ScoreAPI]
  [_root_.OAI.NumberTheory.BSD.InduceAPI] [_root_.OAI.NumberTheory.BSD.BagAPI]

/-- Assembly, once we have both arithmetic systems, probes and rotations,
and both horizontal rays and vertical extensions with aligned mixed scores.

First promote to a single bank. Then work *per direction* and renew the kits,
granting exactly the joint module input to Assembly. -/
private theorem fromFan {X : Case} {G : PhaseGroup} {S T : ArithSys}
    (p : Payload S X.E G) (q : Payload T X.E G) (e : S.Ext T)
    (hp : p.probes.Link e.F.N q.probes)
    [p.r.Rich]
    (tests : T.Tests)
    (a : Fan (X := X) T.k q.probes p.r q.r (e.plus.map X.E)) :
    Milestone X := by
  obtain ⟨F, hf, hv⟩ := a.energy q.probes_good
  suffices ∃ C, 0 < C ∧ Supply F C by
    obtain ⟨C, hC⟩ := this
    exact ⟨T, F, C, tests, hC⟩
  refine Assemble.supply X T G q.probes F p.K q.probes_good hf.refs hf.diag ?_
  intro dir
  obtain ⟨v, hv⟩ := hv dir
  intro d hd
  let D := p.kit d hd
  have hD : D.Success p.K p.probes p.r := p.success d hd
  let D' := D.reborn (good hD) v.renew
  have hD' : D'.Success p.K q.probes q.r :=
    success p.probes_good q.probes_good hp hD v
  obtain ⟨J, hj, hc⟩ := JointAPI.build v hd D (good hD) (good hD')
  have hr := RealizeAPI.realize v F dir hd D (good hD) (good hD') hv J hc
  exact ⟨D', J, hD'.toValid, hD'.calibrated, hj, hr⟩

end

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C13.Assemble]
  [_root_.OAI.NumberTheory.BSD.C13.JointAPI] [_root_.OAI.NumberTheory.BSD.C13.RealizeAPI]
  [_root_.OAI.NumberTheory.BSD.C07.Kit.CalTransfer] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]
  [_root_.OAI.NumberTheory.BSD.C13.RaysAPI] [_root_.OAI.NumberTheory.BSD.BLex.ScoreAPI]
  [_root_.OAI.NumberTheory.BSD.InduceAPI] [_root_.OAI.NumberTheory.BSD.BagAPI]
  [_root_.OAI.NumberTheory.BSD.C12.Configure] [_root_.OAI.NumberTheory.BSD.DiagramAPI]
  [_root_.OAI.NumberTheory.BSD.VerticalExtAPI]

public theorem advance : Advance where
  step X h := by
    obtain ⟨S, G, p, law, I, s, tests, goal⟩ := h
    obtain ⟨c⟩ := C12.Configure.get s tests
    let := c.rich
    let := c.rich'
    obtain ⟨a⟩ := c.aligned goal
    have split : (p.deck law).Split p.r := ⟨rfl, rfl⟩
    obtain ⟨f⟩ := a.fan (X := X) split c.setting
    exact fromFan p c.q c.ext c.probe c.tests f

end OAI.NumberTheory.BSD.C13
