module

public import OAI.NumberTheory.BSD.C12.Configure
public import OAI.NumberTheory.BSD.C12.Spine.Seed
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.C07.Persist
import OAI.NumberTheory.BSD.Central.Arith.Diag

/-! # Diagonal payload propagation at alignment -/

open OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD.C12

private theorem transport_on_k [ArithSys.Build] {S : ArithSys}
    {A : AC} [A.Tensor] [A.Ambient] [A.Ntensor] [A.Scalable]
    {I : Type} {u : Ultrafilter I} (P : AC.Transport u (fun _ => S.A) A) [P.IsLimit]
    {k : A.KLin Kalg} (lin : P.Linear (fun _ => S.k) k) :
    ∃ b : OnK k, Nonempty (ArithSys.TransportData (fun _ => S) b.sys P) := by
  obtain ⟨d, ⟨e⟩⟩ := ArithSys.exists_transport (fun _ => S) P
  have eq : d.k = k :=
    (P.pushKLin_eq _ _ e.linear).symm.trans (P.pushKLin_eq _ _ lin)
  subst k
  exact ⟨⟨d, rfl⟩, ⟨e⟩⟩

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C12.Seed]
  [_root_.OAI.NumberTheory.BSD.Deck.Rotation] [_root_.OAI.NumberTheory.BSD.ArithSys.Build]
  [_root_.OAI.NumberTheory.BSD.AC.TestsWith.Transfer] [_root_.OAI.NumberTheory.BSD.C07.Persist]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.PullEvalGap]

public theorem configure : Configure where
  get {S E G I p h} s ht := by
    obtain ⟨b, ⟨d⟩⟩ := transport_on_k (S := S) s.tr s.linear
    let P : ArithSys.Transport s.u (fun _ => S) b.sys := ⟨s.tr, d⟩
    have : P.IsLimit := s.isLimit
    let e := P.diagId
    obtain ⟨q, ⟨l⟩⟩ := C07.Persist.step p e
    have := q.rich
    exact ⟨{
      toOnK := b
      ext := e
      q := q
      setting := {
        diag := P.diagIdAccompanies
        place := fun p => P.place p.val
        mapPlace := fun p => e.place p.val
        transfer := ⟨e.eMap _, e.compat_eMap _, l.r⟩ }
      probe := l.probes
      rich := p.rich
      rich' := q.rich
      lawful := q.r.isLawful
      tests := ht.map e }⟩

end OAI.NumberTheory.BSD.C12
