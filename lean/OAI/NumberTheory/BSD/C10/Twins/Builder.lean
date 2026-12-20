module
public import OAI.NumberTheory.BSD.C10.Twins.Display
public import OAI.NumberTheory.BSD.C10.Scan.Success
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Reactor.Good
public import OAI.NumberTheory.BSD.Central.Deck.PlotStory

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage

class TwinBuilder : Prop where
  build {G : PhaseGroup} {A D : Deck G}
      {a : Actual A} [a.engine.Good] [a.engine.N.Master] [a.engine.Queryable]
      {Ω : Sample} {X : XSystem a.engine Ω}
      {ι : Type} {forget : ι → Ind} {u : Ultrafilter ι} [UFree u]
      {p : A.Plot D} {s : D.Shop ι} {b : s.Flashback p.story}
      {P : Carrier a.engine.L s.M} [P.Good] {O : Outer X P} [O.Good]
      {sq : Transport.Square forget (fun _ => .id _) P.F a.engine.P b.PM}
      {S : Spool forget a.engine.P P b.PM} {σ : Scan A S.piece} :
    s.toScreenRate = ⟨u, BareRate.base u⟩ →
    sq.IsMonoidal → S.Compatible sq → σ.Success S u O →
    ∃ π, O.Film π ∧ π.Good ∧ Nonempty π.Display

end OAI.NumberTheory.BSD.C10
