module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Suit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Link
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Signal
public import OAI.NumberTheory.Langlands.UFrame.UltraDiag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Link.LinkPrint
import OAI.NumberTheory.Langlands.Stock.Step.StepAmp

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Extending a horizontal square into the stage at a frame. -/

open WireSys
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω}
  {k : PackOn D K} {S T : WireSys K}
  {V : WireSys K}
  [Serre.Available.{0}]
  {I : Type} {U : UFrame I}
  (s : Suit k S) (t : Suit k T)
  (q : Session U t.w t.scale)
  (j : WireSquare s.m.wire (stage (y := t.slot) q).wire)

omit [Serre.Available.{0}] in
theorem Suit.stair [Reamp.{0}] [HasWireExtensions.{0}] (e : S.Emb T) :
    Nonempty (s.Stair t e) := by
  obtain ⟨z,h⟩ := WireSquare.exists_cut s.m.dense ((t.m.cut.comp e).comp s.m.read)
  obtain ⟨l⟩ := link s.full s.dance t.dance z
  exact ⟨l.gate,l.moves,(show Nonempty _ from h ▸ l.relay s.core_full).some⟩

@[expose] section

structure Plaza where
  power : Socket k (stage (y := t.slot) q)
  signal : Signal t.power power
  step : Link s.power power (U.diagStore Ω) j

theorem plaza [Reamp.{0}] : Nonempty (Plaza s t q j) := by
  obtain ⟨p,S,d⟩ := exists_signal (q := q) t.power _
    (q.amplifier_dances t.power.amp t.dance (U.diagStore Ω)
      (fun _ => rfl) (fun _ => rfl))
    (q.amplifier_close_sub t.power.amp)
  obtain ⟨l⟩ := link s.full s.dance d j
  exact ⟨p,S,l⟩

namespace Plaza

variable {s t q j}
  (p : Plaza s t q j)
  {l : Suit k V} {e : V.Emb S} (a : l.Stair s e)

abbrev gate : Gate s.w q.stock := p.step.gate

theorem moves (n) : p.gate.Moves n (U.cls fun _ => n) := p.step.moves n

theorem bridge (f : I → V.Spec T)
    (h : ∀ {X} (u : V.pred X),
      j.cut (s.m.cut (e u)) =
        (Stack U _).sub ((stage (y := t.slot) q).wire X)
          (fun i => t.m.cut ((f i).sp u))) :
    Nonempty (Bridge q (a.gate.seq p.gate) (fun i => l.specialize t (f i))) := by
  obtain ⟨r⟩ := p.step.relay s.core_full
  refine Beacon.bridge l.core_full (a.relay.seq r) ?_
  exact p.signal.beacon _ (fun v => h (l.m.read v)) (fun i => l.specialize_close t (f i))

end Plaza
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
