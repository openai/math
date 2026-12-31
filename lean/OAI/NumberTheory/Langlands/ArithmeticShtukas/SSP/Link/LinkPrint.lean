module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Link
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Pad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Printer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Paint.Printing

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Gate of a link admits printers, using pin supply for its underlying passive square. -/

namespace Link
open LatticeModifications.Pins Probability.Langlands.Amal
open WireSys
open scoped Ac
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω S T : Store.{0}} {D : ChartBook Ω}
variable {k : PackOn D K} {x : Case K A Ω} {y : Case K B T}
  {P : Socket k x} {Q : Socket k y} {ρ} {s : WireSquare x.wire y.wire}
  (l : Link P Q ρ s)

theorem moves (n) : l.gate.Moves n (ρ.move n) :=
  fun f => (y.w.pull_move l.gate.j (l.gate.map f) _).symm.trans
    (move_emb l.shift n _ (fun p => (l.move n p).symm) f)

private theorem stamp_eq {X Y} (f : x.w.arr X Y) :
    stamp (y.w.pull s.emb) (X := X) (Y := Y) (l.gate.map f) = l.shift (stamp x.w f) :=
  (stamp_emb l.shift f).symm

private theorem placed (full : P.amp.Full) {X} (p : x.w.sys.pred X) :
    Placed P.amp l.amp p (l.shift p) := by
  obtain ⟨t,u,rfl⟩ := full p
  change Sb (x.wire (k.bat t) ⊗ₒ X) at u
  refine ⟨t,u.obj,u.incl,?_,?_⟩
  · exact congrArg _ ((Mor.push_top _).trans u.range_incl)
  · rw [l.close]
    change l.amp.close t ((s.emb.map u.incl ≫ₐ _).push ⊤) = _
    erw [Mor.seq_push,Mor.push_top]
    rfl

theorem printers [QLinear A] [BannerAPI] [Serre.Available.{0}] [Stock.StepLaw]
    (rich : ∀ r, 0 ≤ r → ∃ X, len A X = r)
    (full : P.amp.Full)
    (dance : P.amp.Dances (.id Ω) x.w.ctrl.storage)
    {core : Ω.Region} (far : FarBank ρ core)
    {Λ : Type}
    (supply : ∀ t : Tuple Λ B, len B t.obj = 1 → Supply s.emb t)
    [y.w.Sound] (h : y.w.F.Scales 1) :
    Printers l.gate ρ.move core h Λ := by
  obtain ⟨d,b,m,v⟩ := far
  refine Paint.printers l.amp
    (fun t ht => BannerAPI.raise rich _ _ (supply t ht) _ full dance)
    d b m ?_ ?_ ?_
  · intro n i j h X p
    exact l.dance.equiv h p
  · intro X Y f
    suffices u : (y.w.pull l.gate.j).stored.Supports (X := X) (Y := Y) dᶜ (l.gate.map f) by
      intro n k c
      rw [← y.w.pull_move, ← y.w.pull_move]
      exact u c
    change (y.w.pull s.emb).stored.Supports (X := X) (Y := Y) dᶜ (l.gate.map f)
    apply (stamp_supports (y.w.pull s.emb) (X := X) (Y := Y) _ (l.gate.map f)).mp
    rw [l.stamp_eq]
    obtain ⟨t,u,e⟩ := full (stamp x.w f)
    erw [← e,l.close]
    exact (l.dance.support t _).mono (v _ (D.tiny t))
  · intro X Y f
    erw [l.stamp_eq]
    exact l.placed full _

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
