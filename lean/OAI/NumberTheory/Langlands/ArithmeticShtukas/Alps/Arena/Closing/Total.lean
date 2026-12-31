module

public import OAI.NumberTheory.Langlands.Closing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem

/-!
# Closing the activation broker

Combine the different clearance/activation validations:

1. Gale `Tent` verifies the crew,
2. Ψ certifies authority (riseY, renew and produce),
3. PM turns and controls.

Thus crew sound; thus tester good; thus production.
4. Then invoke the switch certificate (gloss).

This wrapper keeps the assembly generic with respect to cases, kits
and their respective imports, requiring as hypotheses only the
listed outputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


namespace Arena

variable [AddCommGroup D]
variable {a : Arena x t s U f D ι} {β : a.Ballot}
variable [Upper.Theorem] [GridLaw]

theorem Closing.total
    (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι)
    (agen : a.Agen)
    (tent : a.vase.Tent a.rd a.v a.H β)
    (riseY : (a.edict β).Rise)
    (renew : (a.edict β).GridRenew (f.light (dims S)))
    (produce : ∀ (B : Playbill a.engine D ι),
        B.edict = a.edict β → B.Stocked (f.light (dims S)) → B.Production L (f.light (dims S)))
    (turns : (a.edict β).Turns False)
    (controls : ∃ d, NearZero (a.edict β) d ∧ a.crew.Controls (a.edict β) d False)
    (gloss : ∀ (p) (B : Playbill a.engine D ι),
        B.edict = a.edict β → B.reader = a.watch p → B.Exterior →
        B.Production L (f.light (dims S)) → B.Polished L (f.light (dims S))) :
    a.Closing β L := by
  have basic := agen.basic β
  have sound : a.crew.Sound (a.edict β) := ⟨basic,riseY,turns,tent.verifies,controls⟩
  have good := Upper.Theorem.good sound
  have rich := renew.rich basic good
  refine ⟨agen,sound,fun p B e r setup ext => gloss p B e r ext (produce B e ?_)⟩
  refine ⟨setup,e.symm ▸ basic,e.symm ▸ riseY,?_,?_⟩
  · rw [e,r]
    exact tent.verifies _ (a.vase.crew_watch a.rd a.v p)
  · change B.edict.program.test.Rich _
    rw [e]
    exact rich

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
