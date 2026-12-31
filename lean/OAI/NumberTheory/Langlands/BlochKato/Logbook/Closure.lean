module

public import OAI.NumberTheory.Langlands.BlochKato.Logbook.Statement
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure

import OAI.NumberTheory.Langlands.BlochKato.Logbook.Wrapper
import OAI.NumberTheory.Langlands.BlochKato.OrdersOfVanishing
import OAI.NumberTheory.Langlands.BlochKato.EquivariantFormula
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.ReliableClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build.ConcreteClosure

/-! # Logbook theorem -/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Logbook

open ArithmeticGeometry.Langlands WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

section

open Charter Period.Classic
open scoped FF.Canonical
attribute [local instance] Sen.tateH0

variable (p : ℕ) [Fact p.Prime]

private abbrev crystal : Crystal (Build.beaker p) where
  C := crystalline p
  poly := .refl _
  gal := C.act
  constant := S.embed_incl
  mon _ := rfl
  restrict := C.embed_act

private theorem comparisons :
    Kernels (crystal p) := by
  intro E G _ _ _ _ Y i hi
  exact ⟨test_of_PT (C.rep i) (fun _ _ => rfl) (fun c => (kernels Y i hi c).1),
    test_of_PT (BdR.rep i) (fun _ _ => rfl) (fun c => (kernels Y i hi c).2.2)⟩

end

public theorem proved : Statement := by
  exact assemble Charter.reliable
    (fun p _ => ⟨_, _, Charter.Build.standard p, comparisons p,
      fun v => Charter.Build.sound p v⟩)
    scalarBasics centralOrder mixedOrder artinBasics artinOrder

end OAI.NumberTheory.Langlands.BlochKato.Logbook
