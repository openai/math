module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-!
# Normalization at a shutter

Even on the nose: chamber nominal volume of the actual
price polynomial in use, at root wage badges. Reference
zero and slot prices grouped on the visible face.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash

open LatticeModifications FieldSetup Supply Wall

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  (r : Sash g l floor)
  {y : ℕ → g.setup.QuakeShape} (t : Terrain l y) (j : ℕ) {c : Face}

-- composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

/-- Exact nominal volume at this terrain's paint, also the
gross measured on the chamber's price (any rig). -/
theorem gross_nominal (X : r.A.Rig) (x : c → ℝ) :
    (r.k.crop X).gross ((r.desk t j c).book.price X x) =
      g.setup.clock.nominal 0 (fun i : c => t.colors i) x := by
  let w := (g.arcDial l c (t.sched.paint c)).width x
  refine (r.k.gross_hrz X w).trans ?_
  refine ((g.arcRise l).volume_split (g.arcRise l).base
    (fun _ => t.sched.paint c x)).trans ?_
  rw [Fintype.prod_unique, Schedule.paint, ClockData.bleed_tint]
  rfl

/-- Prices on arithmetic widths. -/
theorem gross_harvest (X : r.A.Rig) {A : Badges}
    (slot : A.slots = {j}) (vis : A.face ⊆ c) :
    (r.k.crop X).gross ((r.desk t j c).book.price X (fun i => A.width i)) =
      t.sched.harvest A := by
  rw [Schedule.harvest_eq slot, Schedule.yield_eq _ _ vis]
  exact r.gross_nominal t j X _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash
