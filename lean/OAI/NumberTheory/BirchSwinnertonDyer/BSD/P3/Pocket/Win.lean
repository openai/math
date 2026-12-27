module
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Accounting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Game.Recover

/-!
# Pocket: playing the game

Putting both halves together: from compatible solution readings
get the Euler game. Then the Euler argument (also given a course).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket.Furnace.Ready
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P κ : Type*} [Fintype I] [LinearOrder I] [Preorder P] [LinearOrder κ]
  {V : Finset ℝ} {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  {F : Furnace E S k r} (h : F.Ready)

include h in
/-- Compatibility gives the Euler game, including recovery map. -/
theorem play [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    [PreservesLimitsOfSize.{0,0} (embedding C)] (g : k.Legal) : Nonempty (Game E k (r.price V) g) := by
  exact ⟨{
    D p := h.D p
    drop le := h.drop le
    drop_self := h.drop_self
    drop_trans l l' := h.drop_trans l l'
    Y p a := h.row p a true
    L := h.L
    bill_Y p a := (h.bills p a).1 true
    bill_L p a := (h.bills p a).2
    account := h.account
    easy {m p q a} le step := ⟨h.easy_drop le step, h.Ldrop le a, h.easy_L le step, h.easy_kernel le step⟩
    hard {m p q a} le step := ⟨h.hard_drop le step, h.rowDrop le a true,
      inferInstanceAs (Epi (h.rowDrop le a true)), h.hard_cokernel le step⟩
    asleep := h.asleep_D
    marker := h.marker
    complete := h.complete g
    measure := h.measure
    measure_drop le := h.measure_drop le
    detect := h.detect_measure g
    collar := h.collar_measure g
  }⟩

end BSD.P3.Pocket.Furnace.Ready

/-!
## Pocket: winning
-/

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {V : Finset ℝ} {E : Faces V ⥤ C}

/-- Ambient cohomology (simplex grading). -/
abbrev ambientH (E : Faces V ⥤ C) (i : ℤ) :=
  (((simplex V).offset (-1)).cochain E).homology i

/-- The truncated estimate. -/
def Win (E : Faces V ⥤ C) (budget : ℝ) : Prop :=
  (∀ i : ℤ, i ≤ V.card - 4 → FinLen (ambientH E i)) ∧
    |∑ i ∈ Finset.range (V.card - 3), (-1)^i * flen (ambientH E i)| ≤ 14 * budget

variable {I P : Type*} [Fintype I] [Preorder P] {k : Kit I P}
  {price : Finset ℝ → P → I → ℝ} {g : k.Legal}
  [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  [PreservesLimitsOfSize.{0,0} (FM.embedding C)]

theorem Game.win (G : Game E k price g) {budget}
    (course : k.Course V price budget) : Win E budget := by
  let D := G.D (g.depth 0)
  have e (i : ℤ) (hi : i ≤ V.card - 4) : Nonempty (ambientH E i ≅ ambientH D i) := by
    have := G.recover course (Solver.full V) i hi
    let e := asIso ((Solver.co (Solver.full V) i).map (G.measure (g.depth 0)))
    exact ⟨e⟩
  constructor
  · intro i hi
    exact ((G.cheap (g.depth 0) course.base).fin (Solver.full V) i).iso (e i hi).some.symm
  refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_))) (G.estimate course)
  intro i hi
  rw [Finset.mem_range] at hi
  rw [flen_iso (e i (by omega)).some]
  rfl

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
