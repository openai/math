module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Enlarges.Larger
import OAI.NumberTheory.Langlands.LatticeModifications.RulerGo
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Validating cups once for many layouts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

variable {L' : Layout S}

structure Layout.TestInc (L L' : Layout S) : Prop where
  roles : L.rolesTest ⊆ L'.rolesTest
  region : L.regionTest ≤ L'.regionTest

namespace Layout.TestInc

variable (h : L.TestInc L') (z : Bow x) (F : Face)
local notation "e" => z.edict F L
local notation "E" => z.edict F L'

include h

theorem enlarges : (e).program.Enlarges (E).program :=
  Edict.Subcut.enlarges («e» := (E)) (a := fun _ => L.rolesTest) (s := fun _ => L.regionTest)
    ⟨.of_forall fun _ => h.roles, .of_forall fun _ => h.region⟩

end Layout.TestInc

/-- Recover exact cup syntax, calibration and passivity after enlarging
the tester role and/or region permissions. -/
theorem Cup.Good.dilute (g : a.Good L) (h : L.TestInc L') : a.Good L' where
  calibrated := by
    have k := h.enlarges (p.bow m) F
    refine Ruler.of_pencil g.calibrated.pencil k.tiled.morphism
      (fun t => k.ok (g.calibrated.accepts t))
      (fun f => k.go (g.calibrated.go f)) rfl ?_ g.calibrated.rank g.calibrated.label
    apply heq_of_eq
    funext t u f
    exact (k.map_arrow (p := g.tick t) (q := g.tick u) (g.calibrated.go f)).symm
  passive := g.passive
  width := g.width

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
