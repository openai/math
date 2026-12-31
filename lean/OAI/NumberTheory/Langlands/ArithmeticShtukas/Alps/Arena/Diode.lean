module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office.Drip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Juice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reamer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tint

/-!
# Bare arena residue equipment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

lemma palette_drip (bare : a.Pale) (ab : Aboard a.old.st a.office.lamp) :
    a.office.Drip where
  bright i := ⟨(ab.furnished i).rich⟩
  low := bare.lo
  melt i := by
    change a.j.τ (t.here (x.host i)) i = 0
    rw [bare.season]; rfl

omit [AddCommGroup D] in
lemma palette_narrower {G : I → ℝ}
    (le : ∀ i, Cloud.normalize (a.H i) ≤ Cloud.normalize (G i)) :
    (a.rd.guard a.v G).Narrower a.paper.guard U :=
  ⟨Eventually.of_forall fun i _ _ _ _ => t.ink_res _ _ _ (le i) _⟩

omit [AddCommGroup D] in
lemma palette_float {r} (hr : a.crew r) :
    r.Float U (Reamer.eyes a.office.toViewer) := by
  rcases hr with h | ⟨z,_,h⟩ <;> rw [h]
  · exact (a.kiosk.float :)
  · exact (a.kiosk.float_turns _ :)

lemma palette_sun (bare : a.Pale) {β : a.Ballot} (basic : (a.edict β).Basic)
    {T : Turnip a.engine} (juicy : T.Juicy (a.edict β)) :
    Plumb.Sun (a.edict β) a.hedge T where
  station := rfl
  guard := rfl
  basic := basic
  juicy := juicy
  alive := bare.live

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
