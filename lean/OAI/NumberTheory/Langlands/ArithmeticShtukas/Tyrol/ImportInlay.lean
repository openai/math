module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Inlay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Elbow

/-! # Interpret an inlay lift as a bronze lift -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open Alps
open _root_.CategoryTheory Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {x : Channel l y U V} {f : Face}

def Model.inlay (M : Model t hp s l y)
    (seat : ∀ c, (x.hall c).Forms t) : Inlay hp s x f where
  pod c := M.pod (stage V) _ _ (seat c)
  epic c := M.epic (stage V) _ _ (seat c)
  recore c k ρ := M.recore (stage V) _ _ ρ (seat c) (seat k)

open Icarus

theorem import_inlay {M : Model t hp s l y} {b : Elbow t hp s x f} {k n}
    (load : b.Loaded M k n) (lift : (M.inlay n).Lift b.wing) :
    b.Delivered M := by
  obtain ⟨r,g,a,t,e,h⟩ := lift
  exact ⟨⟨r,n,g⟩, load.status, load.pairs, a, t, e, h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
