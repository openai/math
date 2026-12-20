module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NearZero
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Sqrt

/-!
# Deep volumes and descent
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {p : ℕ} [Fact p.Prime]

structure Good (f : Family (Line.win p)) {d : ℕ} (b : f.A.TanBasis (Fin d)) (j : ℕ) : Prop where
  sound : (f.deep b j).Sound
  near : Sel.NearZero f (f.deep b j)
  torsFree : Module.IsTorsionFree ℤ (f.deep b j).loc.ker
  fin : Finite (f.deep b j).Q
  card : (Nat.card (f.deep b j).Q : ℚ) =
    (Line.B p).volume f.N.G (Line.ends p) * (p : ℚ) ^ ((2*j - 1) * d)
  geo_bij (v : Bool) (n : ℕ) (hn : n.Coprime p) :
    Function.Bijective (fun x : (f.deep b j).geo v => n • x)

class Package : Prop where
  eventual {p : ℕ} [Fact p.Prime] (f : Family (Line.win p)) {d : ℕ}
    (b : f.A.TanBasis (Fin d)) (fg : Module.Finite ℤ f.Aη.ratPt) :
    ∀ᶠ j in atTop, Good f b j
  kills {p : ℕ} [Fact p.Prime] (f : Family (Line.win p)) {d : ℕ}
    (b : f.A.TanBasis (Fin d)) (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ AddCommGroup.primaryComponent (f.deep b (C*m^2)).Q ℓ,
      ℓ ^ m.sqrt • x = 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
