module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Stowage

/-!
# Stowage in a Fleet of a Twin
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0, 0}]

namespace Hold

variable [Serre.Available.{0}] [Brew]
variable (s : Hold)
variable [QLinear s.A.op.C] [QLinear s.B.op.C]

private abbrev Batch (X Y : s.N) :=
  ∀ i, s.A.op.armor.B.Arr (s.peek i X) (s.peek i Y)

private abbrev lift (X Y : s.N) (f : s.Batch X Y) :=
  s.load X Y (fun i => s.src.eye.map (f i))

private lemma lift_move (X Y : s.N) (m : s.I → s.A.S.Move) (f : s.Batch X Y) :
    s.lift X Y (fun i => s.A.op.armor.B.s.move (m i) (f i)) =
    s.dst.eye.store.move (s.U.cls m) (s.lift X Y f) :=
  Eq.trans (congrArg (s.load X Y) (funext fun _ => s.src.eye.map_move ..))
    (s.load_move ..)

private abbrev viewed (X Y : s.N) (f : s.B.W.Mat Y.unop X.unop) :=
  s.dst.eye.map (s.B.W.mop f)

/-- By eye richness, lift to a through matrix; now clear in the through
category over the brew (positive wires). Taking the coefficient at this
eye gives our fraction, since the ferry is the hold. -/
private lemma clear (X Y : s.N) (α : Mor (s.F X) (s.F Y)) :
    ∃ n : s.Batch X Y, ∃ d : s.Batch Y Y,
      (s.lift Y Y d).IsIso ∧ α ≫ₐ s.lift Y Y d = s.lift X Y n := by
  obtain ⟨f, rfl⟩ := (s.B.op.armor.rich s.w).onto α
  obtain ⟨d, n, ⟨g, h, h'⟩, e⟩ :=
    s.U.bmat_clear s.P Y.unop X.unop (s.B.W.munop f)
  exact ⟨fun i => s.A.W.mop (n i), fun i => s.A.W.mop (d i),
    ⟨s.viewed Y Y g, congrArg (s.viewed Y Y) h', congrArg (s.viewed Y Y) h⟩,
    congrArg (s.viewed X Y) e⟩

end Hold
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

theorem stowage : r.fleet.Stowage w := by
  let b := r.hold w
  let : QLinear b.A.op.C := (keel m x.2).actualQ
  let : QLinear b.B.op.C := (keel m x.2).epQ
  exact r.fleet.stowage_of w b.lift_move b.clear

end Twin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
