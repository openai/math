module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis

/-! Analytic realizations on a supported arithmetic pin, via invariant coefficient flags. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Delta P4 P4.Invariant

variable {B : Basin} (d : Datum B) {X Y : SWallet B}

abbrev watch (B : Basin) := SWallet.free B ⋙ Wallet.see B.R.W

abbrev swing (B : Basin) := SWallet.free B ⋙ Wallet.bill _ ⋙ Ban.evalRaw B.R.W.archAQ

/-- The underlying Ban of a supported object agrees by definition
with that of its lattice realization. -/
def turn (d : Datum B) : SWallet B ⥤ FlagBan ℝ B.R.P.up where
  obj X := d.eval B.R.W.archAQ ((SWallet.free B ⋙ Wallet.bill _).obj X)
  map f := (d.eval_pres (ρ := B.R.W.archAQ) (f := f.hom.raw) f.hom.raw_over).lift
  map_id X := (FlagBan.U _ _).map_injective ((swing B).map_id X)
  map_comp f g := (FlagBan.U _ _).map_injective ((swing B).map_comp f g)

theorem turn_U : turn d ⋙ FlagBan.U _ _ = watch B ⋙ Lat.archFunctor _ := by rfl

instance : (turn d).Faithful := by
  have : (turn d ⋙ FlagBan.U _ _).Faithful := by rw [turn_U]; infer_instance
  exact Functor.Faithful.of_comp (turn d) (FlagBan.U _ _)

instance : (turn d).Additive where
  map_add := (FlagBan.U _ _).map_injective (swing B).map_add

theorem turn_tame (f : X ⟶ Y) : Tame ((turn d).map f) := by
  change Tame ((turn d ⋙ FlagBan.U _ _).map f)
  rw [turn_U]
  exact (Wallet.tame _ ((SWallet.free B).map f)).arch

abbrev turns := turn d ⋙ FlagBan.complexify _
abbrev turnY := turns d ⋙ FlagBan.Q _ _

theorem turns_finite (X : SWallet B) : ((turns d).obj X).obj.Finite := by
  change (((turn d ⋙ FlagBan.U _ _).obj X).complex).Finite
  rw [turn_U]
  exact ((watch B).obj X).finite.complex

theorem turnY_finite (X : SWallet B) : ((turnY d).obj X).Finite :=
  FlagBan.Y_finite (turns_finite d X)

theorem turns_tame (f : X ⟶ Y) : Tame ((turns d).map f) :=
  (FlagBan.complexify_preserves _).good (Depth.of_weight (r := fun _ => ()) (turn_tame d f))

theorem turnY_tame (f : X ⟶ Y) : Tame ((turnY d).map f) :=
  (FlagBan.Q_preserves ..).good (Depth.of_weight (r := fun _ => ()) (turns_tame d f))

/-- Fully supported calibrated slot. -/
structure Slot (s : Setting) where
  X : s.SA
  phi : X ⟶ X
  op : s.J → (X ⟶ X)
  compass : Compass s (s.report.obj X) (s.report.map phi) (fun a => s.report.map (op a))

/-- Move the operator package to any spare axis. -/
abbrev Slot.Moves {s : Setting} (u : Slot s) := Moved s u.X u.phi u.op

/-- Local analytic model on any invariant coefficient subquotient. -/
def Slot.pin {s : Setting} (u : Slot s) (d : Datum s.B) : Pin s.R.P.up s.J where
  B := (turnY d).obj u.X
  finite := turnY_finite d u.X
  phi := (turnY d).map u.phi
  op a := (turnY d).map (u.op a)
  phi_tame := turnY_tame d u.phi
  op_tame a := turnY_tame d (u.op a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
