module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.AdeleRat
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
public import OAI.NumberTheory.Langlands.GField
public import Mathlib.Tactic.DeriveFintype

/-!
# Fixed number field parameters of a string scanner

These do not pin a chamber or a donor; the leg names and clock shapes
remain fixed across changes of order, species, tags etc. Physical
coordinates always refer to this layout, not to those changing data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace FieldSetup

set_option backward.isDefEq.respectTransparency.types false in
inductive Part
  | std
  | dual
  | triv
  | extra
  deriving DecidableEq, Inhabited, Fintype

open Matrix

/-- An adelic basis matrix for specifying away lattice in the faithful
representation. The natural number specifies the range of bad primes,
not a minimal conductor. -/
structure Binding (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  gauge : GL ι (Adele ℚ)
  arch : GeneralLinearGroup.map Adele.real gauge = 1
  good (p : Nat.Primes) : ¬ p.val ∣ m →
    Whole (GeneralLinearGroup.map (Adele.padic p.val) gauge) ∧
    Whole ((GeneralLinearGroup.map (Adele.padic p.val) gauge)⁻¹)

/-- Preferred list of matrix entries for basic Lie coordinates. Invalid
requests are ignored (`FieldSetup.lie`). -/
structure OculusRows (ι : Type) (g : ℕ) where
  src : Fin g → ι
  dst : Fin g → ι

end FieldSetup

open FieldSetup

/-- Static shape, level and field data (using an auxiliary Galois splitter).

`conductor` should be away from the donor; by default we use principal congruence
level at this modulus. With `tilt` we instead use stabilizer of prescribed lattice
(standard at primes away from the conductor). See `LatticeModifications.FieldSetup.Guild`. -/
structure FieldSetup (F : Type) [Field F] [NumberField F] where
  n : ℕ
  conductor : ℕ
  hn : 2 ≤ n
  hb : 0 < conductor
  split : GField
  emb_nonempty : Nonempty (F →ₐ[ℚ] split)
  Leg : Type
  [legs : Fintype Leg]
  [legDec : DecidableEq Leg]
  aux : PanelData
  tilt : Option (Binding
    (Part × Fin n × Fin (Module.finrank ℚ F)) conductor) := none
  eyes : Option (OculusRows
    (Part × Fin n × Fin (Module.finrank ℚ F))
    (n ^ 2 * Module.finrank ℚ F - 1)) := none

namespace FieldSetup

attribute [instance] legs legDec

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

instance : NeZero S.n := ⟨(lt_of_lt_of_le (by decide) S.hn).ne'⟩
instance : NeZero S.conductor := ⟨S.hb.ne'⟩

abbrev E : Type := S.split
abbrev Emb := F →ₐ[ℚ] S.E
abbrev clock := S.aux.clock S.n S.Leg

/-- Rational basis coordinates for the faithful representation. -/
abbrev Main := Part × Fin S.n × Fin (Module.finrank ℚ F)

/-- Physical coordinates, also used on rational lattices. -/
abbrev Idx : Option S.clock.Aux → Type
  | none => S.Main
  | some i => Fin (S.aux.dim i + 1)

instance : (s : Option S.clock.Aux) → Fintype (S.Idx s)
  | none => inferInstanceAs (Fintype S.Main)
  | some i => inferInstanceAs (Fintype (Fin (S.aux.dim i + 1)))

instance : (s : Option S.clock.Aux) → DecidableEq (S.Idx s)
  | none => inferInstanceAs (DecidableEq S.Main)
  | some i => inferInstanceAs (DecidableEq (Fin (S.aux.dim i + 1)))

instance : Nonempty S.Main := by
  have : NeZero (Module.finrank ℚ F) := ⟨Module.finrank_pos.ne'⟩
  unfold Main
  infer_instance

instance (s : Option S.clock.Aux) : Nonempty (S.Idx s) := by
  cases s <;> unfold Idx <;> infer_instance

end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
