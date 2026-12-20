module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.InverseLength
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Transfer

/-!
# Flattening an iterated ultraproduct
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}
variable [UPTheory] [∀ i, Small.{1} (κ i)] [Small.{1} ι] [Small.{1} Ω]
variable [∀ w, (C w).Reg]
local notation "W" => fubiniOn U V z

variable [hz : Fact (fubiniOn.Inj z)]

instance : (fubini U V z C).ObBijective := ⟨bijective_fubini_ob hz.out⟩
instance : (fubini U V z C).IsEquiv := fubini_isEquiv hz.out

variable (U V z C) in
/-- Strict inverse to Fubini. Requires `[Fact (fubiniOn.Inj z)]`. -/
abbrev unfubini := (fubini U V z C).inverse

theorem unfubini_ob (hx : Fits W X) :
    (unfubini U V z C).ob (ob U (fun i => ob (V i) (fun j => X (z i j)))) = ob W X := by
  rw [← fubini_ob hx]
  exact Map.inverse_ob ..

theorem unfubini_arr (hf : FitsArr W f) :
    (unfubini U V z C).arr (arr U (fun i => arr (V i) (fun j => f (z i j)))) = arr W f := by
  rw [← fubini_arr hf]
  exact Map.inverse_arr ..

theorem unfubini_cut (ha : FitsCut W A) :
    (unfubini U V z C).cut (cut U (fun i => cut (V i) (fun j => A (z i j)))) = cut W A := by
  rw [← fubini_cut ha]
  exact Map.inverse_cut ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
