module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs

/-! # Rational places in limit -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Here] {V : Coh}
variable (L : Ultra U W V) [L.FractionLaws]

/-- Limit matches places with extended specialization. -/
class Here [V.Here] : Prop where
  places (r : RP) : L.Specializes (fun i => (W i).place r) (V.place r)

lemma place [V.Here] [L.Here] (r : RP) :
    L.Specializes (fun i => (W i).place r) (V.place r) :=
  Here.places r

lemma exists_here [V.Core] [L.PlaceLaws] :
    ∃ d : V.HereData, let := d.here; L.Here := by
  have h (r : RP) : ∃ w, L.Specializes (fun i => (W i).place r) w :=
    PlaceLaws.exists_specializes _ 1 (by simp)
      (Eventually.of_forall fun i => (W i).extended r)
  choose v hv using h
  let d : V.HereData := {
    places := v
    weight := fun r => by
      obtain ⟨i, hi⟩ := (hv r).weight.exists
      simpa using hi.symm
    extended := fun r => (hv r).right
    coprime := fun {r q} ne =>
      PlaceLaws.coprime (hv r).toLines (hv q).toLines
        (Eventually.of_forall fun i => (W i).coprime ne)
  }
  let := d.here
  exact ⟨d, ⟨hv⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
