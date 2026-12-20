module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LitReady
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LimitHere
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
universe u

namespace Coh.Ultra

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Zonal] {V : Coh} [V.Zonal]
variable (L : Ultra U W V) [L.FractionLaws] [L.Here]

/-- The ultraproduct is compatible with zone projections on reduction cuts. -/
class Parts : Prop where
  cut_part {p : RP} (s : Zone p) {h : ℝ} {hh : 0 ≤ h} {a : L.BLink} {X Y} :
    ((L.place p).red hh a).Cut X Y →
    ((L.place p).red hh a).Cut
      (fun i => (W i).part s (((W i).place p).red h (a.src i)) (X i))
      (V.part s ((V.place p).red h a.tgt) Y)

variable {L}

lemma TLink.Cut.part [L.Parts] {p : RP} {h : ℝ} {hh : 0 ≤ h} {a : L.BLink} {X Y}
    (hx : ((L.place p).red hh a).Cut X Y) (s : Zone p) :
    ((L.place p).red hh a).Cut
      (fun i => (W i).part s (((W i).place p).red h (a.src i)) (X i))
      (V.part s ((V.place p).red h a.tgt) Y) :=
  Parts.cut_part s hx

end Coh.Ultra

namespace C04.Lift

/-- Arithmetic system ultraproduct with compatible trim. -/
class Outer : Prop where
  limit {ι : Type u} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι) [FreeUl U]
    (W : ι → Coh) [∀ i, (W i).Coords] (D₀ : ℕ → ℕ) (h : ∀ i, LitReady D₀ (W i)) :
    ∃ (V : Coh) (_ : V.Coords) (L : Coh.Limit U W V) (_ : L.Here) (_ : L.Parts)
      (T : Coh) (_ : T.Coords) (_ : T.Dense) (_ : T.Trimmed)
      (F : T.Strong V), LitReady D₀ T ∧ F.Trim ∧ F.Coords

end C04.Lift

end OAI.NumberTheory.BSD.RADCOM
