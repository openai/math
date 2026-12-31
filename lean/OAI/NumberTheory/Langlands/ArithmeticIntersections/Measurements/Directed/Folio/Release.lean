module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Slices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Extension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.SingularClosure
import OAI.NumberTheory.Langlands.WeightSum

/-!
# D:prices and D:rules including toolkit
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

/-- Release of a full directed price system on any such book.

* All places of the number field; designation injective with the correct weights.
* The needed central structures are available; then any choices work.
* Prices with all properties simultaneously, for every positive multiplier.
* Toolkit in the same setting, e.g. for divisor budgets, for interpreting size,
  for coverage of flags, for using sums with shift scores.

See measurements:D:prices and measurements:D:rules. -/
structure Release (B : Base) [Full B.R] (F : LField) : Prop where
  regular : B.Regular
  paths : OC.PathAPI
  injective : Function.Injective (B.place F)
  coprime : (placesOf B F).Pairwise Arith.Place.Coprime
  tensor : SlopeTensor B.R
  central : Nonempty (∀ v : placesOf B F, v.val.Central)
  schedule [SlopeTensor B.R] [∀ v : placesOf B F, v.val.Central]
    (N : Type) [Finite N] [Nontrivial N] : Schedule (placesOf B F) N

private theorem schedule_of_elems
    {R : Arith} [Compatible R] [Complete R] [SlopeTensor R] {W : Set R.Place}
    [∀ v : W, v.val.Central] {N : Type} (s : ∃ v, Suitable W v)
    (loc : LocalSingAPI R) (p : HasPrices W N) :
    Schedule W N := by
  let prod : ProductHN R := ⟨fun x y => Bundle.hn_tensor x y⟩
  refine ⟨hasLibrarian p, ?_, ?_, s, inferInstance, loc, prod, slideReady⟩
  · obtain ⟨v,hv⟩ := s
    exact fun h => h.modelable hv
  · obtain ⟨v,hv⟩ := s
    intro x hx c
    rcases eq_or_lt_of_le (show 0 ≤ c by positivity) with rfl|hc
    · rw [hue_zero]
      exact Modelable.zero hx
    exact (models_hn hv hx).scale (by exact_mod_cast hc)

/-- Given ordinary elementary prices and arithmetic tools. -/
theorem release_of {B : Base} [Full B.R] (ho : B.Ordinary)
    (sep : ∃ _ : LengthComplete B.R.N, Separating B.R.N) (F : LField)
    [OrdinaryPricesAPI] (reg : B.Regular)
    (path : OC.PathAPI) (inj : Function.Injective (B.place F)) (loc : LocalSingAPI B.R) :
    Release B F := by
  obtain ⟨st,hc,ce⟩ := OrdinaryPricesAPI.equipment ho F
  refine ⟨reg,path,inj,hc,st,ce,?_⟩
  intro _ _ N _ _
  apply schedule_of_elems _ loc (OrdinaryPricesAPI.prices ho sep F N)
  exact ⟨B.place F Classical.ofNonempty, fun _ hw => hc hw ⟨_,rfl⟩⟩

theorem rational_weight (v : Place (⊥ : LField)) : v.weight = 1 := by
  let j := LField.botEquiv.toRingHom
  obtain ⟨w,rfl⟩ := Place.restrict_surjective (f := j) v
  exact (w.restrict j).weight_le_one.antisymm (w.weight_rat.ge.trans (w.weight_le_restrict j))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
