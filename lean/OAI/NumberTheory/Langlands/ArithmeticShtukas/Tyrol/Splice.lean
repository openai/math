module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Splicing policies for the wedge mesh

* Thin splice: inside a cabin year, first take a cabin index;
  **after** it append an independent copy number (tending to
  infinity), a fresh year and another independent cabin index.
* Thick splice: same slot with the roles of the cabin indices
  reversed, in that we reindex now along the second projection.
* Comparison: along the respective reprojections to the expanded
  cabin, both are recoring the **same** data.
* Repetition: a change in order of taking parameters turns the
  second splice into literal steps by fixed copy number. Then a
  uniform finite subdivision is available on inner frames.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open Alps LatticeModifications Filter

abbrev Span := {x : ℝ // 0 < x}

namespace Splice

variable (c : Cabin)

abbrev fiber :=
  UFrame.omega.bind fun _ => Rush.frame.bind fun _ => c.V

abbrev cabin :=
  (c.V.bind fun _ => fiber c).cabin

abbrev first : (cabin c).Reindex c :=
  c.V.bindFst _

abbrev last : (cabin c).Reindex c :=
  ⟨fun x => x.2.2.2, fun _ h =>
    show ∀ᶠ _ in c.V.f, ∀ᶠ _ in UFrame.omega.f, ∀ᶠ _ in Rush.frame.f, _ from
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => h⟩

variable {I : Type} (U : UFrame I)

abbrev outer := (U.bind fun _ => c.V).bind fun _ => UFrame.omega
abbrev flat := (outer c U).bind fun _ => Rush.frame

abbrev X (I : Type) := Σ _ : (Σ _ : I, c.J), ℕ
abbrev Z (I : Type) := Σ _ : X c I, Rush.Index

abbrev proj : (flat c U).Reindex U :=
  (((U.bindFst fun _ => c.V).comp ((U.bind fun _ => c.V).bindFst fun _ => UFrame.omega)).comp
    ((outer c U).bindFst fun _ => Rush.frame))

abbrev mill (z : Z c I) (j : c.J) : (cabin c).J := ⟨z.1.1.2,z.1.2,z.2,j⟩

abbrev rebracket : (c.burst (flat c U)).Reindex ((cabin c).burst U) :=
  ⟨fun x => ⟨proj c U x.1,mill c x.1 x.2⟩, fun _ h => h⟩

lemma bijective : Function.Bijective (rebracket c U) :=
  let f (y : (cabin c).Rows I) : c.Rows (Z c I) :=
    ⟨⟨⟨⟨y.1,y.2.1⟩,y.2.2.1⟩,y.2.2.2.1⟩,y.2.2.2.2⟩
  Function.bijective_iff_has_inverse.mpr ⟨f,fun _ => rfl, fun _ => rfl⟩

variable (D : DiskChart) (e : Bool)

abbrev pack (a : Span) (n : ℕ) : Pack D c :=
  ⟨fun _ => 1,a.1,a.2,fun _ => ⟨n+1,n.succ_pos⟩⟩

abbrev native (a : I → Span) (n : I → ℕ) : Policy D c I :=
  .slot c (.id _) e (fun i => pack c D (a i) (n i))

abbrev whole (a : I → Span) := native c D e a (fun _ => 0)

abbrev mesh (a : Span) : Pack D (cabin c) :=
  ⟨fun _ => 1,a.1,a.2,fun y => ⟨y.2.1+1, Nat.succ_pos _⟩⟩

variable (a : I → Span)

abbrev thin : Policy D c I :=
  .slot (cabin c) (first c) e (fun i => mesh c D (a i))

abbrev thick : Policy D c I :=
  .slot (cabin c) (last c) e (fun i => mesh c D (a i))

abbrev mid : Policy D (cabin c) I :=
  .slot (cabin c) (.id _) e (fun i => mesh c D (a i))

lemma thin_mid : Policy.Recore (first c) (thin c D e a) (mid c D e a) := .slot ..

lemma thick_mid : Policy.Recore (last c) (thick c D e a) (mid c D e a) := .slot ..

lemma replay :
    Policy.Replay (proj c U) (thick c D e a)
      (native c D e (a ∘ proj c U) (fun z => z.1.2)) :=
  .slot _ _ _ _ (mill c) (rebracket c U).tendsto
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ => rfl)

lemma thin_fiber (a : Span) (j : c.J) :
    Tendsto (fun y => ((mesh c D a).copies ⟨j,y⟩).1) (fiber c).f atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  change ∀ᶠ m in UFrame.omega.f, ∀ᶠ _ in Rush.frame.f, ∀ᶠ _ in c.V.f, n ≤ m + 1
  exact ((eventually_ge_atTop n).filter_mono UFrame.omega_le_atTop).mono fun _ h =>
    .of_forall fun _ => .of_forall fun _ => Nat.le_succ_of_le h

end Splice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
