module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintClip

/-!
# Informed state families under products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint

open Epoch Cuts Template VerticalSystem
variable {N : Type} [Nontrivial N] [VerticalSystem]

variable {c : LocalScene p N} {R : Reserve c.frame c.reader}
variable {X Y : Type} [Finite X] [Finite Y]

abbrev Knows (R : Reserve c.frame c.reader) (S : Study Gr) (V : Set (BLine Gr))
    (x : Gr → State c.D.data X) := R.Informed S V (fun z => (x z).val)

structure Band (R : Reserve c.frame c.reader) (S : Study Gr) (V : Set (BLine Gr))
    (x : Gr → State c.D.data X) : Prop where
  knows : Knows R S V x
  clear z : Cuts.Clear c (x z)
  cost z : (x z).val.price = (x 0).val.price

variable (law : R.Law)

omit [Nontrivial N] [VerticalSystem] in
lemma Band.pull {x : Gr → State c.D.data X} (b : Band R S V x)
    (law : R.Law) (e : Y ≃ X) :
    Band R S V (fun z => (x z).pull e) where
  knows := b.knows.pull law _
  clear _ := (b.clear _).pull _
  cost z := by rw [price_pull,price_pull,b.cost z]

variable [Literal.Helpers]

omit [Nontrivial N] [VerticalSystem] in
lemma knows_iSup (law : R.Law) {I : Type} [Finite I]
    (x : Gr → I → State c.D.data X)
    (h : ∀ i, Knows R S V (fun z => x z i)) :
    Knows R S V (fun z => ⨆ i, x z i) := by
  classical
  have aux (s : Finset I) : Knows R S V (fun z => ⨆ i ∈ s, x z i) := by

    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iSup_false,iSup_bot]
      exact Reserve.Informed.const law _
    | insert i _ _ ih =>
      simp only [Finset.mem_insert,iSup_or,iSup_sup_eq,iSup_iSup_eq_left]
      exact (h i).mul ih law
  let _ := Fintype.ofFinite I
  simpa using aux Finset.univ

omit [Nontrivial N] [VerticalSystem] in
lemma bandCrowd (law : R.Law) {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    {x : Gr → ∀ i, State c.D.data (A i)}
    (h : ∀ i, Band R S V (fun z => x z i)) :
    Band R S V (fun z => crowd (x z)) where
  knows := knows_iSup law _ fun i => (h i).knows.pull law _
  clear z := Cuts.Clear.crowd fun i => (h i).clear z
  cost z := by
    let _ := Fintype.ofFinite I
    rw [price_crowd _ (fun i => (h i).clear z),price_crowd _ (fun i => (h i).clear 0)]
    simp only [fun i => (h i).cost z]

end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
