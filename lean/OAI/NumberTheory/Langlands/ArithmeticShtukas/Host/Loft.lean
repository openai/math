module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host

/-! Era index in ambient Gauss stock. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Host
open LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev Above (x : Host l y) := x.2.J × Cyc.Pt p
abbrev air (x : Host l y) : UFrame (Above x) := x.2.V.prod x.1.a.g

variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

abbrev Loft := Σ i, Above (x i)
abbrev loft : UFrame (Loft x) := U.bind (fun i => air (x i))
abbrev loftFst : (loft U x).Reindex U := U.bindFst _
abbrev loftFloors := Vesper.floors (fun i : Loft x => (x i.1).1)
def LoftStays (w : Loft x → Venue l y) : Prop :=
  ∀ᶠ i in (loft U x).f, (x i.1).1.Guest i.2.2 f.slots (w i)

lemma loft_ae :
    ∀ᶠ i in (loft U x).f, (chart p).val i.2.2 ∈ Set.Ioc (x i.1).1.a.c (x i.1).1.a.C :=
  U.eventually_bind.mpr (.of_forall fun _ =>
    (UFrame.eventually_prod _).mpr (.of_forall fun _ => Display.Band.ae _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Host
