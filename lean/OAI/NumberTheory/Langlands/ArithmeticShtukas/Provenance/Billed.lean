module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Edition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Filmed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Legitimate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.PaysOff

/-!
Legitimate editions with open highways that pay are filmed.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable [Evaluators K]

variable {G : GGov g L} {D : Depot L}
variable (d : Donor K) (Q : Service g.setup L d.p)
variable (h : Q.GHitch K G (loose g)) (a : Q.film.Tariff D)
variable (p : Spark g) (c : Multiplier)


variable {R : RGov g K L} (u : Traffic R G (loose g))
variable (t : Maker G) (η : (g.d.High → TimeGroup K) → (t.C D ⟶ t.C D))

abbrev motors (z : Fin g.n → ZF K g.ι) := Maker.shift u (g.start z)

/-- Named parameters in the criterion. -/
abbrev Billed :=
  Filmed G D Q p c (motors u) (exposes d Q h c) (pays d Q a p c)

lemma edition_triple :
    t.edition D η d Q h a c =
      triple (t.enter D) (η ∘ g.start) (wage d Q h a t.p c t.i) := rfl

variable {d Q h a t η u}
variable {S : Finset Nat.Primes} {q : Fuel}

theorem filmed_edition [Theme.GrowLaw] (l : D.BasicLaw) (high : GUp G q (loose g))
    (s : FullLicense G D) (air : u.Open S) (pay : PaysOff d Q h a)
    (w : t.Legitimate D u η) :
    Billed d Q h a t.p c u (t.edition D η d Q h a c) := by
  rw [edition_triple]
  apply Itinerary.filmed
  exact ⟨safe_rank high, maker_board l high s t, t.short,
    legitimate l high s air w,
    pay t.p c t.i t.short t.full t.speed⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
