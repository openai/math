module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Funds

/-!
# Motion on letterheads

At movements, matching tray and plan coordinates,
in distance under the passive specialization.
Also the positive-primitive preservation certificate
for these matches.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission Couture WireSys Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev Note (b : U.Branch V) (p : Route I J X Y)
    (m : (B.theme S (fun _ : I => X)).Records) (n : (B.theme S (fun _ : J => Y)).Records) :=
  ∀ᶠ i in U.f, (facet (b.over i) (p i)).Valid (b.over i) ∧
    (∀ᶠ j in (b.over i).f, (m i).tray = (n j).tray) ∧
    ∀ A, A ⊆ (m i).tray.sigils → (facet (b.over i) (p i)).rel ((m i).plan A) (fun j => (n j).plan A)

variable [Serre.Available.{0}] [Reamp.{0}]
variable {h : Hallway M g} {d : RankDress X.op M} {b : U.Branch V}
  {w : J → Look M Y} {p : Route I J X Y}

lemma Funded.note [RankQuotients.{0}] {k} (f : Funded h d b w p k) {v v' s G m n r}
    (a : k.Air v v' s G m n r) :
    Note b p m n := by
  obtain ⟨rfl,g⟩ := f
  filter_upwards [solvent g a] with i q
  exact ⟨Crystal.valid (Crystal.of_op (Crystal.of_comp q.1)),
    q.2.1.reaches.mono (fun _ t => t.2), q.2.1.runs⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
