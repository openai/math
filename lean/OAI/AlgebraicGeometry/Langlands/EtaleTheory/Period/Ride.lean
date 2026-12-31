module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.ProDescent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Echo
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Cache

/-! The realization of constant torsion coefficient proper-site classes in étale cohomology. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

variable (X : Spc) {M N P : Ab}

abbrev bus (M : Ab) := (Sh.const etale X M).derived

def fieldTrip (M : Ab) : (plain X M).Hom (Sh.const etale X M).psh where
  app u := .mk' (fun x => ⟨fun _ => x, Sh.const_mem etale u x⟩) (fun _ _ => rfl)
  natural _ _ _ := rfl

def embark (M : Ab) : (cache X M).Hom (bus X M) :=
  (Coeff.unit _ etale).comp (fieldTrip X M).one

lemma embark_weave (f : M →+ N) (x) :
    (Sh.constHom etale X f).derived.atX.f 0 (item (embark X M) x) =
      item (embark X N) (f x) :=
  (Sh.constHom etale X f).psh.one.R_unit etale 0 ((fieldTrip X M).atX x)

lemma embark_knit (m : M →+ N →+ P) :
    (knit X m).Comm (Sh.constPair etale X m).derived
      (embark X M) (embark X N) (embark X P) :=
  knit_comm _ _ _ _ _ (fun x y =>
    (Sh.constPair etale X m).psh.one.derived_unit etale (𝟙 X)
      (show 0+0=0 from rfl) ((fieldTrip X M).atX x) ((fieldTrip X N).atX y))

abbrev Tickets (i : ℕ) (M : Ab) := (cache X M).HH properSite i

/-- Constant étale cohomology satisfies proper descent at X. -/
def Stop (M : Ab) : Prop := ((bus X M).unit properSite).atX.QI

variable {X} {Y : Spc}

lemma stop [ProperBC] [Concrete] {ℓ n : ℕ} [Fact ℓ.Prime]
    (r : Radar X) (k : ∀ x : M, ℓ^n • x = 0) : Stop X M :=
  proUnit r (ℓ := ℓ) (n := n) (A := Sh.const etale X M) (fun _ => k)

def ride (s : Stop X M) (i) : Tickets X i M →+ Hc etale X i M :=
  (AddEquiv.ofBijective ((bus X M).enter properSite i) (s i)).symm.toAddMonoidHom.comp
    ((embark X M).HH properSite i)

lemma board (s : Stop X M) (i x) :
    (bus X M).enter properSite i (ride s i x) = (embark X M).HH properSite i x :=
  (AddEquiv.ofBijective _ (s i)).apply_symm_apply _

lemma ride_of (s : Stop X M) {i x y}
    (h : (bus X M).enter properSite i y = (embark X M).HH properSite i x) :
    ride s i x = y :=
  (s i).1 ((board s ..).trans h.symm)

lemma ride_stash (s : Stop X M) (t : Stop X N) (f : M →+ N) (i x) :
    ride t i ((stash X f).HH properSite i x) =
      echo etale X i f (ride s i x) := by
  apply ride_of
  rw [← weave f _ (embark_weave X f), ← board s]
  exact ((Sh.constHom etale X f).derived.HH_enter properSite i _).symm

lemma ride_pull (s : Stop X M) (t : Stop Y M) (f : Y ⟶ X) (i x) :
    ride t i ((cache X M).pullH properSite f i x) =
      haul etale i f (ride s i x) := by
  apply ride_of
  refine ((bus X M).pullH_enter properSite f i _).symm.trans ?_
  rw [board]
  exact (embark X M).pullH ..

lemma ride_knit (s : Stop X M) (t : Stop X N) (u : Stop X P)
    (m : M →+ N →+ P) {i j k : ℕ} (e : i+j=k) (x y) :
    ride u k ((knit X m).cup properSite e x y) =
      chord etale X m e (ride s i x) (ride t j y) := by
  apply ride_of
  rw [(embark_knit X m).cup, ← board s, ← board t]
  exact (Sh.constPair etale X m).derived.enter properSite e _ _

lemma ride_enter (s : Stop X M) (x) :
    ride s 0 ((plain X M).enter properSite x) = start etale X x := by
  apply ride_of
  exact ((embark X M).HH_enter properSite 0 ((cache X M).Ob.cls x rfl)).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
