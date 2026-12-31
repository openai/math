module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Axes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-! Term-level estimates for fare transfer. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena


@[instance_reducible]
def wind (a : Arena x t s U f D ι) (μ : I → Marker) : Wind I where
  f := U.f
  scale i := a.j.factor i / a.old.st.unit μ i
  nn i := div_nonneg (a.j.pos i).le (a.old.st.unit_pos μ i).le

namespace Trail
variable (k : a.Trail)

def crestA (i : I) (P : Plate k.office.lamp) (d : Grade) :
    Sb ((k.twins i).fleet.Plain (a.j.level i) d) :=
  (k.twins i).fleet.priceA (a.j.level i) d (fun j => P.fund ⟨i,j⟩ d (Office.file k.engine ⟨i,j⟩ (undeg d)))



structure Bearings : Prop where
  open_ {A} : a.old.st.Open A → k.edict.st.Open (A ∘ Sigma.fst)
  foot {z A μ} : Band.Foot a.old.st z A μ →
    Band.Foot k.edict.st z (A ∘ Sigma.fst) (μ ∘ Sigma.fst)
  units {z A μ} : Band.Foot a.old.st z A μ →
    ∀ᶠ i in (x.burst U).f, k.edict.st.unit (μ ∘ Sigma.fst) i = a.old.st.unit μ i.1
  good : ∀ᶠ i in (x.burst U).f, (k.office.lamp i).Good
  roast {z d} : a.old.head.live z d → (k.office.duo.lo d).Roast k.edict.st z
  files {z d A μ} : a.old.head.live z d → Band.Foot k.edict.st z A μ →
    Mark k.edict.st z A μ ∧ Auth k.edict.st A (fun i => Office.file k.engine i (A i))
  track {z d A μ} : a.old.head.live z d → Band.Foot a.old.st z A μ → a.old.st.Open A →
    ∀ b, (a.wind μ).Dies (fun i => dist
      (k.crest i (a.office.duo.cut d b) (deg (A i)))
      (k.crestA i (k.office.duo.cut d b) (deg (A i))))

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
