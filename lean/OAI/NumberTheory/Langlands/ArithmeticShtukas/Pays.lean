module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reunion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill

/-!
# Healthy bonus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {v : EraStock G} {p : Spark g} {A : Face}

abbrev Gov.work (G : GGov g L) (p : Spark g) (A : Face) :=
  G.bureau.request () A p.colors

def EraStock.Sound (v : EraStock G) : Prop :=
  ∀ {I : Type} (U : UFrame I) (d) {p : Spark g} {A : Face},
    p.Short → p.face ⊆ A →
    (v.years d).Dawn U (v.coupon d) g.dimensions (G.workPatch p A) A

namespace Bonus

structure Honest (B : Bonus D v) (p : Spark g) (A : Face) (M : ℝ) : Prop where
  charge {I : Type} {U : UFrame I} (d ν : I → Multiplier) {i : G.Pad U} :
    G.Works p A i →
    IsCharge (C := (v.hub D d p.face i).C.triCat) (B.read d ν p A i)
  funds {I : Type} {U : UFrame I} (d ν : I → Multiplier) {i : G.Pad U} :
    G.Works p A i →
    (v.hub D d p.face i).Funds (orth p.face).base M (B.read d ν p A i)

structure Regular (B : Bonus D v) (p : Spark g) (A : Face) : Prop where
  honest : ∃ M, B.Honest p A M
  walk {I : Type} {U : UFrame I} (d ν : I → Multiplier) {i j : G.Pad U} :
    G.Works p A i → G.Works p A j → i.tempo ≤ j.tempo →
    (D.walk (v.years d) (G.workPatch p A) p.face A i j).pull
      (B.read d ν p A j) = B.read d ν p A i
  base {I : Type} {U : UFrame I} (d ν : I → Multiplier) {i : G.Pad U} :
    G.Works p p.face i → G.Works p A i →
    B.read d ν p A i = B.read d ν p p.face i

  echo {I J : Type} {U : UFrame I} {V : UFrame J} (f : V.Reindex U)
     (d ν : I → Multiplier) {i : G.Pad U} {t : Tempo V} :
    G.Works p A i → G.Works p A (i.piece f t) → i.tempo.Sync f t →
    (D.echo (v.years d) f p.face i.data).pull
      (B.read (d ∘ f) (ν ∘ f) p A (i.piece f t)) = B.read d ν p A i
  samples {I J : Type} {S : J → Type} {U : UFrame I} {V : UFrame J}
    {Z : ∀ j, UFrame (S j)} (f : (V.bind Z).Reindex U)
    (d ν : I → Multiplier) {i : G.Pad U} (t : ∀ j, Tempo (Z j)) :
    V.CI → Function.Bijective f →
    G.Works p A i →
    (∀ᶠ j in V.f, G.Works p A (i.piece (f.piece j) (t j))) →
    (∀ᶠ j in V.f, i.tempo.Sync (f.piece j) (t j)) →
    B.read d ν p A i = Lab.Venue.bill (A := v.hub D d p.face i) V
      (D.crowd (v.years d) f p.face i.data).A
      (D.scan (v.years d) f p.face i.data)
      (fun j => B.read (d ∘ f.piece j) (ν ∘ f.piece j) p A (i.piece (f.piece j) (t j)))

def Pays (B : Bonus D v) : Prop :=
  ∀ {p : Spark g} {A : Face}, p.Short → p.face ⊆ A → B.Regular p A

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
