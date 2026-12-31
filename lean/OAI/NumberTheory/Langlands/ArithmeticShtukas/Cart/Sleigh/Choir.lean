module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.Simulcast
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Sampling methods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

open Venue

-- Control unfolding for scene venues.
set_option backward.isDefEq.lazyProjDelta false

variable {L : Lab ι}

abbrev chorus (s : Sleigh U M p D ι) (L : Lab ι) (i) := center (s.rear L i)

variable {s : Sleigh U M p D ι} (h : s.Sings L)

namespace Sings
include h

lemma crew [U.CI] [Finite ι] : Crew U (s.chorus L) :=
  ⟨inferInstance,inferInstance,h.bounded⟩

lemma fare : Fare (center (s.front L)) (s.family L).book (s.scan L) :=
  h.echo.toPassport

lemma samples : (s.family L).Samples s.lift ((gens (s.front L)).pre s.forget)
    (fun i => gens (s.rear L i)) (s.scan L) :=
  h.echo.issues

lemma total : Graph.Dap.Total U.f s.lift :=
  h.valid.total _

variable [U.CI] [Finite ι] [BookLaw] [Price.InitialAPI]
variable {W : I → Venue L} {g : ∀ i, (s.chorus L i).C ⟶ (W i).C}
  (w : Crew U W) (r : ∀ᶠ i in U.f, Fare (s.chorus L i) (W i) (g i))

include w r

omit [BookLaw] [Price.InitialAPI] in
private lemma pool : PoolLeg U (s.chorus L) W (.id _) g 1 :=
  ⟨h.crew,w,(Route.enters_id L).toSafe,r.mono fun _ v _ hz => v.quotes hz⟩

lemma out_fare :
    Fare (center (s.front L)) (mix U W)
      (s.scan L ≫ mixMap U (s.chorus L) W g) :=
  Fare.trans h.fare ⟨(h.pool w r).safe, fun hz => (h.pool w r).leg hz⟩

lemma out_samples :
    (Catalog.family U W).Samples s.lift ((gens (s.front L)).pre s.forget)
      (fun i => (gens (s.rear L i)).post (g i).h)
      (s.scan L ≫ mixMap U (s.chorus L) W g) :=
  h.samples.via h.total w.stock.inPrint.valid (h.pool w r).via

lemma out_unique [SealLaw]
    {F} (a : Fare (center (s.front L)) (mix U W) F)
    (b : (Catalog.family U W).Samples s.lift ((gens (s.front L)).pre s.forget)
      (fun i => (gens (s.rear L i)).post (g i).h) F) :
    s.scan L ≫ mixMap U (s.chorus L) W g = F :=
  Fare.equal (h.out_fare w r) a h.trim w.stock.inPrint.bench
    (fun _ hz => Seal.Mode.complete _ (w.stock.inPrint.complete hz)) h.dense
    ((h.out_samples w r).unique w.stock.inPrint.valid b)

end Sings
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
