module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.HeroLaw.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auctioneer

/-!
# Bare auctions at the authorized ration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


namespace Broker

variable [GeneralizedBooleanAlgebra M] {br : A.Broker b a M}
    {P : Profile A.gov} {r : A.Ration P.i M} {o : Outfit e P w}

lemma checkin [Auctioneer] (auth : br.Accredits) (d : A.Drift)
    (u : br.Issued w P r) (k : o.Racket b a)
    {x y} (lx : P.lo ≤ x) (ly : P.lo ≤ y) :
    (br.showDeal r o x y).Plays A.bank := by
  have c := auth.clear u
  refine Auctioneer.bare c.ready d.inert c.sound c.active c.good c.punch d.high d.high
    (x := o.front.star) (y := o.back.star)
    o.front.mount o.back.mount (opens o.front.pin) (opens o.back.pin) ?_
  intro i j
  have hx : P.lo ≤ i.w o.front.pin := lx.trans i.ok.sel
  have hy : P.lo ≤ j.w o.back.pin := ly.trans j.ok.sel
  have high := tier_wide c.sound i.ok.live j.ok.live (k.pinX ▸ hx) (k.pinY ▸ hy)
  exact ⟨high,high⟩

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
