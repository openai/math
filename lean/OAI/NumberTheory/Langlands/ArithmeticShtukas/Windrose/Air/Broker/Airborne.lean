module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Propel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Broker.Hot

/-!
# Launch via auction and propulsion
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

variable {br : A.Broker b a M}

structure Stamina (br : A.Broker b a M) (e : A.Spool) : Prop where
  stocked : br.Stocked
  prices ⦃w : Coord g⦄ : lot b a w → ∀ lo, ∃ t : Fare g, t.OK a.v br.pr w ∧ lo ≤ t.card.g
  rides : ∃ k : br.Sextant, k.Offers ∧ k.Propels e

variable [Theme.GrowLaw] [CoreLaw]
    {Yf : A.Feed Y} {Xf : A.Feed X} {Ω : M}
    (k : br.Boarding Yf Xf s Ω) (h : Stamina br e)
include k h

lemma can_call : (br.book e).Allows b a :=
  fun _ l =>
    let ⟨_,p,_⟩ := h.prices l 0
    call k h.stocked p l

lemma can_rotate : (br.book e).Rotates a.v := by
  rintro w z _ _ le ⟨P,r,o,u,l,rfl⟩ ⟨P',r',o',u',l',rfl⟩
  obtain ⟨_,_,wind⟩ := wind k
  obtain ⟨t,p,g⟩ := h.prices u'.land (max P.pass.card.g P'.pass.card.g)
  obtain ⟨f,offer,go⟩ := h.rides
  obtain ⟨g,g'⟩ := max_le_iff.mp g
  exact br.weathervane l l' (add_le_add_left g _) (add_le_add_left g' _) le
    (Sextant.ride wind k.drift.inert u.land u'.land le p offer go
      l.license.mast l'.license.mast
      (offer.bought u (p.mono le) g) (offer.bought u' p g'))

lemma airborne [GeneralizedBooleanAlgebra M]
    (closed : Pair.Bank.Closed A.bank)
    (latch : Latch e.d) (duel : Duel A.bank e.A)
    (valid : ∀ ⦃w P r⦄ ⦃o : Outfit e P w⦄,
      br.Issued w P r → o.Racket b a →
      ∀ ⦃x y⦄, P.lo ≤ x → P.lo ≤ y → (br.showDeal r o x y).Valid A.bank) :
    br.Launch Yf Xf s Ω e := by
  have pre := preflight k closed
  have hot : (br.book e).Heated Yf Xf b a s Ω := by
    rintro w _ ⟨P,r,o,u,l,rfl⟩
    exact warm k l (fun _ _ lx ly =>
      ⟨(k.drift.day l.license.front).plays _ _,(k.drift.day l.license.back).plays _ _,
        closed, valid u l lx ly⟩)
  exact ⟨pre,fun _ _ t => outfit k e t, can_call k h, hot,
    (can_rotate k h).clearance pre latch duel hot⟩

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
