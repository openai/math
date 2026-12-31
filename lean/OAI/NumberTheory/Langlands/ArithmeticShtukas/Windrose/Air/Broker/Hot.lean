module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Weather

/-!
# Heating via auctions and daylight
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false

namespace Broker

variable [CoreLaw] {br : A.Broker b a M} {Ω : M}
    {Yf : A.Feed Y} {Xf : A.Feed X} (k : br.Boarding Yf Xf s Ω)

include k

omit [CoreLaw] in
lemma wind :
    ∃ f, RUp A.gov f ∧ A.gov.Crosswind A.D f a.v :=
  let ⟨_,up,h⟩ := k.drift.sky
  ⟨_,up,h k.valid.vista⟩

omit [CoreLaw] in
lemma preflight (c : Pair.Bank.Closed A.bank) : Preflight Yf Xf b a :=
  let ⟨_,_,h⟩ := wind k
  ⟨k.valid,k.full,k.bal,c,k.y.fair,k.x.fair,_,h⟩

section
variable [Theme.GrowLaw]

lemma spool : Nonempty A.Spool := by
  obtain ⟨_,_,h⟩ := wind k
  have l := lot_base b a k.valid
  obtain ⟨_,m⟩ := raise_mast h l
  obtain ⟨_,_,lic⟩ := license h l m
  exact (k.drift.day lic.front).spool

omit [CoreLaw] in
lemma profile {t} (f : Fare.OK t a.v br.pr w) (l : lot b a w) :
    ∃ P : Profile A.gov, P.Ready br.pr b a w := by
  obtain ⟨_,_,h⟩ := wind k
  obtain ⟨_,m⟩ := raise_mast h l
  exact ⟨_, Profile.clears_plain k.valid f l m⟩

lemma outfit (e : A.Spool) {P : Profile A.gov} (ok : P.Ready br.pr b a w) :
    ∃ o : Outfit e P w, o.Racket b a := by
  obtain ⟨_,up,h⟩ := wind k
  obtain ⟨jx,jy,l⟩ := ok.license up h
  obtain ⟨x,s⟩ := (k.drift.day l.front).install (e := e) ⟨_,ok.land.lefts⟩
  obtain ⟨y,t⟩ := (k.drift.day l.back).install (e := e) ⟨_,ok.land.rights⟩
  exact ⟨⟨x,y,jx,jy⟩, congrArg Subtype.val s, congrArg Subtype.val t,l⟩

lemma call (s : br.Stocked) {t} (f : Fare.OK t a.v br.pr w) (l : lot b a w) :
    ∃ c : Cabin e M w, (br.book e).booked c := by
  obtain ⟨_,p⟩ := profile k f l
  obtain ⟨_,r⟩ := s p
  obtain ⟨_,o⟩ := outfit k e p
  exact ⟨_,_,_,_,r,o,rfl⟩

end

variable {P : Profile A.gov} {r : A.Ration P.i M}
    {o : Outfit e P w} (wear : o.Racket b a)

include wear

omit [CoreLaw] in
lemma summary : (br.cabin r o).Summary b a s Ω :=
  fun j i => stipend_law wear.license.lot k.vol
    (Face.White.supports i.ok.live) (Face.White.supports j.ok.live)

lemma warm [GeneralizedBooleanAlgebra M]
    (up : ∀ ⦃x y⦄, P.lo ≤ x → P.lo ≤ y → (br.showDeal r o x y).Plays A.bank) :
    (br.cabin r o).Warm Yf Xf b a s Ω := by
  have l := wear.license
  have x := k.drift.day l.front
  have y := k.drift.day l.back
  refine ⟨l,⟨y.plays _,x.plays _,?_⟩, summary k wear,
    x.emits k.dim l.lot.xslot, y.emits k.dim l.lot.yslot,
    x.heated k.x l.front k.full.right _, y.heated k.y l.back k.full.left _⟩
  intro u v lx ly
  rw [cabin_deal]
  exact (up lx ly).swap.valid

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
