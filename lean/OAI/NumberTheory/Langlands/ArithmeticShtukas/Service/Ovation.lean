module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Promo
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tune

/-!
# End API: finales of horizontal promotions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {R : RGov g K L} {G : GGov g L}

namespace Service

structure ROvation (d : Donor K) (Q : Service g.setup L d.p)
    (r : Q.RHitch R) : Prop where
  promo : ∃ a, Q.RPromo d r a
  finale {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
      {c : County g K I} {p : c.Port} {x y} {T : J → Terrain Q.scope y} {δ W} :
    p.Arrives d b x T → Tendsto p.offset U.f (𝓝 δ) → b.Far W →
    Q.film.Finale ⊤ ⊤ (R.coupon I) Q.dials g.dimensions
      (R.rPatch c x) x.shape T W (Q.rEnd r b W)
      (slotScale (g.clock.vol δ))

structure GOvation (d : Donor K) (Q : Service g.setup L d.p)
    (S : Finset Nat.Primes) (h : Q.GHitch K G s) : Prop where
  promo : ∃ a, Q.GPromo d S h a
  finale {I J M : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame M}
      {b : U.Branch V} {c : V.Branch Z} {e : Excursion g K s I} {k x y z W} :
    e.Exposure S b k x y → e.d = d → Tendsto e.pre U.f (𝓝 z) → c.Far W →
    Q.film.Finale ⊤ ⊤ (G.coupon I) Q.dials g.dimensions
      (G.gPatch x) x.shape (g.lagSites Q.scope k y ∘ c.base) W
      (Q.gEnd h (b.trans c) (e.drives b k ∘ c.base) W)
      (slotScale (g.clock.vol (g.lag s z)))

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
