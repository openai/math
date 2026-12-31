module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Guide
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Draw

/-!
# Horizontal promotion criteria (Floors to actuals)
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

structure RPromo (d : Donor K) (Q : Service g.setup L d.p) (r : Q.RHitch R)
    (a : Hitch.Guide r) : Prop where
  proper : r.Proper
  passage {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
      {c : County g K I} {p : c.Port} {x y} {T : J → Terrain Q.scope y}
      {D : Deck U} :
    p.Arrives d b x T → D.Under x.shape →
    (r.cable b (fun _ => ())).Passage b D (R.rPatch c x) (Q.film.patch T)
  forge {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {W} :
    b.Far W →
    (r.shift b (fun _ => ()) W).Ignited (R.coupon I) (fun j => Q.dials (W j)) ∧
      a.Ready b (fun _ => ()) W

structure GPromo (d : Donor K) (Q : Service g.setup L d.p) (S : Finset Nat.Primes)
    (h : Q.GHitch K G s) (a : Hitch.Guide h) : Prop where
  passage {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
      {e : Excursion g K s I} {k x y} {D : Deck U} :
    e.Exposure S b k x y → e.d = d → D.Under x.shape →
    (h.cable b (e.drives b k)).Passage b D (G.gPatch x)
      (Q.film.patch (g.lagSites Q.scope k y))
  forge {I J M : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame M}
      {b : U.Branch V} {c : V.Branch Z} {e : Excursion g K s I} {k x y W} :
    e.Exposure S b k x y → e.d = d → c.Far W →
    (h.shift (b.trans c) (e.drives b k ∘ c.base) W).Ignited
      (G.coupon I) (fun m => Q.dials (W m)) ∧
      a.Ready (b.trans c) (e.drives b k ∘ c.base) W

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
