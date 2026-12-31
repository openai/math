module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ovation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip

/-!
# Regular and generic encores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Filter _root_.Topology Rush

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F} {W : Hanger g} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {b : U.Branch V} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {d : Donor W.T.K} {hd : d.p ∉ g.S₀}
  {deck : Deck U}

lemma encore_regular (theta : (W.scope d hd).theta = g.frob d.F)
    (o : (W.Q d hd).ROvation d (W.rHitch d hd))
    {c : County g W.T.K I} {p : c.Port}
    {y} {T : J → Terrain (W.scope d hd) y} (a : p.Arrives d b x T)
    {δ} (e : Tendsto p.offset U.f (𝓝 δ))
    (done : ∀ {K} {Z : UFrame K} (c : V.Branch Z) {w}, c.Far w →
      W.hall.Done W.rdress (b.trans c) (W.visa d ∘ w) (W.ferry d hd))
    {m} :
    (W.rSeat c x deck m).Encore d.eval b T (W.ferry d hd) (g.clock.vol δ) := by
  intro K Z k w f
  have a' : p.Arrives d (b.trans k) x (T ∘ k.base) :=
    ⟨a.eligible,a.donor,k.tendsto.eventually a.matches_ae⟩
  exact ⟨a'.fitting theta,f.lim,
    done _ (f.post (stageStep Z)),
    o.finale a' e (f.pre b)⟩

lemma encore_generic {S : Finset Nat.Primes} {s : Stage g.d.N}
    (o : (W.Q d hd).GOvation d S (W.gHitch S s d hd))
    {e : Excursion g W.T.K s I} {k y z}
    (a : e.Exposure S b k x y) (ed : e.d = d)
    (done : ∀ {K} {Z : UFrame K} (c : V.Branch Z) {w}, c.Far w →
      W.hall.Done (W.gdress S s) (b.trans c) (W.visa d ∘ w)
        (W.probe S s (W.τ s) d hd (e.drives b k ∘ c.base)))
    (t : Tendsto e.pre U.f (𝓝 z)) {m} :
    (W.gSeat S s x deck m).Encore d.eval b (g.lagSites (W.scope d hd) k y)
      (W.probe S s (W.τ s) d hd (e.drives b k)) (g.clock.vol (g.lag s z)) := by
  intro K Z c w f
  exact ⟨(a.fitting (W.scope d hd) (by rw [ed])).reindex c.reindex,
    f.lim,done _ (f.post (stageStep Z)),
    o.finale a ed t f⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
