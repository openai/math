module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Passkey
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Promo

/-!
# From Seal to promotion

The arrivals and exposure-cable hypotheses here are the two
passive ingress credentials used for promotion. Woven and flying
angles need no qualifications relative to these credentials: we
can first endorse the axes of the active traffic on the entire
Runway, then specialize to appointments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- The two passive ingress assumptions. Activated via Passport. -/
structure Access : Prop where
  visit (d : Donor W.T.K) (hd : d.p ∉ g.S₀) {I J : Type}
    {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {c : County g W.T.K I} {p : c.Port} {x y} {T : J → Terrain (W.Q d hd).scope y}
    {D : Deck U} :
    p.Arrives d b x T → D.Under x.shape →
    ((W.rHitch d hd).cable b (fun _ => ())).Passage b D (W.Rgov.rPatch c x)
      ((W.Q d hd).film.patch T)
  probe {S s} {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {e : Excursion g W.T.K s I} {k x y} {D : Deck U} (hd : e.d.p ∉ g.S₀) :
    g.S₀ ⊆ S → e.Exposure S b k x y → D.Under x.shape →
    ((W.gHitch S s e.d hd).cable b (e.drives b k)).Passage b D ((W.G S s).gPatch x)
      ((W.Q e.d hd).film.patch (g.lagSites (W.Q e.d hd).scope k y))

variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

def rGuide : Rush.Hitch.Guide (W.rHitch d hd) :=
  W.hall.guide W.rdress (W.visa d) (fun _ => (W.visitEmb d hd).spec)

def gGuide (S : Finset Nat.Primes) (s : Stage g.d.N) :
    Rush.Hitch.Guide (W.gHitch S s d hd) :=
  W.hall.guide (W.gdress S s) (W.visa d) (W.pspec S s (W.τ s) d hd)

variable {W}

lemma Seal.rPromo [RankQuotients.{0}] (σ : W.Seal) (a : W.Access) :
    (W.Q d hd).RPromo d (W.rHitch d hd) (W.rGuide d hd) where
  proper := W.hall.visit_proper _ _ _
  passage := a.visit d hd
  forge w :=
    let h := σ.visit d hd w
    ⟨h.ignited, h⟩

lemma Seal.gPromo (σ : W.Seal) (a : W.Access)
    {S} (ss : g.S₀ ⊆ S) (s : Stage g.d.N) :
    (W.Q d hd).GPromo d S (W.gHitch S s d hd) (W.gGuide d hd S s) where
  passage exp eq := by
    subst d
    exact a.probe hd ss exp
  forge exp _ w :=
    let h := σ.probe d hd (σ.drive ss exp) w
    ⟨h.ignited, h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
