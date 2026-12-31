module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Checkout
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast

/-!
# Weather of a purchasing trajectory

Width-independent reserved sky at an appointment, meeting the cordial
criterion at year ingress. This low geometry does not include any
stamping hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Supply Oasis Choreo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure Breeze (D : Daylight S) (u : Tune l a)
    (d : Deck U) (f : Face) (sched : I → Schedule S.clock)
    (b : U.Branch V) (T : J → Terrain l fun _ => a)
    (t : Terrain l fun _ => a) (q : ℝ) : Prop where
  sky : u.Sky D V f T t
  cordial : Cordial d f sched b T q
  pos : 0 < q

variable {D : Daylight S} {u : Tune l a}
  {d : Deck U} {f : Face} {sched : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l fun _ => a}
  {t : Terrain l fun _ => a} {q : ℝ}

lemma Breeze.trace
    (h : Breeze D u d f sched b T t q)
    {c : U.Branch Z} {g : L → J} (e : Traces b c g) :
    Breeze D u d f sched c (T ∘ g) t q :=
  ⟨h.sky.reindex ⟨g,e.tends⟩,h.cordial.trace e,h.pos⟩

lemma Breeze.extend
    (h : Breeze D u d f sched b T t q)
    (c : V.Branch Z) :
    Breeze D u d f sched (b.trans c) (T ∘ c.base) t q :=
  h.trace (.extend b c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-! # Weather and rights at checkout -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Supply Oasis Choreo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  {I J L : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame L}

section
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {D : Daylight S} {u : Tune l a}
  {d : Deck U} {f : Face} {sched : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l fun _ => a}
  {t : Terrain l fun _ => a} {q : ℝ}

lemma Breeze.checkout
    (h : Breeze D u d f sched b T t q)
    {j} (pos : 0 < j) :
    Checkout D (u.dial j) d f sched b T t q :=
  ⟨h.sky.approval pos,h.sky.speed_lower,h.sky.sub,h.pos,h.cordial⟩

end

variable {B : Backdrop} [GenericKit.{0}] {X : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable {D : Daylight S} {u : Tune l a}
  {d : Deck U} {f : Face} {sched : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l fun _ => a}
  {t : Terrain l fun _ => a} {q : ℝ}

lemma Breeze.at_route {r : Mission.Run X o l (fun _ => a)}
    {p : WireSys.Fuze X (fun _ : J => o.sys)}
    (h : Breeze D u d f sched (pitch U r) r.site t q) (e : Live r b T p) :
    Breeze D u d f sched b T t q := by
  obtain ⟨_,g,rfl⟩ := e.frame
  exact h.trace g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
