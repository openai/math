module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sign.Aligned.Anchors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Rise

/-!
# Poster speeds across palette growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

variable {W}
variable {L : Daylight g.setup}
variable {x y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {U : UFrame I}
variable {s s' : Sign} {fc fc' : Col → g.clock.Color}

omit [Arith.HaveSun] [GenericKit] [Wires.ExtensionKit] in
lemma same_hub (e : s.Aligned s')
    (h : ∀ z ∈ s.pair.face, fc z = fc' z) :
    fc s.left = fc' s'.left := by
  rw [← e.left]
  exact h _ (Finset.mem_union_left _ s.left.property)

lemma Pass.Books.speed {p : Pass g W.T.K I} {c c' : County g W.T.K I}
    {hq t t'}
    (h : p.Books W hq U x t L c s fc)
    (h' : p.Books W hq U y t' L c' s' fc')
    (grow : Ramp.LE U.f x y) (aligned : s.Aligned s') :
    (p.signal W hq t).w s fc = (p.signal W hq t').w s' fc' :=
  congrArg (fun color => g.clock.speed (g.clock.shift p.d color))
    (same_hub aligned (fun _ hz => h.hot.growth grow h'.hot _ (h.hot.subset hz)))

lemma Glade.Books.speed {a : Glade g W.T.K}
    {S : Finset Nat.Primes} {r : Stage g.d.N}
    {b : U.Branch V} {k hq t t'}
    (h : a.Books W S r hq x b k t L s fc)
    (h' : a.Books W S r hq y b k t' L s' fc')
    (grow : Ramp.LE U.f x y) (aligned : s.Aligned s') :
    (a.signal W hq t).w s fc = (a.signal W hq t').w s' fc' :=
  congrArg (fun color => g.clock.speed (g.clock.shift 0 color))
    (same_hub aligned (fun _ hz => h.hot.growth grow h'.hot _ (h.hot.subset hz)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
