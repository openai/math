module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hall

/-!
# Entry of a finale Ticket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Rush Emission Choreo

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

section
open scoped Ac
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Script} {q : Film l K S} {s : ℕ → ℕ} {G F : Face} {T : J → Terrain l y} {w : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears w)} {r : Face → ℝ}

lemma admissions (h : q.Finale β γ e d s A F T w k r)
    {deck : Deck U} {m n} (a : Embark k (q.finalPatch T) deck m n)
    (s : β.Over deck F) (c : deck.Covers G) :
    Here (ceiling γ (finalTempo V)) F G (q.finalPatch T) (proceed deck b) n where
  toOver := proceed_over (fun _ t => ⟨h.rolls t,h.le t⟩) s
  covers := ((proceed_sync s.valid b).covers_iff G).mp c
  ok := a.ok

end

namespace Seat
open ArithmeticIntersections Arith Couture

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace g} {X : WireSys W.bg.N} [Reamp.{0}] [Serre.Available.{0}]

lemma Performance.here
    {P : Seat W X U} {e : (W.B.prime p).Eval}
    {b : U.Branch V} {T : J → Terrain l y} {w : J → ℝ}
    {k : Route I J X (W.o p e).sys} {q : ℝ}
    (h : P.Performance e b T w k q) (s : P.Seated)
    {n} (a : P.Ticket e b T w k n)
    {f : Face} (c : P.deck.Covers f) :
    Here (ceiling ⊤ (finalTempo V)) P.f f ((flick W e l).finalPatch T)
      (proceed P.deck (staged b)) n :=
  admissions h.finale a s.over c

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
