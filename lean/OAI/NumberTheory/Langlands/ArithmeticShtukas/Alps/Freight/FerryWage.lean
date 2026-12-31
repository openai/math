module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight

/-! # Wage spokes on ferries from paid voyages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Mitten Cabinet Teller Wall Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {f : Face}
variable {z : Island l y}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t} {M : Maze t c.mood z L Q}
variable [JacketKit]

namespace Freight

variable (d : Freight c μ M U) (k : d.paid.Trail)

/-- A shelf licensed for both currencies. -/
def Joint (r : k.portage) :=
  ∃ s, Shelf.Valid s k.passer r (k.platform.win Q.footing.cone) ∧
    s.Valid (d.wake k).passer r ((d.wake k).platform.win (Lab.orthant f))

open Lab
variable [CanvasLaw] [CastLaw] [Chord.PlayLaw]

lemma ferry_wage (law : FerryLaw c)
    {a} {n}
    (left : (d.twin k.policy).both.Valid n)
    (right : (d.target k).both.Valid n)
    (basic : d.wide.hedge.Basic)
    (drain : d.Discount (α := k.policy) a)
    {r} (both : d.Joint k r)
    (voyage : ∃ g, (k.cross r (.id _)).Travels Q.footing.cone g) :
    (d.stall a).Spoke (d.target k).both.stall (d.thin.rd.ferry c U f k.e k.spin k.n) := by
  obtain ⟨p,_,v⟩ := law _ (d.wake k)
  obtain ⟨u,l⟩ := drain
  obtain ⟨s,y,z⟩ := both
  obtain ⟨g,v'⟩ := voyage
  refine TwinBooth.sparseSpoke left right (w := s.walk r) ?_ (v'.push y) basic
  exact push_sent z v _ l u (u.square _)

end Freight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
