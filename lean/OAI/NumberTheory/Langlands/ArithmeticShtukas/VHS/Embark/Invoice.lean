module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.WideDues
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Gratuity
public import OAI.NumberTheory.Langlands.LatticeModifications.Install

/-!
# Era wages across layout changes

Record common syntax for a through-bill on any workspace, to be
used while earnings shrink over apertures. At the recipient width Y
(native room plan), these are the actual estate gratuities as soon
as we identify the terminal hourly wage on native layouts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]


  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {I : Type} {U : UFrame I}

open Vice Cumulus Choreo

namespace Embark

variable (q : Embark W S h hs U)


open Emission Rush

abbrev Hour (E : Type) (f : Face) :=
  ∀ j n, E → (q.hut.rush.resizedTerm (bareDepot _ .direct)
    f q.ep.f (q.ep.T j) (q.ep.W j) n).C.Obj → ℂ

variable {E : Type}

def claim {f : Face} (hour : q.Hour E f) : Award q.crew U q.i.data f E :=
  fun k w =>
    q.hut.rush.wideDues (bareDepot _ .direct) f q.ep.f q.ep.T q.ep.W
      q.lift.jump (q.i.stop q.ep.f) (fun j n => hour j n w)
      (k.layouts q.crew) (k.layouts q.team)

/-- Base fee for either orientation, on the chosen voyage. -/
abbrev owing (x : Estate W.street) (ι : Bool) :=
  baseFee q.c q.b ι q.i q.w q.ν (q.c.gratuity x q.d q.hd q.ha)

variable [W.toPalace.Installed]

lemma team_layouts :
    plan.Y.layouts q.team = (q.hut.rush.finalYears q.ep.W).asWorn := by
  have hp := W.toPalace.fit q.d.p q.d.eval
  funext i
  exact congrArg₂ (Galley.Layout.mk _ _) hp.seed.symm hp.test.symm


lemma claim_native (x : Estate W.street) (ι : Bool)
    (hour : q.Hour E (side q.b ι).face) (w : E)
    (eq : ∀ j, hour j (q.hut.rush.years (fun _ => q.ep.W j)).asWorn w =
      (x.a q.d q.hd).fee (side q.b ι).face q.ep.f (q.ep.T j) (q.ep.W j)) :
    q.claim hour plan.Y w = q.owing x ι :=
  (q.hut.rush.wideDues_eq (bareDepot _ .direct)
    (side q.b ι).face q.ep.f q.ep.T q.ep.W
    q.lift.jump (q.i.stop q.ep.f) (fun j n => hour j n w) _ q.team_layouts).trans
      (congrArg (q.hut.rush.dues _ _ _ _ _ q.lift.jump _) (funext eq))


open MGL Filter _root_.Topology

variable [MintLaw] (x : Estate W.street)

abbrev Ledger := ∀ i : Bool, q.Hour g.setup.Space (side q.b i).face

abbrev Verified (r : q.Ledger) :=
  ∀ A, IsCompact A → ∃ V ∈ 𝓝 (1 : Offset g.n F), ∃ c,
    Merchant q.xyTemp q.crew U q.i.data q.grants (g.setup.outlook A V) c
      (q.claim (r q.ι)) (q.claim (r (!q.ι)))

lemma coin (r : q.Ledger) (w : g.setup.Space) (h : q.Verified r)
    (eq : ∀ i j, r i j (q.hut.rush.years (fun _ => q.ep.W j)).asWorn w =
      (x.a q.d q.hd).fee (side q.b i).face q.ep.f (q.ep.T j) (q.ep.W j)) :
    let z := q.c.gratuity x q.d q.hd q.ha
    Coin g.setup
      (q.xyTemp.pack plan q.crew U q.i.data q.grants)
      (feeX q.c q.b q.ι q.i q.w q.ν z)
      (feeY q.c q.b q.ι q.i q.w q.ν z) := by
  have hon i := q.claim_native x i (r i) w (eq i)
  refine ⟨w, q.claim (r q.ι) plan.X, q.claim (r (!q.ι)) plan.Y, ?_, (hon _).symm, ?_⟩
  · obtain ⟨_, _, _, m⟩ := h _ isCompact_empty
    exact funext fun v => ((m.left.grow plan_edge w trivial v).trans (congrFun (hon q.ι) _)).symm
  · intro A c
    obtain ⟨V, v, _, m⟩ := h A c
    exact ⟨V, v, _, m.lot plan plan_sound eraNative_workspace⟩

end Embark
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
