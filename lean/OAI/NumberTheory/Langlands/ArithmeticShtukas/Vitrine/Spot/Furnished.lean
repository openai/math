module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Spot.Tag

/-!
# Fixing the literal store.

Specializes Harrier with prescribed ballast pack data,
to make the joint scope of all claims explicit even at
the dependent landing names. Use exact evaluation e also.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

namespace Spot

open CategoryTheory.Langlands

open Low ArithmeticIntersections Arith

section

variable (R : Arith) [SlopeTensor R] [Full R]
  (v : R.Place) [v.Central] (e : v.Eval) [Wires.ExtensionKit.{0,0}]
  {S : Store.{0}} {D : ChartBook S} (P : PackOn D R.N)

local notation "n" => SpoolData.length R.N
local notation "J" => TFun.id R.N

inductive Furnished (e : v.Eval) :
    {C : Ac.{0}} → [Abel C] → [TauDepth C] → [Measured C] → [LocalCore C] →
    [SemTensor C] → [TailTensor C] → [Subsingleton (Eval C)] →
    [StarTensor C] → [WindowTensor C] →
    SkySample v C → (L : Low.Landing C P J) → (V : L.dock.Burst) →
    (π : D.Morphism V.D L.label.ρ) →
    P.Transport V.K π ((J).seq L.enter) → Prop where
  | road [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
      [st : StarTensor v.Tors] [wt : WindowTensor v.Tors] (_ : WindowRoots R v st wt)
      {I : Type} (U : UFrame I) [U.CI] (_ : DoubleFlight U) :
      letI := U.evalLimit_subsingleton e.asLocal
      ∀ (d : Low.Deployment U n
          (U.lowSpool e.asLocal n v.formalN (v.evlen_formalN e.asLocal)) P J) V π t,
        Plus.Slotwise (U.lowSpool e.asLocal n v.formalN (v.evlen_formalN e.asLocal)) P J
          d.L.F d.adapter d.L.enter t →
        Furnished e (pointSample R v U e) d.L V π t

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [StarTensor C] [WindowTensor C]

theorem furnished {s : SkySample v C} {L : Low.Landing C P J}
    (h : Harrier R v P J s L) (he : s.e = e) :
    ∃ V π t, Furnished R v P e s L V π t ∧
      ∀ {c} (hc : 0 < c), (V.amp hc).IsPull t (L.label.amp hc) := by
  subst e
  cases h with
  | road root U double eval d =>
    let := U.evalLimit_subsingleton eval.asLocal
    obtain ⟨V,π,t,pull,slot⟩ := d.ballast
    exact ⟨_,_,_,.road root U double d V π t slot,fun hc => pull _ hc⟩

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {W : Palace S} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    (r : W.origin p e)

attribute [local instance] Vestibule.center

def Literal (V : r.D.Burst) (j : LampHouse.Route V r.l) : Prop :=
  ∃ π t, Furnished W.B.R (W.B.prime p) W.M0 e r.s
    (W.returnFlight _ r.D r.l') V π t ∧
    (⟨_,r.l,j.slot,j.move⟩ : Tag r V) = ⟨_,r.l',π,t⟩

theorem literal : ∃ V j, Literal r V j := by
  obtain ⟨V,π,t,f,pull⟩ := furnished _ _ _ _ r.landed.harrier r.site
  obtain ⟨j,hj⟩ := board r V π t pull
  exact ⟨V,j,π,t,f,hj⟩

end Spot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
