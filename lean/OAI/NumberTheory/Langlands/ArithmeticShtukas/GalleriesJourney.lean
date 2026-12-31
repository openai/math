module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Voyage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
import OAI.NumberTheory.Langlands.WireSys.FanMore

/-!
# Actual lag assignments are voyages
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac _root_.Topology
open FundamentalCurve WireSys Filter

namespace Hall.Fold
open Galleries
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [T.SecantLaws]
  [RankQuotients.{0}] {A I : Type} [Finite A] {U : UFrame I} {h : I → A → T.Z}
variable (τ : Hall.Fold T (Option A)) (L : T.Lock)

theorem voyage_to {S : WireSys B.R.N} (e : T.unary.Emb S)
    (esc : T.Escapes (extend ∘ h) U.f) :
    Voyage U (extend ∘ h) (e.comp L.unarySub.incl)
      (facet U (fun i => e.spec.comp (τ.fspec L (h i)))) := by
  let f := fun i => e.spec.comp (τ.fspec L (h i))
  let := L.unary_attained
  apply voyage_of_attained (fun _ r => r.attained)
  have c : Crystal U f := Crystal.post (p := τ.fspec L ∘ h) (fun _ => e) (τ.clear_fspec L esc)
  refine ⟨c.valid, fun j X x => ?_⟩
  have eq : (fun i => (f i).sp (L.axis j x)) =
      fun i => e (L.unarySub.incl (L.shift (extend (h i) j) x)) :=
    funext fun i => congrArg (fun y => e y) (τ.fly_places L (extend (h i)) j x)
  have hu := facet_own U f (L.axis j x)
  rw [eq] at hu
  exact hu

theorem voyage (esc : T.Escapes (extend ∘ h) U.f) :
    Voyage U (extend ∘ h) L.unarySub.incl (facet U (τ.fspec L ∘ h)) :=
  τ.voyage_to L (Emb.id _) esc

end Hall.Fold

namespace Pallas
open ArithmeticIntersections Arith LatticeModifications GlobalLanglandsGroup Galleries
variable {F : Type} [Field F] [NumberField F] [HaveSun] {g : Config F}
  [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g) [W.T.ProductLaws] [W.T.SecantLaws] [RankQuotients.{0}]
  (S : Finset Nat.Primes) (s : Stage g.d.N)
  (τ : Hall.Fold W.T s.Axis)
  (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

theorem voyage {I : Type} (U : UFrame I) (h : I → s.Packet → W.T.Z)
    (esc : W.T.Escapes (Hall.extend ∘ h) U.f) :
    Voyage U (Hall.extend ∘ h)
      ((W.visitEmb d hd).comp (W.lock S).unarySub.incl)
      (facet U (W.pspec S s τ d hd ∘ h)) :=
  τ.voyage_to (W.lock S) (W.visitEmb d hd) esc

end Pallas

end OAI.NumberTheory.Langlands.ArithmeticShtukas
