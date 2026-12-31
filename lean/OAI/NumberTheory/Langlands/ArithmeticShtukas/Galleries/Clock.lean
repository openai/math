module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.GalleriesJourney
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Landing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Platforms
import OAI.NumberTheory.Langlands.WireSys.FanMore
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Clockwork: standing passive credentials at the chosen Remarkable

For W0 Rank viewer users. Only needs Olympus remarkable. See Museum.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac _root_.Topology
open FundamentalCurve WireSys _root_.Filter

open ArithmeticIntersections Arith LatticeModifications GlobalLanglandsGroup Relative
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [HaveStabilizers]

structure Clock (W : Olympus g) (S : Finset Nat.Primes) (s : Stage g.d.N) : Prop where
  ladder (p : LieQuotient W.T.K)
      (h : policyLevel W.T.K S = p.kernel ⊓ Relative.kernel g W.T.K S) :
    Ladder (W.lock S) (fun u : Conductors g S => p ⊔ small W.T.K u)
  both : Plenary (W.gsys S s) ∧ Plenary (W.fsys s) ∧
    Plenary (W.lock S).unary ∧ Plenary W.rsys
  lag (τ : Hall.Fold W.T s.Axis)
      {I : Type} (U : UFrame I) (h : I → s.Packet → W.T.Z)
      (esc : W.T.Escapes (Hall.extend ∘ h) U.f) :
    Voyage U (Hall.extend ∘ h) (W.lock S).unarySub.incl
      (facet U (τ.fspec (W.lock S) ∘ h)) ∧
    ∀ (d : Donor W.T.K) (hd : d.p ∉ g.S₀),
      Crystal U (W.pspec S s τ d hd ∘ h) ∧
      Voyage U (Hall.extend ∘ h) ((W.visitEmb d hd).comp (W.lock S).unarySub.incl)
        (facet U (W.pspec S s τ d hd ∘ h))

theorem tick (W : Olympus g) [W.Remarkable] (S : Finset Nat.Primes) (s : Stage g.d.N) :
    Clock W S s where
  ladder p h := ladder (landing _ _ p h)
  both := plenary ..
  lag τ _ U h esc := ⟨τ.voyage _ esc, fun d hd =>
    ⟨Crystal.post (p := τ.fspec _ ∘ h) (fun _ => W.visitEmb d hd) (τ.clear_fspec _ esc),
     W.voyage S s τ d hd U h esc⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
