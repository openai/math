module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry

/-! # Bare EP fare obligation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Market
open LatticeModifications PIT

variable {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
    {π : J → I}
variable {X : Lobby M D ι} {Y : Lobby N D ι}

structure Seaworthy (m : Market π X Y) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι) : Prop where
  left : Trim (X.scene L)
  right : Trim (Y.scene L)
  dense : X.SparseDense L
  opens : m.Open L

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Market

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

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
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable [JacketKit]

/-- Bare ferry certificate. Used by the EP square and upper lifting. -/
def FerryLaw (c : t.DayRights s l y Flt) : Prop :=
  ∀ {I : Type} {U : UFrame I} {x : Rise l y I} {f} {r : x.Forms t} {d : Deck U}
    (h : x.Stay t f d r) (k : (h.thin c).Trail),
    ∃ p, (k.cross p (.id _)).Seaworthy (Lab.orthant f) ∧
      (k.cross p (.id _)).Travels (Lab.orthant f)
        ((h.thin c).rd.ferry c U f k.e k.spin k.n)

lemma FerryLaw.travels {c : t.DayRights s l y Flt}
    (w : FerryLaw c) (h : x.Stay t f d r) {e} (σ : x.Orbit) {n}
    (hn : x.PageOK m e d n) :
    h.Travels c e σ n hn ((h.thin c).rd.ferry c U f e σ n) := by
  obtain ⟨p,-,t⟩ := w h (h.trail c e σ n hn)
  exact ⟨p,t⟩

lemma FerryLaw.of_launch {c : t.DayRights s l y Flt}
    (launch : ∀ {I : Type} {U : UFrame I} {x : Rise l y I} {f} {r : x.Forms t} {d : Deck U}
      (h : x.Stay t f d r) (k : (h.thin c).Trail),
      ∃ p, (k.cross p (.id _)).Seaworthy (Lab.orthant f) ∧
        ∃ g, (k.cross p (.id _)).Travels (Lab.orthant f) g) :
    FerryLaw c := by
  intro I U x f r d h k
  obtain ⟨p,s,g,t⟩ := launch h k
  obtain ⟨_,w⟩ := h.ferry_travels c k.e k.spin k.n k.seen ⟨g,p,t⟩
  exact ⟨p,s,w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
