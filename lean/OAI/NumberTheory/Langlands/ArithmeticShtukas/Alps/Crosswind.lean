module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FerryLaw

/-! # EP step obligation -/

@[expose] public section
noncomputable section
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
variable [JacketKit]

/-- EP step law: an inclusion carrying the bare left hedge to the
larger one fits into a square, as we enlarge the EP records in step. -/
def Crosswind (c : t.DayRights s l y Flt) : Prop :=
  ∀ {I} {U : UFrame I} {x : Rise l y I} {f}
    {d d' : Deck U} {r r' : x.Forms t} {e σ} {n n' : x.Pages m}
    (h : x.Stay t f d r) (h' : x.Stay t f d' r')
    (_ : d ⊆ d') (_ : Theme.Agree d r r')
    (hn : x.PageOK m e d n) (hn' : x.PageOK m e d' n')
    (_ : Theme.Agree (x.deck d) n n'),
    let k := h.trail c e σ n hn
    let k' := h'.trail c e σ n' hn'
    ∀ (u : k.pier.hedge.Includes (M := (h.thin c).engine)
      (R := (h'.thin c).engine.R) k'.pier.hedge) {a},
      Direct (k.pier.scene (Lab.orthant f)) (k'.pier.scene (Lab.orthant f))
        (u.graph.box (.id _)) a →
      a ≫ (h'.thin c).rd.ferry c U f e σ n' =
        (h.thin c).rd.ferry c U f e σ n ≫
          (Tyrol.depot B).incl (x.burst U) (x.burstYears c.mood.polished s) f n n'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
