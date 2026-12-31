module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Portal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Visit
public import OAI.NumberTheory.Langlands.Passer
public import OAI.NumberTheory.Langlands.Stay

/-!
# Bare EP transportation

Independent of deck: characterize by the market predicate when
a deck is given.
-/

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
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

section

variable {D ι : Type} [AddCommGroup D]
variable {a : Arena x t s U f D ι} (k : a.Trail)

abbrev Arena.Trail.pier := a.platform k.policy

abbrev Arena.Trail.portage := Honors Sigma.fst k.pier.hedge k.platform.hedge

abbrev Arena.Trail.cross (p : k.portage) (u : k.pier.yaw.Map k.platform.yaw) :
    Market Sigma.fst k.pier k.platform := ⟨k.passer,p,u⟩

end

namespace Rise

variable [JacketKit]
variable (c : t.DayRights s l y Flt) (e : Bool) (σ : x.Orbit) (n : x.Pages m)

abbrev Stay.trail (h : x.Stay t f d r) (hn : x.PageOK m e d n) :
    (h.thin c).Trail := ⟨e,n,hn,σ⟩

abbrev RawD.board (rd : x.RawD s r) (c : t.DayRights s l y Flt)
    (U : UFrame I) (f : Face) (e : Bool) (σ : x.Orbit) (n : x.Pages m) :=
  ((rd.pod c.amber.valid U f).v (x.ep e σ)).C ⟶ (x.theater c.mood.polished s U f n).C

def Stay.Travels (h : x.Stay t f d r) (hn : x.PageOK m e d n)
    (g : (h.thin c).rd.board c U f e σ n) : Prop :=
  let k := h.trail c e σ n hn
  ∃ p, (k.cross p (.id _)).Travels (Lab.orthant f) g

def RawD.ferry (rd : x.RawD s r) (c : t.DayRights s l y Flt)
    (U : UFrame I) (f : Face) (e : Bool) (σ : x.Orbit) (n : x.Pages m) :
    rd.board c U f e σ n :=
  Classical.epsilon fun g =>
    ∃ (d : Deck U) (h : x.Stay t f d r) (hn : x.PageOK m e d n), h.Travels c e σ n hn g

lemma Stay.ferry_travels (h : x.Stay t f d r) (hn : x.PageOK m e d n)
    (w : ∃ g, h.Travels c e σ n hn g) :
    h.Travels c e σ n hn ((h.thin c).rd.ferry c U f e σ n) := by
  let P := fun g : (h.thin c).rd.board c U f e σ n =>
    ∃ (d : Deck U) (h : x.Stay t f d r) (hn : x.PageOK m e d n), h.Travels c e σ n hn g
  obtain ⟨g,w⟩ := w
  obtain ⟨_,_,_,r⟩ := Classical.epsilon_spec (p := P) ⟨g,d,h,hn,w⟩
  exact r

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
