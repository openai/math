module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Prep

/-!
Annual slot identities for a *dynamic* meter.
Take care that the curried arrow must not depend on that meter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

namespace Tusk

variable (a : Tusk z r F G d d')

section

variable {u u' : Address z F G (joint r)} {e e' : z.Cell F (small r)}
  {t t' : Line ℚ d} {s s' : Line ℚ d'}

/-- At the given dynamic meter s, the via tapes intertwine a joint tape
with the packet action of a dynamic-slot arrow, on wires. -/
def VoicesS
    (j : Tape z.M (a.film u e t s) (a.film u' e' t' s))
    {h : a.ShortS u e t} {h' : a.ShortS u' e' t'}
    (f : z.Arrow G (big r) (a.slotS u e t h) (a.slotS u' e' t' h')) : Prop :=
  ∀ᶠ i in U.f,
    a.Y.feed 1 f s i ≫ₐ (a.viaS u' e' t' s).fire i =
      (a.viaS u e t s).fire i ≫ₐ j.fire i

def VoicesT
    (j : Tape z.M (a.film u e t s) (a.film u' e' t s'))
    {h : a.ShortT u s} {h' : a.ShortT u' s'}
    (f : z.Arrow F (big r) (a.slotT u e s h) (a.slotT u' e' s' h')) : Prop :=
  ∀ᶠ i in U.f,
    a.X.feed 1 f t i ≫ₐ (a.viaT u' e' t s').fire i =
      (a.viaT u e t s).fire i ≫ₐ j.fire i

end


structure Sound : Prop where
  bendS (u e t s) : (a.bendS u e t s).Inverts U
  bendT (u e t s) : (a.bendT u e t s).Inverts U
  isoS (u e t s) : ∀ᶠ i in U.f, ((a.viaS u e t s).fire i).IsIso
  isoT (u e t s) : ∀ᶠ i in U.f, ((a.viaT u e t s).fire i).IsIso
  curlS {u u'} (e t)
      (j : z.Arrow _ _ (Address.cell a.split u) (Address.cell a.split u'))
      (h : a.ShortS u e t) (h' : a.ShortS u' e t) :
    ∃ f : z.Arrow _ _ (a.slotS u e t h) (a.slotS u' e t h'),
      ∀ s, a.VoicesS (a.curlTape e t s j) f
  curlT {u u'} (e s)
      (j : z.Arrow _ _ (Address.cell a.split u) (Address.cell a.split u'))
      (h : a.ShortT u s) (h' : a.ShortT u' s) :
    ∃ f : z.Arrow _ _ (a.slotT u e s h) (a.slotT u' e s h'),
      ∀ t, a.VoicesT (a.curlTape e t s j) f
  paysS (u) {e e'} (j : z.Arrow F (small r) e e') (t s h h') :
    a.VoicesS ((a.testTape j t s).wl (a.stamped u)) (a.payS u t j h h')
  paysT (u) {e e'} (j : z.Arrow F (small r) e e') (t s h) :
    a.VoicesT ((a.testTape j t s).wl (a.stamped u)) (a.payT u s j h)

  ticksS (u e) (p : a.X.Passive) {t t'} (k : t ⟶ t') (s h h') :
    a.VoicesS ((a.testTick e k s).wl (a.stamped u)) (a.tickS u e p k h h')

variable {J : Type} {V : UFrame J} {y : Brine K S V} {w : Bow y}
  {b : U.Branch V} {g : SSP.Gate x.W y.W} {H : Flight z w b g}

variable {a} {c : Tusk w r F G d d'}

structure Match (v : Mate H a c) : Prop where
  tradesS {u u'} (q : Twin H u u') {e e'} (p : Bird H e e') (t s) :
    (v.filmS q p t s).Trades (v.film q p t s) (a.viaS u e t s) (c.viaS u' e' t s)
  tradesT {u u'} (q : Twin H u u') {e e'} (p : Bird H e e') (t s) :
    (v.filmT q p t s).Trades (v.film q p t s) (a.viaT u e t s) (c.viaT u' e' t s)


class Law : Prop where
  sound {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
    {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}
    [Finite σ] [Finite τ]
    {a : Tusk z r F G d d'} : a.Ready → a.Sound
  mates {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
    {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}
    {J : Type} {V : UFrame J} {y : Brine K S V} {w : Bow y}
    {b : U.Branch V} {g : SSP.Gate x.W y.W} {H : Flight z w b g}
    {a : Tusk z r F G d d'} {c : Tusk w r F G d d'} (v : Mate H a c) :
    Match v

theorem Ready.sound [Law] [Finite σ] [Finite τ] (h : a.Ready) : a.Sound :=
  Law.sound h

end Tusk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
