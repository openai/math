module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mast

/-!
# Wear certificates from carries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {x : Lot K I} {y : Lot K J}

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]
variable {X : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}

variable [Serre.Available.{0}]
variable {b : x.U.Branch y.U} {P : Projector x y b} {h : P.Admits}

def Rigging.ofCarry (a : (h.signal eff).Carry X Y) :
    Rigging b.base X Y where
  shift := ⟨h.grown⟩
  iso c d := a.iso (c, d)
  vertical c _ _ g := a.vertical c g

structure Manifests (M : Manifest x b.base y) (P : Projector x y b) : Prop where
  single (c d) (f : x.Arrow c d) (p) (g : y.Arrow (rep b.base c) (rep b.base d)) :
    P.scope.Sail c.atom d.atom f.shoot p g.shoot →
    M.sends c d (trivialPeg x c) f p g
  pairs (c d) (p) (f : x.Arrow c d) (q r)
      (g : y.Arrow (rep b.base c) (rep b.base d)) :
    P.scope.Peg c.atom p q r →
    P.scope.Sail c.atom d.atom f.shoot q g.shoot →
    M.sends c d p f r g

variable {M : Manifest x b.base y}

def Wears.ofCarry (m : Manifests M P) (a : (h.signal eff).Carry X Y) :
    Wears M X Y where
  toRigging := .ofCarry a
  sale c d f := by
    obtain ⟨s⟩ := h.sale c d f
    exact ⟨⟨s.peg, s.legal, s.num⟩, m.single c.val d.val f s.peg s.num s.sail,
      fun u => ⟨a.den (i := c) (j := d) f u s,
        a.horizontal (i := c) (j := d) f u s⟩⟩

def Tacks.ofCarry (m : Manifests M P) (a : (h.signal eff).Carry X Y) (share : P.Shares) :
    Tacks M X Y where
  toRigging := .ofCarry a
  shunt c d s := by
    obtain ⟨t, p, l, k⟩ := share c d s.num s.peg s.legal
    let v : P.Sale (c := c.val) (d := c.val) s.den :=
      ⟨t.peg, t.legal, ⟨_, l⟩, k.pure⟩
    refine ⟨⟨p, l, t.num⟩, m.pairs c.val d.val s.peg s.num t.peg p t.num k t.sail, ?_⟩
    intro u
    exact ⟨_, a.den (i := c) (j := d) s.num u t,
      a.horizontal (i := c) (j := c) s.den u v,
      a.horizontal (i := c) (j := d) s.num u t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
