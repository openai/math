module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PairThread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Comb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Shadow flames

`Kit` pins down all the data from `OldSat` (at gate g) used in a
given collision argument. For each low shadow `ψ` we have a `Flame`,
the recipe arrows at this shadow. `Fueled` specifies quantitative
properties required of its cokernels (in particular `Z`, which will
be the normalizing torsion object).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith
open scoped Ac

def turn {D : Ac.{0}} [Tensor D] {X X' Y Y' : D}
    (f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) : Mor (Y ⊗ₒ X) (Y' ⊗ₒ X') :=
  (tBraid ..).hom ≫ₐ f ≫ₐ (tBraid ..).hom

theorem turn_turn {D : Ac.{0}} [Tensor D] {X X' Y Y' : D}
    (f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')) : turn (turn f) = f := by unfold turn; strings

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] [Abel M] [Measured M]
  {m : TFun N M} {U V : N}


structure Kit (c : Corner R m) (g : Mor (m U) (m V)) where
  atom : c.Atom
  roof : c.Roof g
  p : Pocket N M
  mass : len M p.battery = 1
  E : p.Card atom.z atom.n
  G : p.Card U V
  readsE : E.Reads m.toAF atom.e
  readsG : G.Reads m.toAF g

variable {c : Corner R m} {g : Mor (m U) (m V)}

structure Flame (k : Kit c g) (ψ : AF k.p.J R.N) where
  ε : Mor (c.wire k.atom.z ⊗ₒ ψ k.p.h) (c.wire k.atom.n ⊗ₒ ψ k.p.h)
  γ : Mor (ψ k.p.h ⊗ₒ c.wire U) (ψ k.p.h ⊗ₒ c.wire V)
  e : k.E.Takes c.wire.toAF ψ ε
  gT : k.G.Takes c.wire.toAF ψ (turn γ)

namespace Flame

variable {k : Kit c g} {ψ : AF k.p.J R.N} (f : Flame k ψ)

abbrev comb : Comb R.C where
  aux := k.atom.aux
  z := c.coh k.atom.z
  n := c.coh k.atom.n
  a := k.atom.a
  P := k.roof.P
  U := c.coh U
  V := c.coh V
  den := k.roof.den
  num := k.roof.num
  H := R.nObj (ψ k.p.h)
  eps := R.nObj.map f.ε
  gamma := R.nObj.map f.γ

abbrev Z := f.comb.Z

abbrev d := R.deg f.Z


instance : Subsingleton (Flame k ψ) where
  allEq f g := by
    cases f; cases g
    rename_i x y hx hy x' y' hx' hy'
    have h : x = x' := Recipe.Takes.unique hx hx'
    have i : y = y' := by rw [← turn_turn y, Recipe.Takes.unique hy hy', turn_turn]
    subst h; subst i; rfl

theorem inhabited [CaptureAPI] [RankGenerationAPI] [LengthComplete R.N]
    (h : Law.observe m.toAF k.p.book.incl = Law.observe c.wire.toAF ψ) :
    Nonempty (Flame k ψ) := by
  obtain ⟨_,⟨t⟩⟩ := pairThread h
  obtain ⟨x,_,hx⟩ := t.decode k.E k.p.wires.incl (.id _) k.readsE
  obtain ⟨y,_,hy⟩ := t.decode k.G k.p.wires.incl (.id _) k.readsG
  exact ⟨⟨x,turn y,hx,by erw [turn_turn]; exact hy⟩⟩

structure Fueled [Abel N] [Measured N] (δ : ℝ) : Prop where
  exchange : f.comb.Exchange
  fresh : (Map.id R).IsFresh f.Z
  pos : 0 < f.d
  growth : (len N V - δ) * f.d ≤ R.deg f.comb.jointCo

end Flame

variable [Abel N] [Measured N]


structure Kit.Ready (k : Kit c g) (δ : ℝ) : Prop where
  growth : c.CanRender (Corner.Growth k.atom k.roof δ)
  fresh (T : R.C) [IsTorsion T] (ε : ℝ) : 0 < ε →
    c.CanRender (fun r => R.deg (k.atom.Z r ⊗ₒ T) < ε)

theorem OldSat.kit [TensorMeasured M] (s : OldSat c) (pack : Pack M)
    (v : 0 < len N V) (r : c.Rational g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : Kit c g, k.Ready δ := by
  obtain ⟨a,b,growth,fresh⟩ := s.collision v g r δ hδ
  obtain ⟨p,E,G,hp,hE,hG⟩ := s.pocket pack a.e g
  exact ⟨⟨a,b,p,hp,E,G,hE,hG⟩,⟨growth,fresh⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
