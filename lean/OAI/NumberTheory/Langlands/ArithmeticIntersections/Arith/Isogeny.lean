module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Bundle isogenies

An integral map, generically an isomorphism. Bundled version convenient for
comparison arguments. No positivity assumption on ranks; `Compare` is the
tensor-product comparison (shallower ≤ deeper).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


structure Isogeny (R : Arith) where
  src : R.Bundle
  tgt : R.Bundle
  f : Mor src.obj tgt.obj
  iso : (src.map tgt f).IsIso

namespace Isogeny

variable {R : Arith} (u v : R.Isogeny)

/-- Generic arrow. -/
def hom : Mor u.src.gen u.tgt.gen := u.src.map u.tgt u.f

theorem hom_iso : u.hom.IsIso := u.iso

def gen : IsoA u.src.gen u.tgt.gen := u.hom_iso.iso
def inv : Mor u.tgt.gen u.src.gen := u.gen.inv

/-- Cokernel. -/
def loss : R.C := u.f.range.quot

def rank : ℝ := u.tgt.rank

/-- `u` is shallower (so `u⁻¹ ⊗ v` integral). Not necessarily reflexive.
Defined by an integral factorization for ease of transport. -/
def Compare : Prop :=
  ∃ a, a ≫ₐ (u.f ▷ₐ v.tgt.obj) = u.tgt.obj ◁ₐ v.f

end Isogeny
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
