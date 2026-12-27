module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ToScore

/-!
# Archimedean mask input for GeoAS

The marker V and dial N will be neutral objects of mass 1. A low-range
rational score on N and an action on V⊗N by control functions form a mask
when the score can be approximately realized via slopes by a lattice on which
the quiet actions have low local cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 P2.H
open _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k} {K : Level}
variable {Y : Type} [AddCommGroup Y]
variable {V N : A.C} {α : Type}

/-- All-archimedean buffer depth. -/
def buffer (A : Arith) [Shifts A] (s : Stage k) : Depth A :=
  A.shiftArch (3 * s.L * strength s)

structure MaskWitness (b : BinGame s K Y)
    (gate : (α → Y) → Gate V N) (W : SimpleScore (Cut N))
    (X : Subobject (V ⊗ N)) : Prop where
  lower : (buffer A s).down (V ⊗ N) ≤ X
  full : liftCut X = ⊤
  error : (tone X).d₁
    (((W.cylR V).toScore.scale (strength s)).shift (-(2 * strength s * s.L))) ≤
    strength s * s.P ^ (-((k.u : ℝ)^3))
  cheap (d : Grain) (v : IPlace K) (f : α → Y) (h : ∀ a, b.Quiet d v (f a)) :
    ((RIso.lattice X full).symm.conj (RHom.map (gate f).hom)).pole
      (A.shiftAt K (.infinite v)).zone ≤
    K.mass (.infinite v) * strength s * s.P ^ (-10 * d.x k)

structure Mask (V N : A.C) (α : Type) (b : BinGame s K Y) where
  gate : (α → Y) → Gate V N
  gate_zero : gate 0 = Iso.refl _
  gate_add (f g) : gate (f + g) = gate f ≪≫ gate g
  W : SimpleScore (Cut N)
  rational : W.Rational
  base : 0 ≤ W
  cap : W ≤ SimpleScore.const (3 * s.L)
  proof : ∃ X, MaskWitness b gate W X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
