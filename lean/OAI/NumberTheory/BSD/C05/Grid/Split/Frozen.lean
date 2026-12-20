module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Good
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Freeze
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Coord

/-!
# Good families and frozen volumes

* `Family.Good`: each tier good for its corresponding pairing, all with
  common mass.
* `d.frozen s U`: freeze the complement and take relative volume on
  the block in question. This is independent of the complementary
  point *and width* (proved later).
* `Family.Daughters`: structure for a two-step filtration with good factors.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}

namespace Rep

/--
Relative volume on an active block (left), with right block frozen at
a choice of point and width zero. Independent of both choices in our
applications. Divides out the factor arising from freezing, so it's
normalized on the scale of the original mass (full value `m`).
-/
def frozen (d : GDiag M σ C) (s : DSplit ι κ σ) (U : DWidth ι) : ℝ :=
  let p : DFace κ := .coord 1
  have hp : p.Point := DFace.point_coord.mpr (fun _ _ => zero_lt_one)
  (d.freeze s hp 0).rvol ⊥ U / s.factor p

end Rep

namespace Family

variable {b α β : Type} [Finite b] [Finite α] [Finite β]
variable [C.Tensor]

/-- Both conditions at every tier. The pairing `p` is given at lo. -/
def Good {Y : Pad b C} (D : GFam M α β Y)
    (k : C.Scalars Kalg) (m : ℝ) (p : DPairing (DPair α β)) : Prop :=
  ∀ t, (D.tier t).Good k m (p.pad (t.left b α β))

theorem Good.lo {Y : Pad b C} {D : GFam M α β Y} {k m p} (h : D.Good k m p) :
    (D.tier .lo).Good k m p := by
  have h := h .lo
  rw [Tier.lo_left, DPairing.pad_refl] at h
  exact h

/-- Two-step filtration of a diagram, with family structures on both factors.
The index `m` is total mass. -/
structure Daughters (Y : Pad b C) (k : C.Scalars Kalg)
    (d : GDiag M (DPair α β) C) (m : ℝ) (p : DPairing (DPair α β)) where
  sub : GFam M α β Y
  quotient : GFam M α β Y
  subMass : ℝ
  good_sub : sub.Good k subMass p
  good_quotient : quotient.Good k (m - subMass) p
  i : sub.tier .lo ⟶ᵣ d
  π : d ⟶ᵣ quotient.tier .lo
  short : i.Short π

end Family
end OAI.NumberTheory.BSD.C05
