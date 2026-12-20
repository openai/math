module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Frozen
public import OAI.NumberTheory.BSD.C05.Grid.Split.Half
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

section
variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}

namespace Rep

/-- Basic consequences of the grid axioms under freezing. -/
structure FreezeProps (d : GDiag M σ C) (k : C.Scalars Kalg) (m : ℝ)
    (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point) (V : DWidth κ) : Prop where
  grid : (d.freeze s hp V).Grid k (m * s.factor p)
  vol_le (f U) :
    d.vol (s.joinFace f p) (s.joinWidth U V) ≤ (d.freeze s hp V).vol f U
  full {f} (hf : d.FullAt m (s.joinFace f p)) :
    (d.freeze s hp V).FullAt (m * s.factor p) f
  ortho {P Q} (h : d.OrthoFull m (s.joinPair P Q)) :
    (d.freeze s hp V).OrthoFull (m * s.factor p) P

/-- Splitting consequences of the two conditions. -/
structure SplitProps (d : GDiag M σ C) (k : C.Scalars Kalg) (m : ℝ)
    (s : DSplit ι κ σ) (P : DPairing ι) : Prop where
  good {p : DFace κ} (hp : p.Point) (V) :
    (d.freeze s hp V).Good k (m * s.factor p) P
  frozen_eq (U) {p : DFace κ} (hp : p.Point) (V) :
    d.frozen s U = (d.freeze s hp V).rvol ⊥ U / s.factor p
  test (t : DTest ι) (U)
      {p p' : DFace κ} (hp : p.Point) (V) (hp' : p'.Point) (V') :
    t.vol (d.freeze s hp V) U / s.factor p =
    t.vol (d.freeze s hp' V') U / s.factor p'
  upper {U : DWidth ι} {V : DWidth κ} (hU : U.PD) (hV : V.PD) :
    d.rvol ⊥ (s.joinWidth U V) ≤ d.frozen s U
  lower {U : DWidth ι} {V : DWidth κ} (hU : U.PD) (hV : V.PD) :
    d.frozen s U + d.frozen s.swap V - m ≤ d.rvol ⊥ (s.joinWidth U V)

/-- `H` consists of sections with a right pencil-image condition. It includes
both image spaces, and bad membership (nonmembership) propagates under
at least one of the members of any equal-degree left pencil. -/
structure Saturated (d : GDiag M σ C) (s : DSplit ι κ σ)
    (a b : FLbl M κ) (V : DWidth κ)
    (H : ∀ U, (d.sect ⊥ (s.joinWidth U V)).Cut) : Prop where
  ranges (U) :
    (d.sop ⊥ (a.lift s.right)).range (s.joinWidth U V) ⊔
    (d.sop ⊥ (b.lift s.right)).range (s.joinWidth U V) ≤ H U
  reflect {x y : FLbl M ι} (hp : x.Pencil y) {U U' : DWidth ι}
      (hx : U + x.deg = U') (hy : U + y.deg = U') {z} :
    (d.sop ⊥ (x.lift s.left)).run (s.joinWidth U V) (s.joinWidth U' V) z ∈ H U' →
    (d.sop ⊥ (y.lift s.left)).run (s.joinWidth U V) (s.joinWidth U' V) z ∈ H U' →
    z ∈ H U

end Rep

namespace Family

variable {α β α' β' b : Type} [Finite α] [Finite β] [Finite α'] [Finite β'] [Finite b]
variable [C.Tensor] {Y : Pad b C}

/-- Conditioning operations for good families. -/
structure Condition (D : GFam M α β Y) (k : C.Scalars Kalg) (m : ℝ)
    (s : DSplit (DPair α' β') κ (DPair α β)) (P : DPairing (DPair α' β'))
    {p : DFace κ} (hp : p.Point) (V : DWidth κ) : Prop where
  freeze : ∃ B : GFam M α' β' Y, B.Good k (m * s.factor p) P ∧
    B.tier .lo = (D.tier .lo).freeze s hp V
  sections (hY : Y.OK) (hV : p.cost = V) :
    ∃ A : Daughters Y k ((D.tier .lo).freeze s hp V) (m * s.factor p) P,
      A.subMass = (D.tier .lo).frozen s.swap V * s.factor p ∧
      ∀ U, (A.sub.tier .lo).vol ⊥ U = (D.tier .lo).vol ⊥ (s.joinWidth U V)
  pencil (hY : Y.OK) (hV : p.cost = V)
      {x y : FLbl M κ} (hxy : x.Pencil y) (he : x.deg = y.deg)
      {V₁ V₂ : DWidth κ} (h₁ : V₁ + x.deg = V) (h₂ : V₂ + x.deg = V₁) :
    ∃ A : Daughters Y k ((D.tier .lo).freeze s hp V) (m * s.factor p) P,
      A.subMass = (2 * ((D.tier .lo).frozen s.swap V₁ * V₁.delta) -
        (D.tier .lo).frozen s.swap V₂ * V₂.delta) * s.scale ∧
      ∃ H, (D.tier .lo).Saturated s x y V H ∧
        ∀ U, HeckeWeil.AR.len (H U) = (A.sub.tier .lo).vol ⊥ U

end Family

end

class CanSplit : Prop where
  grid {M : MarkAlg} {C : Stage} [C.Full]
      {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
      {k : C.Scalars Kalg} {m : ℝ} {d : GDiag M σ C}
      (hd : d.Grid k m)
      (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    d.FreezeProps k m s hp V

  good {M : MarkAlg} {C : Stage} [C.Full]
      {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
      {k : C.Scalars Kalg} {m : ℝ} {d : GDiag M σ C}
      (s : DSplit ι κ σ) {P Q} (hd : d.Good k m (s.joinPair P Q)) :
    d.SplitProps k m s P

  bare {M : MarkAlg} {C : Stage} [C.Full]
      [C.Tensor] [C.TensorFlat] [C.TensorVol]
      {b α β : Type} [Finite b] [Finite α] [Finite β]
      (k : C.KLin Kalg) {m : ℝ} {Y : Pad b C} {D : GFam M α β Y}
      (hY : Y.OK) {P} (hd : D.Good k.toScalars m P) :
    ∃ B : EFam M α β Y,
      (∀ t, (B.tier t).Reg k.toScalars) ∧
      ∀ t W, ((B.tier t).cell ⟨⊥,rfl⟩ W).vol = (D.tier t).vol ⊥ W

  family {M : MarkAlg} {C : Stage} [C.Full]
      [C.Tensor] [C.TensorFlat] [C.TensorVol]
      {b α β : Type} [Finite b] [Finite α] [Finite β]
      (k : C.KLin Kalg) {m : ℝ} {Y : Pad b C} {D : GFam M α β Y}
      {α' β' : Type} [Finite α'] [Finite β'] {κ : Bool → Type} [∀ j, Finite (κ j)]
      (s : DSplit (DPair α' β') κ (DPair α β))
      {P Q} (hd : D.Good k.toScalars m (s.joinPair P Q))
      {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    D.Condition k.toScalars m s P hp V

end OAI.NumberTheory.BSD.C05
