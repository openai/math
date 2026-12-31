module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pieces
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws

/-! # Preliminary geometric inputs and line cones

`Lens X l` is a substitute for P(O ⊕ l), with only the data we need:
line, two sections, and projective fibers.

`Cone` is based on such a lens for O(1) on P^{d-1}, featuring a
contraction to P^d (of the section where O(1) is trivial). We record
the stamp defining that section; its line is l minus the tautological
quotient line.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

open QIdeal

structure Forms (K : Type) [Field K] : Prop where
  spPoint : SP (basePt K)
  components {X : Over (spec K)} : SP X → Nonempty (Components X)
  square {X : Over (spec K)} : CSP X → ∃ d, Nonempty (Square X d)
  integral {X : Over (spec K)} : CSP X →
    ∀ {d : ℕ}, dim X.left = d → IntegralProper X d
  projCSP (d : ℕ) (hd : 0 < d) : CSP (proj K d)
  projDim (d : ℕ) : dim (proj K (d+1)).left = d

def HasFibers (d : ℕ) (f : X ⟶ Y) (m : Pic X.left) : Prop :=
  ∀ y : basePt K ⟶ Y, ∃ k : proj K d ⟶ X,
    IsPullback k.left (proj K d).hom f.left y.left ∧ Pic.pull k.left m = projO K d

structure Lens (X : Over (spec K)) (l : Pic X.left) where
  P : Over (spec K)
  p : P ⟶ X
  m : Pic P.left
  s : X ⟶ P
  t : X ⟶ P
  sp : SP P
  fibers : HasFibers 2 p m
  pull_s : Pic.pull s.left m = 0
  pull_t : Pic.pull t.left m = l
  full : s ≫ p = 𝟙 X

structure Cone (K : Type) [Field K] (d : ℕ) extends Lens (proj K d) (projO K d) where
  pos : 0 < d
  v : basePt K ⟶ proj K (d+1)
  π : P ⟶ proj K (d+1)
  I : QIdeal (proj K (d+1)).left
  stamp : Stamp P.left
  stamp_line : stamp.L.cls = Pic.pull p.left (projO K d) - m
  defines_s : stamp.ideal.Defines s.left
  defines_v : I.Defines v.left
  sq : IsPullback s.left (proj K d).hom π.left v.left
  isoOver : IsoOver π.left I.good
  pull : Pic.pull π.left (projO K (d+1)) = m

structure Cones (K : Type) [Field K] : Prop where
  lens {X : Over (spec K)} : SP X → ∀ l : Pic X.left, Nonempty (Lens X l)
  cone (d : ℕ) (hd : 0 < d) : Nonempty (Cone K d)

namespace Forms
variable (g : Forms K)
include g

lemma point (hx : CSP X) : Nonempty (basePt K ⟶ X) :=
  let ⟨_, ⟨S⟩⟩ := g.square hx
  ⟨S.pt⟩

lemma iso_proj : IsIso (toBase (proj K 1)) := by
  obtain ⟨d, ⟨S⟩⟩ := g.square (g.projCSP 1 Nat.zero_lt_one)
  exact S.zero (Nat.cast_injective (R := WithBot ℕ∞) (S.dim_eq.symm.trans (g.projDim 0)))

lemma projIntegral (d : ℕ) : IntegralProper (proj K (d+1)) d :=
  g.integral (g.projCSP (d+1) (Nat.zero_lt_succ _)) (g.projDim d)

end Forms
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
