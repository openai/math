module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box

/-!
# Integral wall API

This API is to be proved from the ED
theory (including law hypotheses on the data).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open ED.Code

variable [Division] [TorsionData] [Phases]

section
variable {R : Type} [CommRing R] [Algebra K0 R]

def swap (w : Wall R) : Wall R := ⟨w.y,w.x,w.z⟩

structure RawLaws (w : Wall R) : Prop where
  mul (A B : Set R) (C : AddSubgroup R)
    (p : ∀ u ∈ A, ∀ v ∈ B, u * v ∈ C)
    (l m : Bill) :
    ∀ u ∈ w.cut A l, ∀ v ∈ w.cut B m, u * v ∈ w.cut (C : Set R) (l + m)
  perm (A : Set R) (l : Bill) : (swap w).cut A l = w.cut A l
  map (p : R →+ R)
    (hp : ∀ x ∈ ({w.x,w.y,w.z} : Set (Mark R)), ∀ d f, f ∈ unary d →
      ∀ r, p (x.eval d f * r) = x.eval d f * p r)
    (hps : ∀ (k : K0) r, p (k • r) = k • p r)
    (A B : Set R) (h : Set.MapsTo p A B)
    (l : Bill) : Set.MapsTo p (w.cut A l) (w.cut B l)

end

namespace Box

variable {E : Point} {R Γ : Type}
  [CommRing R] [Algebra K0 R] [Module E.R R] [AddCommGroup Γ] [Module ℝ Γ]

def cut (b : Box E R Γ) (C : I → Γ) (l : Bill) : Set R :=
  b.wall.cut (b.W C) l


structure Laws [Lattice Γ] (b : Box E R Γ) : Prop where
  compact (C : I → Γ) (l : Bill) : E.Compact (b.cut C l)
  module (C : I → Γ) (l : Bill) : ∃ M : Submodule E.R R, (M : Set R) = b.cut C l
  clean (C : I → Γ) : b.wall.Clean (b.W C)
  zero (C : I → Γ) : b.cut C 0 = b.W C
  sup (C : I → Γ) (l m : Bill) : b.cut C (l ⊔ m) = b.cut C l ∩ b.cut C m
  volume (C : I → Γ) (l : Bill) :
    Has (b.wallVolume C l.total) (E.h (b.cut C l) {0})
  joint (S : Slot E R Γ) (h : b.SlotValid S)
    (C : I → Γ) (l : Bill) (good : b.Admits S C l.total) :
    Has (b.wallVolume C l.total - (b.slotVolume S C - b.loss S C l.total))
      (E.h (b.cut C l ∩ S.Z C) {0})

end Box

class ColumnAPI : Prop where
  actor_mul {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R)
    (x : w.x.Regular) (y : w.y.Regular) (z : w.z.Regular)
    {d e f g} (hf : f ∈ gamma (Width.diag d)) (hg : g ∈ gamma (Width.diag e)) :
    w.actor (d + e) (f * g) = w.actor d f * w.actor e g
  unary_shift4 : ∀ (a : P) f, f ∈ code 4 0 → shift4 a f ∈ unary 4
  /-- Pair a shifted degree-four column, paying `−4h` plus five times the loss
  on a given width-two row. -/
  pair {R : Type} [CommRing R] [Algebra K0 R]
    {ι : Type} [Fintype ι] (x : Mark R) (h : x.Regular)
    (f : Module.Basis ι K0 (code 4 0)) (a : P) (D : AddSubgroup R)
    (s t : R)
    (row : s * x.eval 2 (col false) + t * x.eval 2 (col true) = 1)
    (cost : ∀ i j : ℕ, i+j = 5 → ∀ g ∈ unary 6, s^i * t^j * x.eval 6 g ∈ D) :
    ∃ v : ι → R, (∀ i, v i ∈ D) ∧ ∑ i, v i * x.eval 4 (shift4 a (f i)) = 1
  /-- For any packet-valued column on the summed-mark line,
  linear forms detecting vanishing at zero land in the wall. -/
  cut {E : Point} {R Γ : Type}
    [CommRing R] [Algebra K0 R] [Module E.R R]
    [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
    [PosSMulMono ℝ Γ] (b : Box E R Γ) (h : b.Valid)
    (C : I → Γ)
    {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : P) (v : ι → R) (hv : ∀ i, v i ∈ b.W C)
    (line : ∀ i j,
      b.wall.Rel 4 (shift4 (-η) (f i)) (shift4 (-η) (f j)) (v i) (v j))
    (c : ι → K0) (hc : ∑ i, c i * (f i : P → K0) 0 = 0) :
    ∑ i, c i • v i ∈ b.wall.cut (b.W C) (Finsupp.single (red η) 1)

class IntegralAPI : Prop extends ColumnAPI where
  test (neg : Bool) : Nonempty (MTest neg)
  raw {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R) : RawLaws w
  laws {E : Point} {R Γ : Type}
    [CommRing R] [Algebra K0 R] [Module E.R R]
    [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
    [PosSMulMono ℝ Γ] (b : Box E R Γ) (h : b.Valid) : b.Laws
